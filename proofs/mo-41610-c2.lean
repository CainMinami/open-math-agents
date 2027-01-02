import OMAStatements.S_mo_41610_c2
import Mathlib

section -- mo-41610-c2.R1.lean (imports removed only; no namespace wrapper)
-- Credit: @Qwert-ly

open scoped Manifold ContDiff Topology Real
open Function Set Filter OMA.S_mo_41610_c2
noncomputable section

/-!
# Replacing the monodromy of a transverse flow

The two remaining annular interpolation problems are stated at the end of
the file. The proof uses neither spatial smoothness of the new return
map nor a smooth approximation theorem for surface homeomorphisms.

* Lift the angular coordinate along the original orbits. Normalize each
  lift with its own sign. Global visits in both time directions give a
  smooth clock with range all of the real line. Its inverse produces a
  smooth suspension presentation by local homeomorphisms.
* Insert an isotopy from the identity to the old monodromy inverse
  composed with the new monodromy. Constant collars handle every
  integer seam. Translation in this presentation gives the new flow.
  Its time derivative descends to a continuous vector field and has
  nonzero angular component. The identity reparametrization works.
* To regularize a disk motion, interpolate its map and its inverse
  separately. At each refinement a radial compression, a finite word
  on smaller disks and a reverse compression replace an interpolation.
  Choose the compression after the word length is known. This bounds
  the velocity even for an arbitrarily long word. Small preimages of
  the disks bound the change of the inverse independently of time.
  Uniform limits give mutually inverse slices and a continuous velocity.
* Relative extension near an identity slice supplies the requisite
  finite words by connectedness of the time parameter. On the surface
  it also lets us exhaust by compact sets, protecting the earlier sets
  at each stage. Local stationarity takes care of the limiting time.
* The inputs ask for injective interpolations on closed annuli, once
  without and once with prescribed fixed patches. The inner map and
  the identity glue to the annular interpolation by radial intermediate
  values. A second use of the circle lift proves surjectivity.
-/

namespace Turn41610

section

/-! A lift along rays in the time variable. The base need not be connected. -/

private lemma angle_lift {X : Type*} [TopologicalSpace X]
    (g : ℝ × X → Circle) (hg : Continuous g) (hz : ∀ x, g (0, x) = 1) :
    ∃ u : ℝ × X → ℝ, Continuous u ∧ (∀ x, u (0, x) = 0) ∧ ∀ a, Circle.exp (u a) = g a := by
  let H : C(unitInterval × (ℝ × X), Circle) :=
    ⟨fun a => g (a.1.val * a.2.1, a.2.2), hg.comp (by fun_prop)⟩
  let Z : C(ℝ × X, ℝ) := .const _ 0
  have H₀ : ∀ a, H (0, a) = Circle.exp (Z a) := by
    intro a
    change g ((0 : unitInterval).val * a.1, a.2) = Circle.exp 0
    simp [hz]
  let U := Circle.isCoveringMap_exp.liftHomotopy H Z H₀
  have hu (s : unitInterval) (a : ℝ × X) : Circle.exp (U (s, a)) = g (s.val * a.1, a.2) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H Z H₀) (s, a)
  refine ⟨fun a => U (1, a), U.continuous.comp (continuous_const.prodMk continuous_id),
    fun x => ?_, fun a => ?_⟩
  · have h := Circle.isCoveringMap_exp.const_of_comp
      (g := fun s : unitInterval => U (s, (0, x)))
      (U.continuous.comp (continuous_id.prodMk continuous_const))
      (by intro s t; simp only [hu, mul_zero]) 1 0
    exact h.trans (Circle.isCoveringMap_exp.liftHomotopy_zero H Z H₀ (0, x))
  · simpa using hu 1 a

private lemma smooth_lift {E H X : Type*} [TopologicalSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
    {u : X → ℝ} (hc : Continuous u)
    (he : ContMDiff I (𝓡 1) ∞ (fun x => Circle.exp (u x))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ u := by
  intro x
  let g : X → Circle := fun y => Circle.exp (u y) / Circle.exp (u x)
  have hg : ContMDiff I (𝓡 1) ∞ g := he.div contMDiff_const
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere
  have hlog : ContDiffAt ℝ ∞ Complex.log (g x : ℂ) :=
    (Complex.contDiffAt_log (by simp [g])).restrict_scalars ℝ
  have harg : ContDiffAt ℝ ∞ (fun z : ℂ => z.arg) (g x : ℂ) :=
    by
      simp_rw [← Complex.log_im]
      exact Complex.imCLM.contDiff.contDiffAt.comp _ hlog
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (g y : ℂ).arg + u x) x :=
    (harg.contMDiffAt.comp x ((hcoe.comp hg) x)).add contMDiffAt_const
  apply hs.congr_of_eventuallyEq
  have hsmall : ∀ᶠ y in 𝓝 x, u y - u x ∈ Ioo (-π) π :=
    (hc.sub continuous_const).continuousAt (Ioo_mem_nhds (by simpa using Real.pi_pos)
      (by simpa using Real.pi_pos))
  filter_upwards [hsmall] with y hy
  have eq : g y = Circle.exp (u y - u x) := (Circle.exp_sub _ _).symm
  rw [eq, Circle.arg_exp hy.1 hy.2.le, sub_add_cancel]

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
    {p : W → Circle} {b : Circle} {i : L → W} {φ : Flow ℝ W}

private lemma marked (hb : fibred p b i) :
    ContMDiff (𝓡 2) (𝓡 3) ∞ i ∧ (∀ x, p (i x) = b) ∧
    ∃ e : L ≃ₜ {w : W // p w = b}, ∀ x, (e x).val = i x := by
  obtain ⟨U, e, _, hU, hs, ht, he, _, hp, hi⟩ := hb b
  have hm (x : L) : (b, x) ∈ e.source := by rw [hs]; exact hU
  have eq (x : L) := hi rfl x
  have hpi (x : L) : p (i x) = b := by rw [← eq, hp _ (hm x)]
  have sm : ContMDiff (𝓡 2) (𝓡 3) ∞ i := by
    rw [show i = e ∘ fun x => (b, x) from funext fun x => (eq x).symm]
    exact fun x => (he.contMDiffAt (e.open_source.mem_nhds (hm x))).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hmt (y : {w : W // p w = b}) : y.val ∈ e.target := by
    rw [ht]; exact show p y.val ∈ U from y.property.symm ▸ hU
  refine ⟨sm, hpi, ⟨{
    toFun := fun x => ⟨i x, hpi x⟩
    invFun := fun y => (e.symm y.val).2
    left_inv := fun x => by dsimp; rw [← eq, e.left_inv (hm x)]
    right_inv := fun y => by
      apply Subtype.ext
      change i (e.symm y.val).2 = y.val
      have h := hp _ (e.map_target (hmt y))
      rw [e.right_inv (hmt y), y.property] at h
      rw [← eq]
      exact (congrArg (fun z => e (z, (e.symm y.val).2)) h).trans (e.right_inv (hmt y))
    continuous_toFun := sm.continuous.subtype_mk _
    continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val hmt).snd
  }, fun _ => rfl⟩⟩

private lemma smooth_p (hb : fibred p b i) : ContMDiff (𝓡 3) (𝓡 1) ∞ p := by
  intro w
  obtain ⟨U, e, _, hU, _, ht, _, he, hp, _⟩ := hb (p w)
  have h : e.target ∈ 𝓝 w := e.open_target.mem_nhds (by rw [ht]; exact hU)
  apply (he.contMDiffAt h).fst.congr_of_eventuallyEq
  filter_upwards [h] with y hy
  exact (congrArg p (e.right_inv hy)).symm.trans (hp _ (e.map_target hy))

end

section

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
    {p : W → Circle} {b : Circle} {i : L → W} {φ : Flow ℝ W}

private lemma real_drop {g : ℝ → ℝ} {j : ℝ → Circle} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) (hj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ j)
    (h : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (j ∘ g) t ≠ 0) : deriv g t ≠ 0 := by
  intro hz
  have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t = 0 := by
    rw [mfderiv_eq_fderiv]
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_eq_smul_deriv, hz, smul_zero]
    rfl
  apply h
  rw [mfderiv_comp t ((hj _).mdifferentiableAt (by simp)) hg.mdifferentiableAt, he]
  exact ContinuousLinearMap.comp_zero _

private lemma regular_angle (hb : fibred p b i)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × W => φ a.1 a.2))
    (hn : ∀ w : W, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => p (φ t w)) 0 ≠ 0) :
    ∃ u : ℝ × L → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, u (0, x) = 0) ∧ (∀ t x, p (φ t (i x)) = Circle.exp (u (t, x)) * b) ∧
      ∀ x t, deriv (fun s => u (s, x)) t ≠ 0 := by
  have hi := (marked hb).1
  let g : ℝ × L → Circle := fun a => p (φ a.1 (i a.2)) / b
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 1) ∞ g :=
    ((smooth_p hb).comp (hs.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd)))).div_const b
  obtain ⟨u, hc, hz, hu⟩ := angle_lift g hg.continuous (by
    intro x
    change p (φ 0 (i x)) / b = 1
    rw [φ.map_zero_apply, (marked hb).2.1, div_self'])
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ u :=
    smooth_lift hc (by simp only [hu]; exact hg)
  have he (t : ℝ) (x : L) : p (φ t (i x)) = Circle.exp (u (t, x)) * b :=
    by rw [hu]; exact (div_mul_cancel _ _).symm
  refine ⟨u, hsm, hz, he, fun x t => ?_⟩
  let f : ℝ → ℝ := fun s => u (s, x)
  have hdf : ContDiff ℝ ∞ f :=
    contMDiff_iff_contDiff.mp (hsm.comp (contMDiff_id.prodMk contMDiff_const))
  let j : ℝ → Circle := fun v => Circle.exp v * b
  have hj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ j := contMDiff_circleExp.mul contMDiff_const
  have hne : deriv (fun s => f (s + t)) 0 ≠ 0 := by
    apply real_drop (j := j) ((hdf.comp (contDiff_id.add contDiff_const)).differentiable
      (by simp) 0) hj
    have hjg : j ∘ (fun s => f (s + t)) = fun s => p (φ s (φ t (i x))) := by
      funext s
      rw [← φ.map_add, he]
      rfl
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (j ∘ fun s => f (s + t)) 0 ≠ 0
    rw [hjg]
    exact hn _
  rwa [deriv_comp_add_const, zero_add] at hne

private lemma strict_of_regular {u : ℝ → ℝ} (hc : Continuous u) (hd : ∀ t, deriv u t ≠ 0) :
    StrictMono u ∨ StrictAnti u := by
  apply hc.strictMono_of_inj
  intro a b e
  rcases lt_trichotomy a b with h|h|h
  · obtain ⟨c, _, he⟩ := exists_deriv_eq_zero h hc.continuousOn e
    exact (hd _ he).elim
  · exact h
  · obtain ⟨c, _, he⟩ := exists_deriv_eq_zero h hc.continuousOn e.symm
    exact (hd _ he).elim

/-- The signed angular displacement in radians of one forward circuit. -/
private def Period (d : ℝ) : Prop := d = 2 * π ∨ d = -(2 * π)

private lemma Period.ne {d : ℝ} (hd : Period d) : d ≠ 0 := by
  rcases hd with rfl|rfl <;> have := Real.pi_pos <;> linarith

private lemma Period.exp_iff {d : ℝ} (hd : Period d) (s t : ℝ) :
    Circle.exp (s * d) = Circle.exp (t * d) ↔ ∃ n : ℤ, s = t + n := by
  have h : 2 * π ≠ 0 := by positivity
  rw [Circle.exp_eq_exp]
  rcases hd with rfl|rfl
  · simp only [← add_mul, mul_left_inj' h]
  · constructor
    · rintro ⟨n, he⟩
      exact ⟨-n, mul_right_cancel₀ h (by push_cast; linarith)⟩
    · rintro ⟨n, rfl⟩
      exact ⟨-n, by push_cast; ring⟩

private lemma Period.exp_one {d : ℝ} (hd : Period d) (t : ℝ) :
    Circle.exp (t * d) = 1 ↔ ∃ n : ℤ, t = n := by
  simpa using hd.exp_iff t 0

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L] in
private lemma choose_period {u : ℝ × L → ℝ} (hc : Continuous u) (hz : ∀ x, u (0, x) = 0)
    (hd : ∀ x t, deriv (fun s => u (s, x)) t ≠ 0) :
    ∃ d : L → ℝ, IsLocallyConstant d ∧ (∀ x, Period (d x)) ∧
      ∀ x, StrictMono (fun t => u (t, x) / d x) := by
  have hs (x : L) : StrictMono (fun t => u (t, x)) ∨ StrictAnti (fun t => u (t, x)) :=
    strict_of_regular (hc.comp (continuous_id.prodMk continuous_const)) (hd x)
  let d : L → ℝ := fun x => if 0 < u (1, x) then 2 * π else -(2 * π)
  have hc1 : Continuous (fun x => u (1, x)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have h1 (x : L) : 0 < u (1, x) ∨ u (1, x) < 0 := by
    rcases hs x with h|h
    · exact .inl (by simpa [hz] using h zero_lt_one)
    · exact .inr (by simpa [hz] using h zero_lt_one)
  refine ⟨d, (IsLocallyConstant.iff_eventually_eq _).mpr ?_, fun x => ?_, fun x => ?_⟩
  · intro x
    rcases h1 x with h|h
    · filter_upwards [hc1.continuousAt.eventually (lt_mem_nhds h)] with y hy
      simp only [d, if_pos h, if_pos (show 0 < u (1, y) from hy)]
    · filter_upwards [hc1.continuousAt.eventually (gt_mem_nhds h)] with y hy
      simp only [d, if_neg h.not_gt, if_neg (show u (1, y) < 0 from hy).not_gt]
  · unfold d Period
    split <;> simp
  · intro a c hac
    rcases hs x with h|h
    · have hp : 0 < u (1, x) := by simpa [hz] using h zero_lt_one
      simp only [d, if_pos hp]
      exact div_lt_div_of_pos_right (h hac) (by positivity)
    · have hp : u (1, x) < 0 := by simpa [hz] using h zero_lt_one
      simp only [d, if_neg hp.not_gt, div_neg, neg_lt_neg_iff]
      exact div_lt_div_of_pos_right (h hac) (by positivity)

end

section

variable {L W : Type*} [TopologicalSpace L] [TopologicalSpace W]
    {p : W → Circle} {b : Circle} {i : L → W} {φ : Flow ℝ W} {f : L → L}

/-- A strictly increasing clock with integer readings arbitrarily far along
each half orbit attains every real reading. -/
private lemma clock_onto {a : ℝ → ℝ} (ha : Continuous a) (hm : StrictMono a) (hz : a 0 = 0)
    (h : ∀ t, (∃ s, s < t ∧ ∃ n : ℤ, a s = n) ∧ (∃ s, t < s ∧ ∃ n : ℤ, a s = n)) :
    Surjective a := by
  have aux (k : ℕ) : (∃ s, ∃ n : ℤ, a s = n ∧ n ≤ -(k : ℤ)) ∧
      (∃ s, ∃ n : ℤ, a s = n ∧ (k : ℤ) ≤ n) := by
    induction k with
    | zero => exact ⟨⟨0, 0, by simpa using hz, by simp⟩, ⟨0, 0, by simpa using hz, by simp⟩⟩
    | succ k ih =>
      obtain ⟨⟨s, n, hn, hs⟩, ⟨t, m, hm', ht⟩⟩ := ih
      obtain ⟨s', hss, n', hn'⟩ := (h s).1
      obtain ⟨t', htt, m', hm''⟩ := (h t).2
      have h1 : n' < n := by exact_mod_cast (show (n' : ℝ) < n by rw [← hn', ← hn]; exact hm hss)
      have h2 : m < m' := by exact_mod_cast (show (m : ℝ) < m' by rw [← hm', ← hm'']; exact hm htt)
      exact ⟨⟨s', n', hn', by omega⟩, ⟨t', m', hm'', by omega⟩⟩
  intro y
  obtain ⟨k, hk⟩ := exists_nat_gt |y|
  obtain ⟨⟨s, n, hn, hs⟩, ⟨t, m, hm', ht⟩⟩ := aux k
  apply intermediate_value_univ s t ha
  rw [mem_Icc, hn, hm']
  have h1 : (n : ℝ) ≤ -(k : ℝ) := by exact_mod_cast hs
  have h2 : (k : ℝ) ≤ m := by exact_mod_cast ht
  exact ⟨h1.trans (abs_lt.mp hk).1.le, (abs_lt.mp hk).2.le.trans h2⟩

private lemma first_reading {a : ℝ → ℝ} (ha : Continuous a) (hm : StrictMono a) (hz : a 0 = 0)
    {t : ℝ} (ht : 0 < t) (hn : ∃ n : ℤ, a t = n)
    (h : ∀ s, 0 < s → s < t → a s ≠ 1) : a t = 1 := by
  have hl := hm ht
  rw [hz] at hl
  obtain ⟨n, en⟩ := hn
  have hn' : 0 < n := by exact_mod_cast (show (0 : ℝ) < n from en ▸ hl)
  have hge : 1 ≤ a t := by rw [en]; exact_mod_cast (show 1 ≤ n by omega)
  refine hge.eq_or_lt.elim Eq.symm fun hg => ?_
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 t ha (show (1 : ℝ) ∈ Icc (a 0) (a t)
    from ⟨by rw [hz]; norm_num, hg.le⟩)
  exact (h s (hm.lt_iff_lt.mp (by rw [hs, hz]; norm_num)) (hm.lt_iff_lt.mp
    (by rw [hs]; exact hg)) hs).elim

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]

private structure Clock (p : W → Circle) (b : Circle) (i : L → W) (φ : Flow ℝ W) where
  a : ℝ × L → ℝ
  d : L → ℝ
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ a
  regular : ∀ x t, deriv (fun s => a (s, x)) t ≠ 0
  mono : ∀ x, StrictMono (fun t => a (t, x))
  zero : ∀ x, a (0, x) = 0
  sign : IsLocallyConstant d
  period : ∀ x, Period (d x)
  proj : ∀ t x, p (φ t (i x)) = Circle.exp (a (t, x) * d x) * b

private lemma newClock [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (hb : fibred p b i)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × W => φ a.1 a.2))
    (hn : ∀ w : W, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => p (φ t w)) 0 ≠ 0) :
    Nonempty (Clock p b i φ) := by
  obtain ⟨u, hu, hz, he, hd⟩ := regular_angle hb hs hn
  obtain ⟨d, hloc, hp, hm⟩ := choose_period hu.continuous hz hd
  refine ⟨⟨fun a => u a / d a.2, d, ?_, ?_, hm, fun x => by simp [hz], hloc, hp, ?_⟩⟩
  · intro a
    have h : ContDiff ℝ ∞ (fun s : ℝ => s / d a.2) := contDiff_id.div_const _
    apply (h.contMDiff.contMDiffAt.comp a (hu a)).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (hloc.eventually_eq a.2)] with y hy
    exact congrArg (fun z => u y / z) hy
  · intro x t
    change deriv (fun s => u (s, x) / d x) t ≠ 0
    rw [deriv_div_const]
    exact div_ne_zero (hd x t) (hp x).ne
  · intro t x
    dsimp
    rw [div_mul_cancel₀ _ (hp x).ne, he]

namespace Clock
variable (C : Clock p b i φ)

private lemma cont (x : L) : Continuous (fun t => C.a (t, x)) :=
  C.smooth.continuous.comp (continuous_id.prodMk continuous_const)

private lemma marked_iff (t : ℝ) (x : L) :
    p (φ t (i x)) = b ↔ ∃ n : ℤ, C.a (t, x) = n := by
  rw [C.proj, mul_eq_right, (C.period x).exp_one]

private lemma onto (hr : hasReturn p b i φ f) (x : L) :
    Surjective (fun t => C.a (t, x)) := by
  refine clock_onto (C.cont x) (C.mono x) (C.zero x) (fun t => ?_)
  obtain ⟨⟨s, hs, h⟩, ⟨r, hr', h'⟩⟩ := (hr.1 b).2 (φ t (i x))
  exact ⟨⟨s + t, by linarith, (C.marked_iff _ _).mp (by rw [φ.map_add]; exact h)⟩,
    ⟨r + t, by linarith, (C.marked_iff _ _).mp (by rw [φ.map_add]; exact h')⟩⟩

private lemma at_return (hr : hasReturn p b i φ f) (x : L) :
    ∃ r, φ r (i x) = i (f x) ∧ C.a (r, x) = 1 := by
  obtain ⟨r, hr', he, h⟩ := hr.2 x
  have hi (y : L) : p (i y) = b := by simpa [C.zero] using C.proj 0 y
  refine ⟨r, he, first_reading (C.cont x) (C.mono x) (C.zero x) hr'
    ((C.marked_iff r x).mp (by rw [he, hi])) ?_⟩
  intro s hs hsr e
  exact h s hs hsr ((C.marked_iff s x).mpr ⟨1, by simpa using e⟩)

private lemma change_origin {r : ℝ} {x y : L} (e : φ r (i x) = i y) :
    C.d y = C.d x ∧ ∀ t : ℝ, C.a (t + r, x) = C.a (t, y) + C.a (r, x) := by
  have hb : p (i y) = b := by simpa [C.zero] using C.proj 0 y
  have h0 : Circle.exp (C.a (r, x) * C.d x) = 1 := by
    apply mul_right_cancel (b := b)
    rw [one_mul, ← C.proj, e, hb]
  have hu : (fun t => C.a (t + r, x) * C.d x) =
      fun t => C.a (t, y) * C.d y + C.a (r, x) * C.d x := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq
      (((C.cont x).comp (continuous_id.add continuous_const)).mul continuous_const)
      (((C.cont y).mul continuous_const).add continuous_const) _ 0
    · simp [C.zero]
    · funext t
      change Circle.exp (C.a (t + r, x) * C.d x) =
        Circle.exp (C.a (t, y) * C.d y + C.a (r, x) * C.d x)
      rw [Circle.exp_add, h0, mul_one]
      apply mul_right_cancel (b := b)
      rw [← C.proj, ← C.proj, φ.map_add, e]
  have hd : C.d y = C.d x := by
    have h := congrFun hu 1
    have hx : C.a (r, x) < C.a (1 + r, x) := C.mono x (by linarith)
    have hy : C.a (0, y) < C.a (1, y) := C.mono y zero_lt_one
    rw [C.zero] at hy
    rcases C.period x with ex|ex <;> rcases C.period y with ey|ey <;>
      rw [ex, ey] at h ⊢
    · nlinarith [mul_pos (sub_pos.mpr hx) Real.pi_pos, mul_pos hy Real.pi_pos]
    · nlinarith [mul_pos (sub_pos.mpr hx) Real.pi_pos, mul_pos hy Real.pi_pos]
  refine ⟨hd, fun t => mul_right_cancel₀ (C.period x).ne ?_⟩
  rw [add_mul, ← hd]
  simpa only [hd] using congrFun hu t

end Clock

end

section

/-! A scalar implicit function theorem with manifold parameters.
The algebraic left inverse is already defined globally. Local inverses from
the inverse function theorem therefore identify its germ without a
separate continuity assumption. -/

private lemma implicit_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a g : ℝ × E → ℝ} {s : ℝ} {y : E}
    (ha : ContDiffAt ℝ ∞ a (s, y)) (hd : deriv (fun t => a (t, y)) s ≠ 0)
    (hg : ∀ t z, g (a (t, z), z) = t) : ContDiffAt ℝ ∞ g (a (s, y), y) := by
  let D := fderiv ℝ a (s, y)
  have hda : HasFDerivAt a D (s, y) := (ha.differentiableAt (by simp)).hasFDerivAt
  have hn : D (1, 0) ≠ 0 := by
    have h : HasDerivAt (fun t => a (t, y)) (D (1, 0)) s :=
      hda.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    rwa [← h.deriv]
  let F : ℝ × E → ℝ × E := fun z => (a z, z.2)
  let A := D.prod (ContinuousLinearMap.snd ℝ ℝ E)
  have hin : Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨r, z⟩ e
    change (D (r, z), z) = (0, 0) at e
    obtain ⟨he, rfl⟩ := Prod.mk.inj e
    have hr : r • D (1, 0) = 0 := by
      rw [← map_smul]
      simpa using he
    rw [(smul_eq_zero.mp hr).resolve_right hn]
    rfl
  let A' := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hin, LinearMap.surjective_of_injective hin⟩).toContinuousLinearEquiv
  have hF : ContDiffAt ℝ ∞ F (s, y) := ha.prodMk contDiffAt_snd
  have hF' : HasFDerivAt F (A' : (ℝ × E) →L[ℝ] (ℝ × E)) (s, y) :=
    hda.prodMk hasFDerivAt_snd
  let e := hF.toOpenPartialHomeomorph F hF' (by simp)
  have hreg : ContDiffAt ℝ ∞ e.symm (F (s, y)) := hF.to_localInverse hF' (by simp)
  apply hreg.fst.congr_of_eventuallyEq
  have hem : F (s, y) ∈ e.target := hF.image_mem_toOpenPartialHomeomorph_target hF' (by simp)
  filter_upwards [e.open_target.mem_nhds hem] with z hz
  calc
    g z = g (F (e.symm z)) := congrArg g (e.right_inv hz).symm
    _ = (e.symm z).1 := hg _ _

variable {L W : Type*} [TopologicalSpace L] [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L] {p : W → Circle}
    {b : Circle} {i : L → W} {φ : Flow ℝ W} {f : L → L}

namespace Clock

variable (C : Clock p b i φ) (hr : hasReturn p b i φ f)

/-- Physical time at prescribed angular time. -/
private def time (z : ℝ × L) : ℝ := Function.invFun (fun t => C.a (t, z.2)) z.1

private lemma time_read (s : ℝ) (x : L) : C.time (C.a (s, x), x) = s :=
  Function.leftInverse_invFun (C.mono x).injective s

include hr in
private lemma read_time (s : ℝ) (x : L) : C.a (C.time (s, x), x) = s :=
  Function.rightInverse_invFun (C.onto hr x) s

private lemma time_zero (x : L) : C.time (0, x) = 0 := by
  simpa only [C.zero] using C.time_read 0 x

include hr in
private lemma smooth_time [IsManifold (𝓡 2) ∞ L] :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ C.time := by
  rintro ⟨t, x⟩
  let e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  let s := C.time (t, x)
  have hx : x ∈ e.source := mem_chart_source _ _
  have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hx
  have hi : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e.symm (e x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (e.map_source hx)
  let a := fun z : ℝ × EuclideanSpace ℝ (Fin 2) => C.a (z.1, e.symm z.2)
  let g := fun z : ℝ × EuclideanSpace ℝ (Fin 2) => C.time (z.1, e.symm z.2)
  have ha : ContDiffAt ℝ ∞ a (s, e x) := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (C.smooth _).comp _ (contDiffAt_fst.contMDiffAt.prodMk
      (hi.comp (s, e x) (f := Prod.snd) contDiffAt_snd.contMDiffAt))
  have hd : deriv (fun r => a (r, e x)) s ≠ 0 := C.regular (e.symm (e x)) s
  have h := implicit_scalar (g := g) ha hd (fun r z => C.time_read r (e.symm z))
  have he : a (s, e x) = t := by
    change C.a (C.time (t, x), e.symm (e x)) = t
    rw [e.left_inv hx, C.read_time hr]
  rw [he] at h
  have hcoord : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ (fun z : ℝ × L => (z.1, e z.2)) (t, x) :=
    contMDiffAt_fst.prodMk_space (hc.comp _ contMDiffAt_snd)
  apply (h.contMDiffAt.comp (t, x) hcoord).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually (e.open_source.mem_nhds hx)] with z hz
  change C.time z = C.time (z.1, e.symm (e z.2))
  rw [e.left_inv hz]

private def cover (z : ℝ × L) : W := φ (C.time z) (i z.2)

include hr in
private lemma smooth_cover [IsManifold (𝓡 2) ∞ L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    (hb : fibred p b i)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × W => φ a.1 a.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ C.cover :=
  hs.comp ((C.smooth_time hr).prodMk ((marked hb).1.comp contMDiff_snd))

include hr in
private lemma local_cover [IsManifold (𝓡 2) ∞ L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    (hb : fibred p b i) : IsLocalHomeomorph C.cover := by
  obtain ⟨e, he⟩ := (marked hb).2.2
  let T : (ℝ × L) ≃ₜ (ℝ × L) := {
    toFun := fun z => (C.time z, z.2)
    invFun := fun z => (C.a z, z.2)
    left_inv := fun z => Prod.ext (C.read_time hr z.1 z.2) rfl
    right_inv := fun z => Prod.ext (C.time_read z.1 z.2) rfl
    continuous_toFun := (C.smooth_time hr).continuous.prodMk continuous_snd
    continuous_invFun := C.smooth.continuous.prodMk continuous_snd
  }
  let E := T.trans ((Homeomorph.refl ℝ).prodCongr e)
  have heq : C.cover = (fun z : ℝ × {w : W // p w = b} => φ z.1 z.2.val) ∘ E := by
    funext z
    change φ (C.time z) (i z.2) = φ (C.time z) (e z.2).val
    rw [he]
  rw [heq]
  exact (hr.1 b).1.comp E.isLocalHomeomorph

end Clock

end

section

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    {p : W → Circle} {b : Circle} {i : L → W} {φ : Flow ℝ W} {f h : L ≃ₜ L}

/-- A presentation of W by a real parameter and a marked fibre. The two
separation conditions avoid any need to put a manifold structure on a quotient. -/
private structure Suspension (p : W → Circle) (b : Circle) (i : L → W) (f : L ≃ₜ L) where
  q : ℝ × L → W
  d : L → ℝ
  period : ∀ x, Period (d x)
  sign : IsLocallyConstant d
  proj : ∀ t x, p (q (t, x)) = Circle.exp (t * d x) * b
  zero : ∀ x, q (0, x) = i x
  shift : ∀ t x, q (t + 1, x) = q (t, f x)
  loc : IsLocalHomeomorph q
  onto : Surjective q
  sep : ∀ {s t x y}, q (s, x) = q (t, y) → ∃ n : ℤ, s = t + n
  inj : ∀ t, Injective (fun x => q (t, x))

namespace Clock
variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
    (C : Clock p b i φ) (hr : hasReturn p b i φ f)
include hr

private lemma coord_eq {s t : ℝ} {x y : L} (e : C.cover (s, x) = C.cover (t, y)) :
    ∃ r : ℝ, φ r (i x) = i y ∧ s = t + C.a (r, x) := by
  let r := C.time (s, x) - C.time (t, y)
  have he : φ r (i x) = i y := by
    rw [show r = -C.time (t, y) + C.time (s, x) by dsimp [r]; ring, φ.map_add]
    change φ _ (C.cover (s, x)) = _
    rw [e]
    unfold cover
    rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  refine ⟨r, he, ?_⟩
  have eq := (C.change_origin he).2 (C.time (t, y))
  rw [show C.time (t, y) + r = C.time (s, x) by dsimp [r]; ring,
    C.read_time hr, C.read_time hr] at eq
  exact eq

private lemma cover_shift (t : ℝ) (x : L) : C.cover (t + 1, x) = C.cover (t, f x) := by
  obtain ⟨r, he, ha⟩ := C.at_return hr x
  have h := (C.change_origin he).2 (C.time (t, f x))
  rw [C.read_time hr, ha] at h
  have heq : C.time (t + 1, x) = C.time (t, f x) + r := by
    rw [← h, C.time_read]
  unfold cover
  dsimp only
  rw [heq, φ.map_add, he]

private lemma cover_surjective [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    (hb : fibred p b i) : Surjective C.cover := by
  obtain ⟨e, he⟩ := (marked hb).2.2
  intro w
  obtain ⟨s, _, hs⟩ := ((hr.1 b).2 w).1
  obtain ⟨x, hx⟩ := e.surjective ⟨φ s w, hs⟩
  have h : i x = φ s w := (he x).symm.trans (congrArg Subtype.val hx)
  refine ⟨(C.a (-s, x), x), ?_⟩
  change φ (C.time (C.a (-s, x), x)) (i x) = _
  rw [C.time_read, h, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]

private def presentation [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 2) ∞ L]
    (hb : fibred p b i) (ret : hasReturn p b i φ f) : Suspension p b i f where
  q := C.cover
  d := C.d
  period := C.period
  sign := C.sign
  proj := by
    intro t x
    change p (φ (C.time (t, x)) (i x)) = _
    rw [C.proj, C.read_time ret]
  zero := fun x => by
    change φ (C.time (0, x)) (i x) = _
    rw [C.time_zero, φ.map_zero_apply]
  shift := C.cover_shift ret
  loc := C.local_cover ret hb
  onto := C.cover_surjective ret hb
  sep := by
    intro s t x y he
    obtain ⟨r, hr', h⟩ := C.coord_eq ret he
    obtain ⟨n, hn⟩ := (C.marked_iff r x).mp (by rw [hr', (marked hb).2.1])
    exact ⟨n, h.trans (congrArg (t + ·) hn)⟩
  inj := by
    intro t x y he
    obtain ⟨r, hr', h⟩ := C.coord_eq ret he
    have hz : r = 0 := (C.mono x).injective (by
      rw [C.zero]
      linarith)
    rw [hz, φ.map_zero_apply] at hr'
    obtain ⟨e, he'⟩ := (marked hb).2.2
    exact e.injective (Subtype.ext (by rw [he', he', hr']))

end Clock

private lemma all_int {P : ℤ → Prop} (h0 : P 0) (hs : ∀ n, P n ↔ P (n + 1)) (n : ℤ) : P n := by
  induction n using Int.induction_on with
  | zero => exact h0
  | succ n ih => exact (hs _).mp ih
  | pred n ih => apply (hs _).mpr; simpa using ih

namespace Suspension
variable (S : Suspension p b i f)

private lemma shift_int (n : ℤ) (t : ℝ) (x : L) : S.q (t + n, x) = S.q (t, (f ^ n) x) := by
  suffices h : ∀ n : ℤ, ∀ y, S.q (t + n, y) = S.q (t, (f ^ n) y) from h n x
  apply all_int
  · intro y
    simp
  · intro k
    have he (z : L) : S.q (t + ((k + 1 : ℤ) : ℝ), z) = S.q (t + k, f z) := by
      rw [Int.cast_add, Int.cast_one, ← add_assoc, S.shift]
    simp only [he, zpow_add, zpow_one, Homeomorph.mul_apply]
    exact f.surjective.forall

private lemma congr_shift {s t : ℝ} {x y : L} (e : S.q (s, x) = S.q (t, y)) (u : ℝ) :
    S.q (u + s, x) = S.q (u + t, y) := by
  obtain ⟨n, rfl⟩ := S.sep e
  rw [S.shift_int] at e
  rw [← add_assoc, S.shift_int, S.inj t e]

private def move (u : ℝ) (w : W) : W :=
  S.q (u + (S.onto.hasRightInverse.choose w).1, (S.onto.hasRightInverse.choose w).2)

private lemma move_q (u s : ℝ) (x : L) : S.move u (S.q (s, x)) = S.q (u + s, x) :=
  S.congr_shift (S.onto.hasRightInverse.choose_spec (S.q (s, x))) u

private lemma quotient : Topology.IsQuotientMap S.q :=
  S.loc.isOpenMap.isQuotientMap S.loc.continuous S.onto

private def flow : Flow ℝ W where
  toFun := S.move
  cont' := by
    have hq : Topology.IsQuotientMap (Prod.map (id : ℝ → ℝ) S.q) :=
      (IsOpenMap.id.prodMap S.loc.isOpenMap).isQuotientMap
        (continuous_id.prodMap S.loc.continuous) (surjective_id.prodMap S.onto)
    rw [hq.continuous_iff]
    have he : uncurry S.move ∘ Prod.map (id : ℝ → ℝ) S.q =
        fun z : ℝ × ℝ × L => S.q (z.1 + z.2.1, z.2.2) := by
      funext z
      exact S.move_q _ _ _
    rw [he]
    exact S.loc.continuous.comp ((continuous_fst.add continuous_snd.fst).prodMk continuous_snd.snd)
  map_add' := by
    intro t s w
    obtain ⟨⟨r, x⟩, rfl⟩ := S.onto w
    rw [S.move_q, S.move_q, S.move_q, add_assoc]
  map_zero' := by
    intro w
    obtain ⟨⟨r, x⟩, rfl⟩ := S.onto w
    rw [S.move_q, zero_add]

private lemma flow_q (u s : ℝ) (x : L) : S.flow u (S.q (s, x)) = S.q (u + s, x) :=
  S.move_q u s x

end Suspension

end

section

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    {p : W → Circle} {b : Circle} {i : L → W} {ψ : Flow ℝ W} {f : L ≃ₜ L}

private lemma local_criterion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hc : Continuous g) (ho : IsOpenMap g) (hi : IsLocallyInjective g) :
    IsLocalHomeomorph g := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x => ?_
  obtain ⟨U, hU, hx, hin⟩ := hi x
  refine ⟨U, hU.mem_nhds hx, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ (ho.comp hU.isOpenMap_subtype_val)⟩
  exact fun a b e => Subtype.ext (hin a.property b.property e)

private lemma open_relative {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X → Y} {e : X → Z} (he : Topology.IsInducing e)
    (h : ∀ x, ∃ a : Y → Z, Tendsto a (𝓝 (g x)) (𝓝 (e x)) ∧
      ∀ᶠ y in 𝓝 (g x), ∃ z, e z = a y ∧ g z = y) : IsOpenMap g := by
  intro U hU
  obtain ⟨V, hv, rfl⟩ := he.isOpen_iff.mp hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hu⟩ := h x
  filter_upwards [ha (hv.mem_nhds hx), hu] with y hy h'
  obtain ⟨z, hz, hzy⟩ := h'
  exact ⟨z, show e z ∈ V by rw [hz]; exact hy, hzy⟩

private lemma orbit_chart {d : ℝ} (hd : Period d) (z : Circle) :
    IsLocalHomeomorph (fun t : ℝ => Circle.exp (t * d) * z) :=
  (Homeomorph.mulRight z).isLocalHomeomorph.comp
    (isLocalHomeomorph_circleExp.comp (Homeomorph.mulRight₀ d hd.ne).isLocalHomeomorph)

/-- The same sign applies to all times on a neighbourhood of each orbit origin. -/
private def Angular (p : W → Circle) (ψ : Flow ℝ W) : Prop :=
  ∀ w, ∃ d, Period d ∧ ∀ᶠ y in 𝓝 w, ∀ s, p (ψ s y) = Circle.exp (s * d) * p y

private lemma Angular.locally_inj (h : Angular p ψ) (z : Circle) :
    IsLocallyInjective (fun a : ℝ × {w : W // p w = z} => ψ a.1 a.2.val) := by
  rintro ⟨s, w⟩
  obtain ⟨d, hd, he⟩ := h w.val
  obtain ⟨V, hv, hop, hw⟩ := mem_nhds_iff.mp he
  obtain ⟨U, hu, hs, hin⟩ := (orbit_chart hd z).isLocallyInjective s
  refine ⟨U ×ˢ (Subtype.val ⁻¹' V), hu.prod (hop.preimage continuous_subtype_val),
    ⟨hs, hw⟩, ?_⟩
  rintro ⟨r, a⟩ ⟨hr, ha⟩ ⟨t, b⟩ ⟨ht, hb⟩ e
  change ψ r a.val = ψ t b.val at e
  have heq : r = t := by
    apply hin hr ht
    have e' := congrArg p e
    rw [hv ha r, hv hb t, a.property, b.property] at e'
    exact e'
  subst t
  have e' := congrArg (ψ (-r)) e
  rw [← ψ.map_add, ← ψ.map_add, neg_add_cancel, ψ.map_zero_apply, ψ.map_zero_apply] at e'
  exact Prod.ext rfl (Subtype.ext e')

private lemma Angular.open_map (hp : Continuous p) (h : Angular p ψ) (z : Circle) :
    IsOpenMap (fun a : ℝ × {w : W // p w = z} => ψ a.1 a.2.val) := by
  have he : Topology.IsInducing (fun a : ℝ × {w : W // p w = z} => (a.1, a.2.val)) :=
    Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  apply open_relative he
  rintro ⟨s, w⟩
  obtain ⟨d, hd, hu⟩ := h w.val
  let G := fun t : ℝ => Circle.exp (t * d) * z
  have hg : IsLocalHomeomorph G := orbit_chart hd z
  let e := hg.localInverseAt s
  let τ := fun y => e (p y)
  have hs : p (ψ s w.val) = G s := by rw [hu.self_of_nhds s, w.property]
  have hτ : Tendsto τ (𝓝 (ψ s w.val)) (𝓝 s) := by
    have hc : ContinuousAt e (G s) := e.continuousAt hg.apply_self_mem_localInverseAt_source
    have heq : e (G s) = s := hg.localInverseAt_apply_self
    have ht := hp.tendsto (ψ s w.val)
    rw [hs] at ht
    have hl := hc.tendsto.comp ht
    rw [heq] at hl
    exact hl
  let a := fun y => ψ (-τ y) y
  have ha : Tendsto a (𝓝 (ψ s w.val)) (𝓝 w.val) := by
    have ht := (ψ.cont'.tendsto (-s, ψ s w.val)).comp (hτ.neg.prodMk_nhds tendsto_id)
    change Tendsto a _ (𝓝 (ψ (-s) (ψ s w.val))) at ht
    rwa [← ψ.map_add, neg_add_cancel, ψ.map_zero_apply] at ht
  refine ⟨fun y => (τ y, a y), hτ.prodMk_nhds ha, ?_⟩
  have hu' : ∀ᶠ y in 𝓝 (ψ s w.val), p y ∈ e.source :=
    hp.continuousAt.eventually (e.open_source.mem_nhds (by
      rw [hs]; exact hg.apply_self_mem_localInverseAt_source))
  filter_upwards [hu', ha.eventually hu] with y hy hdir
  have hya : ψ (τ y) (a y) = y := by
    dsimp [a]
    rw [← ψ.map_add, add_neg_cancel, ψ.map_zero_apply]
  have hpz : p (a y) = z := by
    have h1 : G (τ y) = p y := hg.apply_localInverseAt_of_mem hy
    have h2 := hdir (τ y)
    rw [hya, ← h1] at h2
    exact (mul_left_cancel h2).symm
  exact ⟨(τ y, ⟨a y, hpz⟩), rfl, hya⟩

private lemma Angular.local_section (h : Angular p ψ) (hp : Continuous p) (z : Circle) :
    IsLocalHomeomorph (fun a : ℝ × {w : W // p w = z} => ψ a.1 a.2.val) :=
  local_criterion (ψ.continuous continuous_fst continuous_snd.subtype_val)
    (h.open_map hp z) (h.locally_inj z)

namespace Suspension
variable (S : Suspension p b i f)

private lemma angular : Angular p S.flow := by
  intro w
  obtain ⟨⟨r, x⟩, rfl⟩ := S.onto w
  refine ⟨S.d x, S.period x, ?_⟩
  rw [← S.loc.map_nhds_eq, eventually_map]
  filter_upwards [(S.sign.comp_continuous continuous_snd).eventually_eq (r, x)] with a ha
  intro t
  change S.d a.2 = S.d x at ha
  rw [S.flow_q, S.proj, S.proj, ha, add_mul, Circle.exp_add, mul_assoc]

private lemma visits (z : Circle) (w : W) :
    (∃ t : ℝ, t < 0 ∧ p (S.flow t w) = z) ∧ (∃ t : ℝ, 0 < t ∧ p (S.flow t w) = z) := by
  obtain ⟨d, hd, hv⟩ := S.angular w
  obtain ⟨v, he⟩ := Circle.exp_surjective (z / p w)
  let u := v / d
  have h (n : ℤ) : p (S.flow (u + n) w) = z := by
    rw [hv.self_of_nhds, (hd.exp_iff (u + n) u).mpr ⟨n, rfl⟩, show u * d = v from
      div_mul_cancel₀ v hd.ne, he, div_mul_cancel]
  obtain ⟨k, hk⟩ := exists_nat_gt |u|
  exact ⟨⟨_, by push_cast; linarith [(abs_lt.mp hk).2], h (-(k : ℤ))⟩,
    ⟨_, by push_cast; linarith [(abs_lt.mp hk).1], h k⟩⟩

private lemma returns (hp : Continuous p) : hasReturn p b i S.flow f := by
  refine ⟨fun z => ⟨S.angular.local_section hp z, S.visits z⟩, fun x => ⟨1, one_pos, ?_, ?_⟩⟩
  · rw [← S.zero, S.flow_q, add_zero, ← zero_add (1 : ℝ), S.shift, S.zero]
  · intro s hs hs1 he
    rw [← S.zero, S.flow_q, add_zero, S.proj, mul_eq_right, (S.period x).exp_one] at he
    obtain ⟨n, rfl⟩ := he
    have h1 : 0 < n := by exact_mod_cast hs
    have h2 : n < 1 := by exact_mod_cast hs1
    omega

end Suspension

end

section

/-! Differentiability only along time, with jointly continuous tangent.
No differentiability of a change of the spatial label is required. -/

section Velocity
variable {E H M X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace X] [TopologicalSpace Y]

private def vel (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (t : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)

private def jet (I : ModelWithCorners ℝ E H) (x : M) (v : E) : TangentBundle I M := ⟨x, v⟩

private def speed (I : ModelWithCorners ℝ E H) (q : ℝ × X → M) (a : ℝ × X) : TangentBundle I M :=
  jet I (q a) (vel I (fun t => q (t, a.2)) a.1)

private structure TimeC1 (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (q : ℝ × X → M) : Prop where
  diff : ∀ x t, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => q (s, x)) t
  cont : Continuous (speed I q)

variable {I : ModelWithCorners ℝ E H} {q : ℝ × X → M}

private lemma vel_congr {γ η : ℝ → M} {t : ℝ} (eq : γ =ᶠ[𝓝 t] η) :
    vel I γ t = vel I η t := by
  unfold vel
  rw [eq.mfderiv_eq]
  rfl

private lemma vel_add {γ : ℝ → M} (t r : ℝ) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t + r)) :
    vel I (fun s => γ (s + r)) t = vel I γ (t + r) := by
  have he : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => s + r) t (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id (𝕜 := ℝ) t).add_const r)
  have hm := (hd.hasMFDerivAt.comp t he).mfderiv
  change mfderiv 𝓘(ℝ, ℝ) I (γ ∘ fun s => s + r) t (1 : ℝ) = _
  rw [hm]
  rfl

private lemma TimeC1.relabel [IsManifold I 1 M] (hq : TimeC1 I q) (r : ℝ) {g : Y → X} (hg : Continuous g) :
    TimeC1 I (fun a : ℝ × Y => q (a.1 + r, g a.2)) := by
  constructor
  · intro y t
    exact (hq.diff (g y) (t + r)).comp t (f := fun s => s + r)
      (differentiableAt_id.add_const r).mdifferentiableAt
  · have he : speed I (fun a : ℝ × Y => q (a.1 + r, g a.2)) =
        speed I q ∘ fun a => (a.1 + r, g a.2) := by
      funext a
      unfold speed
      simp only [Function.comp_apply]
      rw [vel_add a.1 r (hq.diff (g a.2) (a.1 + r))]
    rw [he]
    exact hq.cont.comp ((continuous_fst.add continuous_const).prodMk (hg.comp continuous_snd))

omit [ChartedSpace H M] [TopologicalSpace M] in
private lemma along_time {q' : ℝ × X → M} {a : ℝ × X} (he : q =ᶠ[𝓝 a] q') :
    (fun s => q (s, a.2)) =ᶠ[𝓝 a.1] (fun s => q' (s, a.2)) :=
  he.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto a.1)

private lemma speed_local {q' : ℝ × X → M} {a : ℝ × X} (he : q =ᶠ[𝓝 a] q') :
    speed I q =ᶠ[𝓝 a] speed I q' := by
  filter_upwards [eventually_eventually_nhds.mpr he] with b hb
  unfold speed
  rw [show q b = q' b from hb.self_of_nhds, vel_congr (along_time hb)]

private lemma timeC1_local [IsManifold I 1 M] (h : ∀ a, ∃ q', TimeC1 I q' ∧ q =ᶠ[𝓝 a] q') : TimeC1 I q := by
  constructor
  · intro x t
    obtain ⟨q', hq', he⟩ := h (t, x)
    exact (along_time he).mdifferentiableAt_iff.mpr (hq'.diff x t)
  · refine continuous_iff_continuousAt.mpr fun a => ?_
    obtain ⟨q', hq', he⟩ := h a
    exact hq'.cont.continuousAt.congr_of_eventuallyEq (speed_local he)

private lemma TimeC1.graph [IsManifold I 1 M] (hq : TimeC1 I q) :
    TimeC1 (𝓘(ℝ, ℝ).prod I) (fun z : ℝ × X => (z.1, q z)) := by
  constructor
  · exact fun x t => mdifferentiableAt_id.prodMk (hq.diff x t)
  · have ht : Continuous (fun a : ℝ × X => jet 𝓘(ℝ, ℝ) a.1 (1 : ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_fst.prodMk continuous_const)
    have hc : Continuous (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I M).symm :=
      (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
    apply (hc.comp (ht.prodMk hq.cont)).congr
    intro a
    have eq : vel (𝓘(ℝ, ℝ).prod I) (fun t => (t, q (t, a.2))) a.1 =
        ((1 : ℝ), vel I (fun t => q (t, a.2)) a.1) := by
      have he := mfderiv_prodMk (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ))) (hq.diff a.2 a.1)
      rw [mfderiv_id] at he
      exact DFunLike.congr_fun he (1 : ℝ)
    change _ = jet _ _ (vel _ (fun t => (t, q (t, a.2))) a.1)
    rw [eq]
    rfl

private lemma TimeC1.post {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
    {J : ModelWithCorners ℝ F G} [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : M → N} (hq : TimeC1 I q) (hg : ContMDiff I J ∞ g) : TimeC1 J (g ∘ q) := by
  constructor
  · exact fun x t => ((hg _).mdifferentiableAt (by simp)).comp t (hq.diff x t)
  · apply ((hg.continuous_tangentMap (by simp)).comp hq.cont).congr
    intro a
    exact (tangentMap_comp_at (⟨a.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
      ((hg _).mdifferentiableAt (by simp)) (hq.diff a.2 a.1)).symm

end Velocity

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    {p : W → Circle} {b : Circle} {i : L → W} {ψ : Flow ℝ W} {f : L ≃ₜ L}

/-- The angle itself is a smooth test function for nonvanishing at the origin. -/
private lemma angular_regular {γ : ℝ → W} {d : ℝ} (hp : ContMDiff (𝓡 3) (𝓡 1) ∞ p)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0)
    (he : ∀ t, p (γ t) = Circle.exp (t * d) * p (γ 0)) (hd : d ≠ 0) :
    vel (𝓡 3) γ 0 ≠ 0 := by
  let g := fun w => p w / p (γ 0)
  let j := fun w => (g w : ℂ).arg
  have hg : ContMDiff (𝓡 3) (𝓡 1) ∞ g := hp.div_const _
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere
  have hlog : ContDiffAt ℝ ∞ Complex.log (g (γ 0) : ℂ) :=
    (Complex.contDiffAt_log (by simp [g])).restrict_scalars ℝ
  have hj : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ j (γ 0) := by
    have harg : ContDiffAt ℝ ∞ (fun z : ℂ => z.arg) (g (γ 0) : ℂ) := by
      simp_rw [← Complex.log_im]
      exact Complex.imCLM.contDiff.contDiffAt.comp _ hlog
    exact harg.contMDiffAt.comp (γ 0) ((hcoe.comp hg) (γ 0))
  have h : j ∘ γ =ᶠ[𝓝 0] fun t => t * d := by
    have hc : Continuous (fun t : ℝ => t * d) := continuous_id.mul continuous_const
    have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), t * d ∈ Ioo (-π) π :=
      hc.continuousAt (Ioo_mem_nhds (by simpa using Real.pi_pos) (by simpa using Real.pi_pos))
    filter_upwards [hsmall] with t ht
    have eg : g (γ t) = Circle.exp (t * d) := by
      change p (γ t) / p (γ 0) = _
      rw [he t, mul_div_cancel_right]
    change (g (γ t) : ℂ).arg = _
    rw [eg, Circle.arg_exp ht.1 ht.2.le]
  intro hv
  have heq : vel 𝓘(ℝ, ℝ) (j ∘ γ) 0 = d := by
    rw [vel_congr h]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => t * d) 0 (1 : ℝ) = _
    rw [mfderiv_eq_fderiv]
    change deriv (fun t => t * d) 0 = d
    simp
  apply hd
  rw [← heq]
  have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) = 0 := hv
  exact (mfderiv_comp_apply 0 (hj.mdifferentiableAt (by simp)) hγ (1 : ℝ)).trans
    ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) j (γ 0)) hz).trans (map_zero _))

namespace Suspension
variable [IsManifold (𝓡 3) 1 W]
variable (S : Suspension p b i f)

private def field (w : W) : TangentSpace (𝓡 3) w :=
  vel (E := EuclideanSpace ℝ (Fin 3)) (𝓡 3) (fun s => S.flow s w) 0

private lemma orbit_diff (h : TimeC1 (𝓡 3) S.q) (w : W) (t : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => S.flow s w) t := by
  obtain ⟨⟨r, x⟩, rfl⟩ := S.onto w
  simp only [S.flow_q]
  exact (h.relabel r (continuous_id (X := L))).diff x t

private lemma field_q (h : TimeC1 (𝓡 3) S.q) (x : L) (t : ℝ) :
    (S.field (S.q (t, x)) : EuclideanSpace ℝ (Fin 3)) = vel (𝓡 3) (fun s => S.q (s, x)) t := by
  unfold field
  simp only [S.flow_q]
  have h' := vel_add 0 t (h.diff x (0 + t))
  simp only [zero_add] at h'
  exact h'

private lemma continuous_field (h : TimeC1 (𝓡 3) S.q) :
    Continuous (fun w => (⟨w, S.field w⟩ : TangentBundle (𝓡 3) W)) := by
  rw [S.quotient.continuous_iff]
  apply h.cont.congr
  rintro ⟨t, x⟩
  change jet (𝓡 3) _ _ = jet (𝓡 3) (S.q (t, x)) (S.field (S.q (t, x)))
  rw [S.field_q h]

private lemma nonzero (h : TimeC1 (𝓡 3) S.q) (hp : ContMDiff (𝓡 3) (𝓡 1) ∞ p) (w : W) :
    S.field w ≠ 0 := by
  obtain ⟨d, hd, he⟩ := S.angular w
  exact angular_regular hp (S.orbit_diff h w 0)
    (fun t => by rw [S.flow.map_zero_apply]; exact he.self_of_nhds t) hd.ne

private lemma integral (h : TimeC1 (𝓡 3) S.q) (w : W) :
    IsMIntegralCurve (I := 𝓡 3) (fun s => S.flow s w) S.field := by
  obtain ⟨⟨r, x⟩, rfl⟩ := S.onto w
  simp only [S.flow_q]
  apply IsMIntegralCurve.comp_add (γ := fun t => S.q (t, x))
  intro t
  apply (h.diff x t).hasMFDerivAt.congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  change _ = (1 : ℝ) • S.field (S.q (t, x))
  rw [one_smul]
  exact (S.field_q h x t).symm

end Suspension

end

section

variable {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    {p : W → Circle} {b : Circle} {i : L → W} {f h : L ≃ₜ L}

private lemma loc_of_germs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}
    (h : ∀ x, ∃ g, IsLocalHomeomorph g ∧ q =ᶠ[𝓝 x] g) : IsLocalHomeomorph q := by
  apply IsLocalHomeomorph.mk
  intro x
  obtain ⟨g, hg, he⟩ := h x
  obtain ⟨e, hx, rfl⟩ := hg x
  obtain ⟨U, hu, hop, hx'⟩ := mem_nhds_iff.mp he
  refine ⟨e.restr U, ?_, ?_⟩
  · rw [e.restr_source' U hop]; exact ⟨hx, hx'⟩
  · rw [e.restr_source' U hop]
    exact fun _ hy => hu hy.2

/-- An isotopy with constant collars. All parameters are real, so there
are no one-sided derivatives or tangent bundles with corners to identify. -/
private structure Collar (f h : L ≃ₜ L) where
  K : ℝ → L ≃ₜ L
  cont : Continuous (fun a : ℝ × L => K a.1 a.2)
  back : Continuous (fun a : ℝ × L => (K a.1).symm a.2)
  left : ∀ t, t ≤ 1 / 4 → ∀ x, K t x = x
  right : ∀ t, 3 / 4 ≤ t → ∀ x, f (K t x) = h x

namespace Collar
variable (A : Collar f h) (S : Suspension p b i f)

private def graph : (ℝ × L) ≃ₜ (ℝ × L) where
  toFun := fun a => (a.1, A.K a.1 a.2)
  invFun := fun a => (a.1, (A.K a.1).symm a.2)
  left_inv := fun a => Prod.ext rfl ((A.K a.1).symm_apply_apply a.2)
  right_inv := fun a => Prod.ext rfl ((A.K a.1).apply_symm_apply a.2)
  continuous_toFun := continuous_fst.prodMk A.cont
  continuous_invFun := continuous_fst.prodMk A.back

private def twist (a : ℝ × L) : W :=
  S.q (Int.fract a.1, A.K (Int.fract a.1) ((h ^ ⌊a.1⌋) a.2))

private lemma twist_add (s : ℝ) (n : ℤ) (x : L) :
    A.twist S (s + n, x) = A.twist S (s, (h ^ n) x) := by
  simp only [twist, Int.fract_add_intCast, Int.floor_add_intCast, zpow_add, Homeomorph.mul_apply]

private lemma twist_base {s : ℝ} (hs : -(1 / 4) < s) (hu : s < 1) (x : L) :
    A.twist S (s, x) = S.q (s, A.K s x) := by
  have hbase (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (y : L) :
      A.twist S (t, y) = S.q (t, A.K t y) := by
    have h0 := Int.floor_eq_zero_iff.mpr (show t ∈ Ico (0 : ℝ) 1 from ⟨ht, ht'⟩)
    simp [twist, Int.fract, h0]
  rcases le_or_gt 0 s with hp|hp
  · exact hbase s hp hu x
  have e := A.twist_add S s 1 (h.symm x)
  rw [Int.cast_one, zpow_one, h.apply_symm_apply, hbase _ (by linarith) (by linarith),
    S.shift, A.right _ (by linarith), h.apply_symm_apply] at e
  rw [A.left s (by linarith)]
  exact e.symm

private lemma twist_germ (a : ℝ × L) :
    ∃ n : ℤ, A.twist S =ᶠ[𝓝 a] fun z => (S.q ∘ A.graph) (z.1 + -(n : ℝ), (h ^ n) z.2) := by
  let n := ⌊a.1⌋
  have h1 : -(1 / 4) < a.1 + -(n : ℝ) := by
    have h : (n : ℝ) ≤ a.1 := Int.floor_le a.1
    linarith
  have h2 : a.1 + -(n : ℝ) < 1 := by
    have h : a.1 < (n : ℝ) + 1 := Int.lt_floor_add_one a.1
    linarith
  have hc : Continuous (fun z : ℝ × L => z.1 + -(n : ℝ)) := continuous_fst.add continuous_const
  refine ⟨n, ?_⟩
  filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds h1 h2)] with z hz
  have he := A.twist_add S (z.1 + -(n : ℝ)) n z.2
  rw [show z.1 + -(n : ℝ) + n = z.1 by ring, A.twist_base S hz.1 hz.2] at he
  exact he

private lemma twist_loc : IsLocalHomeomorph (A.twist S) := by
  apply loc_of_germs
  intro a
  obtain ⟨n, he⟩ := A.twist_germ S a
  let e := (Homeomorph.addRight (-(n : ℝ))).prodCongr (h ^ n)
  exact ⟨_, (S.loc.comp A.graph.isLocalHomeomorph).comp e.isLocalHomeomorph, he⟩

private lemma preserves (t : ℝ) (x : L) : S.d (A.K t x) = S.d x := by
  have hc : Continuous (fun r => A.K r x) := A.cont.comp (continuous_id.prodMk continuous_const)
  have e := (S.sign.comp_continuous hc).apply_eq_of_preconnectedSpace t 0
  simpa only [Function.comp_apply, A.left 0 (by norm_num)] using e

private lemma old_sign (x : L) : S.d (f x) = S.d x := by
  have he : (fun t : ℝ => t * S.d (f x)) = fun t => t * S.d x := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0
    · simp
    · funext t
      change Circle.exp (t * S.d (f x)) = Circle.exp (t * S.d x)
      apply mul_right_cancel (b := b)
      rw [← S.proj, ← S.shift, S.proj, ((S.period x).exp_iff (t + 1) t).mpr ⟨1, by simp⟩]
  simpa only [one_mul] using congrFun he 1

include A in
private lemma new_sign (n : ℤ) (x : L) : S.d ((h ^ n) x) = S.d x := by
  have hs (y : L) : S.d (h y) = S.d y := by
    rw [← A.right 1 (by norm_num), old_sign, A.preserves]
  apply all_int (P := fun k => S.d ((h ^ k) x) = S.d x) _ _ n
  · simp
  · intro k
    rw [add_comm k, zpow_add, zpow_one, Homeomorph.mul_apply, hs]

private def modify : Suspension p b i h where
  q := A.twist S
  d := S.d
  period := S.period
  sign := S.sign
  proj := by
    intro t x
    simp only [twist, S.proj, A.preserves S, A.new_sign S]
    congr 1
    exact ((S.period x).exp_iff _ _).mpr ⟨-⌊t⌋, by rw [Int.cast_neg, Int.fract, sub_eq_add_neg]⟩
  zero := by
    intro x
    rw [A.twist_base S (by norm_num) (by norm_num), A.left _ (by norm_num), S.zero]
  shift := by
    intro t x
    simpa using A.twist_add S t 1 x
  loc := A.twist_loc S
  onto := by
    intro w
    obtain ⟨⟨t, x⟩, rfl⟩ := S.onto w
    obtain ⟨y, hy⟩ := (A.K (Int.fract t)).surjective ((f ^ ⌊t⌋) x)
    obtain ⟨z, hz⟩ := (h ^ ⌊t⌋).surjective y
    refine ⟨(t, z), ?_⟩
    simp only [twist, hz, hy, ← S.shift_int, Int.fract_add_floor]
  sep := by
    intro s t x y e
    obtain ⟨n, hn⟩ := S.sep e
    change Int.fract s = Int.fract t + n at hn
    exact ⟨n + ⌊s⌋ - ⌊t⌋, by push_cast; unfold Int.fract at hn; linarith⟩
  inj := by
    intro t x y he
    exact (h ^ ⌊t⌋).injective ((A.K (Int.fract t)).injective (S.inj _ he))

private lemma time_twist [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    [IsManifold (𝓡 2) ∞ L] [IsManifold (𝓡 3) ∞ W]
    (hk : TimeC1 (𝓡 2) (fun z : ℝ × L => A.K z.1 z.2))
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ S.q) :
    TimeC1 (𝓡 3) (A.modify S).q := by
  have h' : TimeC1 (𝓡 3) (S.q ∘ A.graph) := hk.graph.post hs
  refine timeC1_local fun a => ?_
  obtain ⟨n, he⟩ := A.twist_germ S a
  exact ⟨_, h'.relabel (-(n : ℝ)) (h ^ n).continuous, he⟩

end Collar

end

section

variable {L : Type*} [TopologicalSpace L]

/-- An ambient topological isotopy from the identity, with continuous inverse. -/
private def FromId (k : L ≃ₜ L) : Prop :=
  ∃ H : (ℝ × L) ≃ₜ (ℝ × L), (∀ a, (H a).1 = a.1) ∧
    (∀ x, H (0, x) = (0, x)) ∧ (∀ x, H (1, x) = (1, k x))

private lemma remove_monodromy (f h : L ≃ₜ L)
    (H : (ℝ × L) ≃ₜ (ℝ × L)) (ht : ∀ a, (H a).1 = a.1)
    (hl : ∀ x, H (0, x) = (0, f x)) (hr : ∀ x, H (1, x) = (1, h x)) :
    FromId (f⁻¹ * h) := by
  refine ⟨H.trans ((Homeomorph.refl ℝ).prodCongr f.symm), ht, ?_, ?_⟩
  · intro x
    change ((H (0, x)).1, f.symm (H (0, x)).2) = _
    simp [hl]
  · intro x
    change ((H (1, x)).1, f.symm (H (1, x)).2) = _
    rw [hr x]
    rfl

private def restore {f h : L ≃ₜ L} (A : Collar 1 (f⁻¹ * h)) : Collar f h where
  K := A.K
  cont := A.cont
  back := A.back
  left := A.left
  right := by
    intro t ht x
    have he : A.K t x = f.symm (h x) := A.right t ht x
    rw [he, f.apply_symm_apply]

private def Regularize [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L] [IsManifold (𝓡 2) ∞ L]
    (k : L ≃ₜ L) : Prop :=
  ∃ A : Collar 1 k, TimeC1 (𝓡 2) (fun z : ℝ × L => A.K z.1 z.2)

universe u

/-- Reducing to a two-dimensional question loses no regularity in the
suspension. We even obtain integral curves without changing their speed. -/
private def SurfaceStep : Prop := ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
      (k : M ≃ₜ M), FromId k → Regularize k

private theorem from_surface (R : SurfaceStep.{u}) :
    ∀ (W : Type*) (L : Type u) [TopologicalSpace W] [TopologicalSpace L]
      [T2Space W] [SecondCountableTopology W] [T2Space L] [SecondCountableTopology L]
      [Nonempty L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
      [IsManifold (𝓡 3) ∞ W] [IsManifold (𝓡 2) ∞ L]
      (p : W → Circle) (b : Circle) (i : L → W) (φ : Flow ℝ W)
      (f : L ≃ₘ⟮𝓡 2, 𝓡 2⟯ L) (h : L ≃ₜ L),
    fibred p b i →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × W => φ a.1 a.2) →
    (∀ w : W, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => p (φ t w)) 0 ≠ 0) →
    hasReturn p b i φ f →
    (∃ H : (ℝ × L) ≃ₜ (ℝ × L), (∀ a, (H a).1 = a.1) ∧
      (∀ x, H (0, x) = (0, f x)) ∧ (∀ x, H (1, x) = (1, h x))) →
    ∃ (ψ : Flow ℝ W) (v : (w : W) → TangentSpace (𝓡 3) w),
      hasReturn p b i ψ h ∧
      Continuous (fun w : W => (⟨w, v w⟩ : TangentBundle (𝓡 3) W)) ∧
      (∀ w, v w ≠ 0) ∧
      ∀ w : W, ∃ r : ℝ ≃ₜ ℝ, StrictMono r ∧ r 0 = 0 ∧
        IsMIntegralCurveAt (I := 𝓡 3) (fun t => ψ (r t) w) v 0 := by
  intro W L _ _ _ _ _ _ _ _ _ _ _ p b i φ f h hb hs hn hr hH
  obtain ⟨H, ht, hl, he⟩ := hH
  obtain ⟨A, ha⟩ := R L _ (remove_monodromy f.toHomeomorph h H ht hl he)
  obtain ⟨C⟩ := newClock hb hs hn
  let S := C.presentation (f := f.toHomeomorph) hb hr
  let T := (restore A).modify S
  have hc : TimeC1 (𝓡 3) T.q :=
    (restore A).time_twist S ha (C.smooth_cover hr hb hs)
  exact ⟨T.flow, T.field, T.returns (smooth_p hb).continuous, T.continuous_field hc,
    T.nonzero hc (smooth_p hb), fun w => ⟨Homeomorph.refl ℝ, strictMono_id, rfl,
      (T.integral hc w).isMIntegralCurveAt 0⟩⟩

end

section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A time-dependent planar map is a homeomorphism over time if all
its slices are bijective and the support stays in one compact set. -/
private lemma compact_inverse {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {F : ℝ × X → X} {K : Set X} (hc : Continuous F)
    (hb : ∀ t, Bijective (fun x => F (t, x))) (hk : IsCompact K)
    (hf : ∀ t x, x ∉ K → F (t, x) = x) :
    ∃ A : ℝ → X ≃ₜ X, (∀ t x, A t x = F (t, x)) ∧
      Continuous (fun z : ℝ × X => (A z.1).symm z.2) := by
  let G : ℝ × X → ℝ × X := fun z => (z.1, F z)
  have cg : Continuous G := continuous_fst.prodMk hc
  have bg : Bijective G := by
    constructor
    · rintro ⟨s, x⟩ ⟨t, y⟩ h
      obtain ⟨rfl, e⟩ := Prod.mk.inj h
      exact Prod.ext rfl ((hb s).1 e)
    · rintro ⟨s, x⟩
      obtain ⟨y, hy⟩ := (hb s).2 x
      exact ⟨(s, y), Prod.ext rfl hy⟩
  have pg : IsProperMap G := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨cg, fun U hu => ?_⟩
    apply (hu.union ((hu.image continuous_fst).prod hk)).of_isClosed_subset
      (hu.isClosed.preimage cg)
    rintro ⟨t, x⟩ hx
    by_cases h : x ∈ K
    · exact .inr ⟨⟨G (t, x), hx, rfl⟩, h⟩
    · exact .inl (by simpa only [mem_preimage, G, hf t x h] using hx)
  let e := (Equiv.ofBijective G bg).toHomeomorphOfContinuousClosed cg pg.isClosedMap
  have h (t : ℝ) (x : X) : (e.symm (t, F (t, x))).2 = x :=
    congrArg Prod.snd (e.symm_apply_apply (t, x))
  let A : ℝ → X ≃ₜ X := fun t => {
    toFun := fun x => F (t, x)
    invFun := fun x => (e.symm (t, x)).2
    left_inv := h t
    right_inv := fun y => by
      obtain ⟨x, rfl⟩ := (hb t).2 y
      exact congrArg (fun z => F (t, z)) (h t x)
    continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := (e.symm.continuous.comp (continuous_const.prodMk continuous_id)).snd
  }
  exact ⟨A, fun _ _ => rfl, e.symm.continuous.snd⟩

/-- A planar motion with a quantitative uniform velocity bound. -/
private structure Segment (U : Set Plane) (g h : Plane → Plane) (B : ℝ) where
  F : ℝ × Plane → Plane
  V : ℝ × Plane → Plane
  cont : Continuous F
  cv : Continuous V
  diff : ∀ t x, HasDerivAt (fun s => F (s, x)) (V (t, x)) t
  bound : ∀ z, ‖V z‖ ≤ B
  bij : ∀ t, Bijective (fun x => F (t, x))
  outside : ∀ t x, x ∉ U → F (t, x) = x
  start : ∀ t, t ≤ 1 / 4 → ∀ x, F (t, x) = g x
  finish : ∀ t, 3 / 4 ≤ t → ∀ x, F (t, x) = h x

namespace Segment
variable {U : Set Plane} {g h k : Plane → Plane} {B D : ℝ}

private def stationary (U : Set Plane) : Segment U id id 0 where
  F := Prod.snd
  V := fun _ => 0
  cont := continuous_snd
  cv := continuous_const
  diff := fun t x => hasDerivAt_const t x
  bound := fun _ => (norm_zero).le
  bij := fun _ => bijective_id
  outside := fun _ _ _ => rfl
  start := fun _ _ _ => rfl
  finish := fun _ _ _ => rfl

end Segment

namespace Segment

private lemma affine (a b t : ℝ) : HasDerivAt (fun s => a * s - b) a t := by
  simpa using (((hasDerivAt_id t).const_mul a).sub_const b)

end Segment

/-- A cutoff and a single, scale-independent bound for its derivative. -/
private structure Cutoff where
  ρ : ℝ → ℝ
  B : ℝ
  pos : 1 ≤ B
  lo : ∀ t, 0 ≤ ρ t
  hi : ∀ t, ρ t ≤ 1
  left : ∀ t, t ≤ 1/4 → ρ t = 0
  right : ∀ t, 3/4 ≤ t → ρ t = 1
  diff : Differentiable ℝ ρ
  cont : Continuous (deriv ρ)
  bound : ∀ t, |deriv ρ t| ≤ B

private lemma cutoff_exists : Nonempty Cutoff := by
  let ρ := fun t : ℝ => Real.smoothTransition (2 * t - 1/2)
  have hs : ContDiff ℝ 1 ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hl (t : ℝ) (ht : t ≤ 1/4) : ρ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hr (t : ℝ) (ht : 3/4 ≤ t) : ρ t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hd := hs.differentiable one_ne_zero
  have hc := hs.continuous_deriv le_rfl
  obtain ⟨B, hb⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (0 : ℝ) 1) hc.abs.continuousOn
  refine ⟨⟨ρ, max 1 B, le_max_left _ _, fun _ => Real.smoothTransition.nonneg _,
    fun _ => Real.smoothTransition.le_one _, hl, hr, hd, hc, fun t => ?_⟩⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact le_max_of_le_right (hb (mem_image_of_mem _ ht))
  have hz : deriv ρ t = 0 := by
    rcases lt_or_ge t 0 with h|h
    · exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (f₁ := ρ) ((gt_mem_nhds h).mono fun u hu => hl u (by linarith))).deriv
    · have h' : 1 < t := not_le.mp fun he => ht ⟨h, he⟩
      exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (f₁ := ρ) ((lt_mem_nhds h').mono fun u hu => hr u (by linarith))).deriv
  rw [hz, abs_zero]
  exact le_max_of_le_left zero_le_one

/-! Simultaneous radial compression in separated disks. The interpolation
is linear in the parameter on each ray, including the annulus. -/
open Metric

private def taper (r u : ℝ) : ℝ := max 0 (min 1 (2 - u / r))

private lemma taper_lo (r u : ℝ) : 0 ≤ taper r u := le_max_left _ _
private lemma taper_hi (r u : ℝ) : taper r u ≤ 1 := max_le zero_le_one (min_le_left _ _)
private lemma taper_down {r : ℝ} (hr : 0 < r) : Antitone (taper r) := by
  intro u v h
  exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left (div_le_div_of_nonneg_right h hr.le) _))

private lemma taper_one {r u : ℝ} (hr : 0 < r) (h : u ≤ r) : taper r u = 1 := by
  have := (div_le_iff₀ hr).mpr (show u ≤ 1 * r by simpa)
  unfold taper
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma taper_zero {r u : ℝ} (hr : 0 < r) (h : 2 * r ≤ u) : taper r u = 0 := by
  have := (le_div_iff₀ hr).mpr h
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private def push (r : ℝ) (c x : Plane) : Plane := taper r (dist x c) • (c - x)

private lemma push_eq {r : ℝ} (a : ℝ) (c x : Plane) :
    x + a • push r c x = c + (1 - a * taper r (dist x c)) • (x - c) := by
  unfold push
  module

private lemma push_injective {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (ha' : a < 1) (c : Plane) :
    Injective (fun x => x + a • push r c x) := by
  let m := fun u => 1 - a * taper r u
  have mp (u : ℝ) : 0 < m u :=
    sub_pos.mpr ((mul_le_of_le_one_right ha (taper_hi r u)).trans_lt ha')
  have mm : Monotone m := fun _ _ h =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left (taper_down hr h) ha) _
  have hi : StrictMonoOn (fun u => m u * u) (Ici 0) := by
    intro u hu v _ huv
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (mm huv.le) huv hu (mp _)
  intro x y he
  dsimp only at he
  rw [push_eq, push_eq, add_right_inj] at he
  have hn := congrArg norm he
  change ‖m (dist x c) • (x - c)‖ = ‖m (dist y c) • (y - c)‖ at hn
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (mp _).le, Real.norm_of_nonneg (mp _).le,
    ← dist_eq_norm, ← dist_eq_norm] at hn
  have hd := hi.injOn (show dist x c ∈ Ici 0 from dist_nonneg) (show dist y c ∈ Ici 0 from
    dist_nonneg) hn
  rw [hd] at he
  exact sub_left_inj.mp (smul_right_injective Plane (mp (dist y c)).ne' he)

private lemma push_surjective {r a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (c : Plane) :
    Surjective (fun x => x + a • push r c x) := by
  intro y
  let x := fun t : ℝ => c + t • (y - c)
  let b := (1 - a)⁻¹
  let m := fun t => (1 - a * taper r (dist (x t) c)) * t
  have hm : Continuous m := by unfold m x taper; fun_prop
  have hle : 1 ≤ m b := by
    have hp : 0 < 1 - a := sub_pos.mpr ha'
    have hb : 0 < b := inv_pos.mpr hp
    calc
      1 = (1 - a) * b := (mul_inv_cancel₀ hp.ne').symm
      _ ≤ m b := mul_le_mul_of_nonneg_right
        (sub_le_sub_left (mul_le_of_le_one_right ha (taper_hi _ _)) _) hb.le
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 b hm (show 1 ∈ Icc (m 0) (m b) from
    ⟨by simp [m], hle⟩)
  refine ⟨x t, ?_⟩
  change x t + a • push r c (x t) = y
  rw [push_eq, show x t - c = t • (y - c) from add_sub_cancel_left _ _, smul_smul]
  change c + m t • (y - c) = y
  rw [ht, one_smul, add_sub_cancel]

/-- The doubled disks in a layer are disjoint. -/
private structure ArrayOfDisks (U : Set Plane) (r : ℝ) where
  centers : Finset Plane
  pos : 0 < r
  sep : ∀ c ∈ centers, ∀ d ∈ centers, c ≠ d → 4 * r ≤ dist c d
  room : ∀ c ∈ centers, ball c (2 * r) ⊆ U

namespace ArrayOfDisks
variable {U : Set Plane} {r : ℝ} (A : ArrayOfDisks U r)

private def move (x : Plane) : Plane := ∑ c ∈ A.centers, push r c x

private lemma continuous_move : Continuous A.move := by
  unfold move
  exact continuous_finsetSum _ (fun _ _ => by unfold push taper; fun_prop)

private lemma at_center {c x : Plane} (hc : c ∈ A.centers) (hx : dist x c < 2 * r) :
    A.move x = push r c x := by
  classical
  apply Finset.sum_eq_single_of_mem c hc
  intro d hd hdc
  have hn : 2 * r ≤ dist x d := by
    linarith [A.sep _ hd _ hc hdc, dist_triangle d x c, dist_comm d x]
  rw [push, taper_zero A.pos hn, zero_smul]

private lemma off {x : Plane} (h : ∀ c ∈ A.centers, 2 * r ≤ dist x c) : A.move x = 0 := by
  apply Finset.sum_eq_zero
  intro c hc
  rw [push, taper_zero A.pos (h c hc), zero_smul]

private lemma outside (x : Plane) (hx : x ∉ U) : A.move x = 0 :=
  A.off fun c hc => not_lt.mp fun he => hx (A.room c hc (mem_ball.mpr he))

private lemma size (x : Plane) : ‖A.move x‖ ≤ 2 * r := by
  by_cases h : ∀ c ∈ A.centers, 2 * r ≤ dist x c
  · rw [A.off h, norm_zero]
    exact mul_nonneg (by norm_num) A.pos.le
  push Not at h
  obtain ⟨c, hc, hx⟩ := h
  rw [A.at_center hc hx, push, norm_smul, Real.norm_of_nonneg (taper_lo _ _),
    ← dist_eq_norm, dist_comm c x]
  exact (mul_le_of_le_one_left dist_nonneg (taper_hi _ _)).trans hx.le

private lemma core {c x : Plane} (hc : c ∈ A.centers) (hx : dist x c ≤ r) : x + A.move x = c := by
  rw [A.at_center hc (by linarith [A.pos]), push, taper_one A.pos hx, one_smul, add_sub_cancel]

private lemma stable {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {c x : Plane} (hc : c ∈ A.centers)
    (hx : dist x c < 2 * r) : dist (x + a • A.move x) c < 2 * r := by
  have h0 := mul_nonneg ha (taper_lo r (dist x c))
  have h1 := (mul_le_of_le_one_right ha (taper_hi r (dist x c))).trans_lt ha'
  rw [A.at_center hc hx, push_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr h1.le), ← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg (sub_le_self _ h0)).trans_lt hx

private lemma one_in {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) {c y : Plane}
    (hc : c ∈ A.centers) (hy : dist (y + a • A.move y) c < 2 * r) :
    dist y c < 2 * r := by
  by_cases h : ∀ d ∈ A.centers, 2 * r ≤ dist y d
  · simpa only [A.off h, smul_zero, add_zero] using hy
  push Not at h
  obtain ⟨d, hd, h⟩ := h
  by_cases e : d = c
  · rwa [← e]
  have ht := A.stable ha ha' hd h
  have hh := dist_triangle d (y + a • A.move y) c
  rw [dist_comm d (y + a • A.move y)] at hh
  linarith [A.sep _ hd _ hc e]

private lemma bijective {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    Bijective (fun x => x + a • A.move x) := by
  constructor
  · intro x y e
    change x + a • A.move x = y + a • A.move y at e
    by_cases h : ∀ c ∈ A.centers, 2 * r ≤ dist x c
    · have h' : ∀ c ∈ A.centers, 2 * r ≤ dist y c := by
        intro c hc
        by_contra! he
        exact (h c hc).not_gt (A.one_in ha ha' hc (by rw [e]; exact A.stable ha ha' hc he))
      simpa only [A.off h, A.off h', smul_zero, add_zero] using e
    push Not at h
    obtain ⟨c, hc, he⟩ := h
    have hy := A.one_in ha ha' (y := y) hc (by rw [← e]; exact A.stable ha ha' hc he)
    rw [A.at_center hc he, A.at_center hc hy] at e
    exact push_injective A.pos ha ha' c e
  · intro y
    by_cases h : ∀ c ∈ A.centers, 2 * r ≤ dist y c
    · exact ⟨y, by simp only [A.off h, smul_zero, add_zero]⟩
    push Not at h
    obtain ⟨c, hc, hy⟩ := h
    obtain ⟨x, hx⟩ := push_surjective (r := r) ha ha' c y
    change x + a • push r c x = y at hx
    have he : dist x c < 2 * r := by
      by_contra! h
      rw [push, taper_zero A.pos h, zero_smul, smul_zero, add_zero] at hx
      exact h.not_gt (hx.symm ▸ hy)
    exact ⟨x, by dsimp only; rw [A.at_center hc he, hx]⟩

end ArrayOfDisks

namespace Segment

variable {U : Set Plane} {g h : Plane → Plane} {B : ℝ}

private def reverse (P : Segment U g h B) : Segment U h g B where
  F := fun z => P.F (1 - z.1, z.2)
  V := fun z => (-1 : ℝ) • P.V (1 - z.1, z.2)
  cont := P.cont.comp (by fun_prop)
  cv := (P.cv.comp (f := fun z : ℝ × Plane => (1 - z.1, z.2)) (by fun_prop)).const_smul (-1 : ℝ)
  diff := fun t x => (P.diff (1 - t) x).scomp t (h := fun s : ℝ => 1 - s)
    ((hasDerivAt_id t).const_sub 1)
  bound := fun z => by simpa using P.bound (1 - z.1, z.2)
  bij := fun t => P.bij (1 - t)
  outside := fun _ _ hx => P.outside _ _ hx
  start := fun _ ht x => P.finish _ (by linarith) x
  finish := fun _ ht x => P.start _ (by linarith) x

end Segment

namespace ArrayOfDisks
variable {U : Set Plane} {r B : ℝ} {g : Plane → Plane} (A : ArrayOfDisks U r)

private def shrink (a : ℝ) (x : Plane) := x + a • A.move x

private def ramp (C : Cutoff) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    Segment U id (A.shrink a) (2 * C.B * r) where
  F := fun z => z.2 + (a * C.ρ z.1) • A.move z.2
  V := fun z => (a * deriv C.ρ z.1) • A.move z.2
  cont := continuous_snd.add ((continuous_const.mul
    (C.diff.continuous.comp continuous_fst)).smul (A.continuous_move.comp continuous_snd))
  cv := (continuous_const.mul (C.cont.comp continuous_fst)).smul (A.continuous_move.comp continuous_snd)
  diff := fun t x => (((C.diff t).hasDerivAt.const_mul a).smul_const (A.move x)).const_add x
  bound := by
    intro z
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
    have h : a * |deriv C.ρ z.1| ≤ C.B :=
      (mul_le_of_le_one_left (abs_nonneg _) ha'.le).trans (C.bound _)
    calc
      _ ≤ C.B * (2 * r) := mul_le_mul h (A.size _) (norm_nonneg _) (by linarith [C.pos])
      _ = _ := by ring
  bij := fun t => A.bijective (mul_nonneg ha (C.lo t))
    ((mul_le_of_le_one_right ha (C.hi t)).trans_lt ha')
  outside := fun _ _ hx => by rw [A.outside _ hx, smul_zero, add_zero]
  start := fun _ ht _ => by rw [C.left _ ht, mul_zero, zero_smul, add_zero]; rfl
  finish := fun _ ht _ => by rw [C.right _ ht, mul_one]; rfl

end ArrayOfDisks

/-! A timetable shared by the planar and surface constructions. -/

private def width (n : ℕ) : ℝ := (1 / 4) * (1 / 2) ^ n

private def mark (n : ℕ) : ℝ := 3 / 4 - 2 * width n

private lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

private lemma sum_width : Summable width :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _

private lemma mark_zero : mark 0 = 1/4 := by norm_num [mark, width]

private lemma mark_step (n : ℕ) : mark (n + 1) = mark n + width n := by
  unfold mark width
  rw [pow_succ]
  ring

private lemma mark_mono : StrictMono mark :=
  strictMono_nat_of_lt_succ fun n => by rw [mark_step]; exact lt_add_of_pos_right _ (width_pos n)

private lemma mark_lt (n : ℕ) : mark n < 3/4 := by unfold mark; linarith [width_pos n]

private lemma mark_limit : Tendsto mark atTop (𝓝 (3/4)) := by
  have hh := tendsto_const_nhds (x := (3/4 : ℝ)) |>.sub (sum_width.tendsto_atTop_zero.const_mul 2)
  rw [mul_zero, sub_zero] at hh
  exact hh

private lemma stage_exists (t : ℝ) (h : t < 3/4) :
    ∃ n : ℕ, t < mark (n+1) ∧ (n = 0 ∨ mark n ≤ t) := by
  have ex : ∃ n : ℕ, t < mark (n+1) := by
    obtain ⟨n, hn⟩ := (mark_limit.eventually (lt_mem_nhds h)).exists
    exact ⟨n, hn.trans (mark_mono (Nat.lt_succ_self _))⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  by_cases h0 : Nat.find ex = 0
  · exact Or.inl h0
  have h' := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)] at h'
  exact Or.inr (not_lt.mp h')

private def phase (n : ℕ) (t : ℝ) : ℝ := (t - mark n) / width n

private lemma phase_cont (n : ℕ) : Continuous (phase n) := by unfold phase; fun_prop

private lemma phase_deriv (n : ℕ) (t : ℝ) : HasDerivAt (phase n) (width n)⁻¹ t := by
  have h := ((hasDerivAt_id' t).sub_const (mark n)).div_const (width n)
  rw [one_div] at h
  exact h

private lemma phase_early {t : ℝ} {n : ℕ} (h : t ≤ mark n) : phase n t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (width_pos _).le

private lemma phase_late {t : ℝ} {n : ℕ} (h : mark (n+1) ≤ t) : 1 ≤ phase n t := by
  rw [mark_step] at h
  exact (le_div_iff₀ (width_pos _)).mpr (by linarith)

/-! Compact planar supports and the continuous Alexander path. -/

open Metric

private def FixOff {X : Type*} (U : Set X) (g : X → X) : Prop := ∀ x, x ∉ U → g x = x

private lemma FixOff.comp {X : Type*} {U : Set X} {g h : X → X}
    (hg : FixOff U g) (hh : FixOff U h) : FixOff U (g ∘ h) := by
  intro x hx
  rw [Function.comp_apply, hh x hx, hg x hx]

private lemma FixOff.maps {X : Type*} {U : Set X} {g : X → X}
    (hg : FixOff U g) (hin : Injective g) : MapsTo g U U := by
  intro x hx
  by_contra he
  have h : g x = x := hin (hg (g x) he)
  exact he (h.symm ▸ hx)

private lemma FixOff.symm {X : Type*} [TopologicalSpace X] {U : Set X} {g : X ≃ₜ X}
    (hg : FixOff U g) : FixOff U g.symm := fun x hx =>
  g.injective ((g.apply_symm_apply _).trans (hg x hx).symm)

private lemma FixOff.mono {X : Type*} {U V : Set X} {g : X → X} (hg : FixOff U g) (hu : U ⊆ V) :
    FixOff V g := fun x hx => hg x (mt (@hu x) hx)

private lemma ball_bound {f : Plane → Plane} (hf : Continuous f) {r : ℝ} {c : Plane}
    (ho : ∀ y, r < dist y c → f y = 0) : ∃ B : ℝ, ∀ y, ‖f y‖ ≤ B := by
  obtain ⟨B, hb⟩ := (isCompact_closedBall c r).bddAbove_image hf.norm.continuousOn
  refine ⟨max 0 B, fun y => ?_⟩
  rcases le_or_gt (dist y c) r with h|h
  · exact le_max_of_le_right (hb (mem_image_of_mem _ (mem_closedBall.mpr h)))
  · rw [ho y h, norm_zero]
    exact le_max_left _ _

namespace Alexander

private def arg (C : Cutoff) (c : Plane) (z : ℝ × Plane) : Plane :=
  c + (C.ρ z.1)⁻¹ • (z.2 - c)

private lemma arg_cont (C : Cutoff) (c : Plane) (z : ℝ × Plane) (hz : C.ρ z.1 ≠ 0) :
    ContinuousAt (arg C c) z :=
  continuousAt_const.add (((C.diff.continuous.comp continuous_fst).continuousAt.inv₀ hz).smul
    (continuousAt_snd.sub continuousAt_const))

private lemma weighted (C : Cutoff) (c : Plane) {l : ℝ → ℝ} (hl : Continuous l)
    (hz : ∀ t, C.ρ t = 0 → l t = 0) {b : Plane → Plane} (hb : Continuous b)
    (hm : ∃ M, ∀ y, ‖b y‖ ≤ M) :
    Continuous (fun z : ℝ × Plane => l z.1 • b (arg C c z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases he : C.ρ z.1 = 0
  · have ht := (hl.comp continuous_fst).tendsto z
    simp only [Function.comp_apply, hz _ he] at ht
    obtain ⟨M, hm⟩ := hm
    rw [ContinuousAt, hz _ he, zero_smul]
    exact ht.zero_smul_isBoundedUnder_le (isBoundedUnder_of ⟨M, fun _ => hm _⟩)
  · exact (hl.comp continuous_fst).continuousAt.smul (hb.continuousAt.comp (arg_cont C c z he))

private lemma slices (C : Cutoff) (t : ℝ) (c : Plane) (g : Plane ≃ₜ Plane) :
    Bijective (fun x => x + C.ρ t • (g (arg C c (t, x)) - arg C c (t, x))) := by
  by_cases h : C.ρ t = 0
  · simp only [h, zero_smul, add_zero]
    exact bijective_id
  let D : Plane ≃ Plane := {
    toFun := fun x => c + C.ρ t • (x-c)
    invFun := fun y => arg C c (t, y)
    left_inv := fun x => by dsimp [arg]; rw [add_sub_cancel_left, inv_smul_smul₀ h, add_sub_cancel]
    right_inv := fun y => by dsimp [arg]; rw [add_sub_cancel_left, smul_inv_smul₀ h, add_sub_cancel]
  }
  have he : (fun x => x + C.ρ t • (g (arg C c (t, x)) - arg C c (t, x))) =
      D ∘ g ∘ D.symm := by
    funext x
    change x + C.ρ t • (g (arg C c (t, x)) - arg C c (t, x)) = c + C.ρ t • (g (arg C c (t, x)) - c)
    rw [smul_sub, smul_sub, show C.ρ t • arg C c (t, x) = C.ρ t • c + (x - c) by
      unfold arg; dsimp; rw [smul_add, smul_inv_smul₀ h]]
    abel
  rw [he]
  exact D.bijective.comp (g.bijective.comp D.symm.bijective)

private lemma support (C : Cutoff) (c x : Plane) (t r : ℝ) {g : Plane ≃ₜ Plane}
    (hg : FixOff (ball c r) g) (hx : x ∉ ball c r) :
    x + C.ρ t • (g (arg C c (t, x)) - arg C c (t, x)) = x := by
  by_cases h : C.ρ t = 0
  · simp [h]
  have hn : arg C c (t, x) ∉ ball c r := by
    intro he
    have hl : dist x c ≤ dist (arg C c (t, x)) c := by
      rw [dist_eq_norm, dist_eq_norm, arg]
      dsimp only
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (C.lo _))]
      exact le_mul_of_one_le_left (norm_nonneg _)
        ((one_le_inv₀ (lt_of_le_of_ne (C.lo t) (Ne.symm h))).mpr (C.hi _))
    exact hx (mem_ball.mpr (hl.trans_lt (mem_ball.mp he)))
  rw [hg _ hn, sub_self, smul_zero, add_zero]

end Alexander

end

section

/-! A provisional time differentiable map and an independently
interpolated inverse. They will become inverse to one another in the
limit. No spatial derivative will be taken anywhere in the refinement. -/

open Metric

private structure Sketch (g h : Plane ≃ₜ Plane) where
  F : ℝ × Plane → Plane
  V : ℝ × Plane → Plane
  G : ℝ × Plane → Plane
  cont : Continuous F
  cv : Continuous V
  back : Continuous G
  diff : ∀ t x, HasDerivAt (fun s => F (s, x)) (V (t,x)) t
  start : ∀ t, t ≤ 1/4 → ∀ x, F (t,x) = g x
  finish : ∀ t, 3/4 ≤ t → ∀ x, F (t,x) = h x
  g_start : ∀ t, t ≤ 1/4 → ∀ x, G (t,x) = g.symm x
  g_finish : ∀ t, 3/4 ≤ t → ∀ x, G (t,x) = h.symm x

namespace Sketch

variable {g h k : Plane ≃ₜ Plane} {U W : Set Plane} {a b d : ℝ}

private lemma v_start (P : Sketch g h) {t : ℝ} (ht : t < 1/4) (x : Plane) : P.V (t, x) = 0 :=
  (P.diff t x).unique ((hasDerivAt_const t (g x)).congr_of_eventuallyEq <|
    (gt_mem_nhds ht).mono fun s hs => P.start s hs.le x)

private lemma v_finish (P : Sketch g h) {t : ℝ} (ht : 3/4 < t) (x : Plane) : P.V (t, x) = 0 :=
  (P.diff t x).unique ((hasDerivAt_const t (h x)).congr_of_eventuallyEq <|
    (lt_mem_nhds ht).mono fun s hs => P.finish s hs.le x)

private def join (P : Sketch g h) (Q : Sketch h k) : Sketch g k where
  F := fun z => if z.1 ≤ 1/2 then P.F (4 * z.1 - 1, z.2) else Q.F (4 * z.1 - 2, z.2)
  V := fun z => if z.1 ≤ 1/2 then (4 : ℝ) • P.V (4 * z.1 - 1, z.2)
    else (4 : ℝ) • Q.V (4 * z.1 - 2, z.2)
  G := fun z => if z.1 ≤ 1/2 then P.G (4 * z.1 - 1, z.2) else Q.G (4 * z.1 - 2, z.2)
  back := by
    refine Continuous.if_le (P.back.comp (by fun_prop)) (Q.back.comp (by fun_prop))
      continuous_fst continuous_const ?_
    intro z he
    rw [P.g_finish _ (by linarith), Q.g_start _ (by linarith)]
  cont := by
    refine Continuous.if_le (P.cont.comp (by fun_prop)) (Q.cont.comp (by fun_prop))
      continuous_fst continuous_const ?_
    intro z he
    rw [P.finish _ (by linarith), Q.start _ (by linarith)]
  cv := by
    refine Continuous.if_le ((continuous_const (y := (4 : ℝ))).smul (P.cv.comp (f := fun z : ℝ × Plane => (4 * z.1 - 1, z.2)) (by fun_prop)))
      ((continuous_const (y := (4 : ℝ))).smul (Q.cv.comp (f := fun z : ℝ × Plane => (4 * z.1 - 2, z.2)) (by fun_prop))) continuous_fst continuous_const ?_
    intro z he
    rw [P.v_finish (by linarith), Q.v_start (by linarith)]
  diff := by
    intro t x
    dsimp
    split_ifs with ht
    · apply ((P.diff (4 * t - 1) x).scomp t (Segment.affine 4 1 t)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (show t < 9/16 by linarith)] with s hs
      simp only [Function.comp_apply]
      split_ifs with he
      · rfl
      · rw [Q.start _ (by linarith), P.finish _ (by linarith)]
    · apply ((Q.diff (4 * t - 2) x).scomp t (Segment.affine 4 2 t)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds (lt_of_not_ge ht)] with s hs
      simp only [if_neg hs.not_ge, Function.comp_apply]
  start := by
    intro t ht x
    dsimp
    rw [if_pos (by linarith), P.start _ (by linarith)]
  finish := by
    intro t ht x
    dsimp
    rw [if_neg (by linarith), Q.finish _ (by linarith)]

  g_start := by
    intro t ht x
    dsimp
    rw [if_pos (by linarith), P.g_start _ (by linarith)]
  g_finish := by
    intro t ht x
    dsimp
    rw [if_neg (by linarith), Q.g_finish _ (by linarith)]

private def Local (U : Set Plane) (f : Plane → Plane) := FixOff U f ∧ MapsTo f U U

private lemma local_homeo {f : Plane ≃ₜ Plane} (h : FixOff U f) : Local U f := ⟨h, h.maps f.injective⟩

private lemma Local.mono {f : Plane → Plane} (hf : Local U f) (hs : U ⊆ W) : Local W f := by
  refine ⟨hf.1.mono hs, fun x hx => ?_⟩
  by_cases h : x ∈ U
  · exact hs (hf.2 h)
  · rwa [hf.1 x h]

private lemma Local.comp {f g : Plane → Plane} (hf : Local U f) (hg : Local U g) : Local U (f ∘ g) :=
  ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩

private def Stays (P : Sketch g h) (U : Set Plane) : Prop :=
  ∀ t, Local U (fun y => P.F (t, g.symm y)) ∧ Local U (fun y => g (P.G (t,y)))

private lemma Stays.mono {P : Sketch g h} (hp : P.Stays U) (hs : U ⊆ W) : P.Stays W :=
  fun t => ⟨(hp t).1.mono hs, (hp t).2.mono hs⟩

private lemma Stays.join {P : Sketch g h} {Q : Sketch h k} (hp : P.Stays U) (hq : Q.Stays U) :
    (P.join Q).Stays U := by
  intro t
  by_cases ht : t ≤ 1/2
  · simpa only [Sketch.join, if_pos ht] using hp (4*t-1)
  · have hl := ((hq (4*t-2)).1.comp (hp 1).1)
    have hr := ((hp 1).2.comp (hq (4*t-2)).2)
    simpa only [Sketch.join, if_neg ht, Function.comp_def, P.finish 1 (by norm_num),
      P.g_finish 1 (by norm_num), Homeomorph.symm_apply_apply] using And.intro hl hr

private def Error (P : Sketch g h) (a b : ℝ) : Prop :=
  ∀ t x, dist (P.F (t,P.G (t,x))) x ≤ a ∧ dist (P.G (t,P.F (t,x))) x ≤ b

private def Close (P Q : Sketch g h) (a b : ℝ) : Prop :=
  ∀ z, dist (P.F z) (Q.F z) ≤ a ∧ dist (P.V z) (Q.V z) ≤ a ∧ dist (P.G z) (Q.G z) ≤ b

private def Bounded (P : Sketch g h) (d : ℝ) : Prop := ∀ z, ‖P.V z‖ ≤ d

private lemma Error.mono {P : Sketch g h} {a' b' : ℝ} (e : P.Error a b) (ha : a ≤ a') (hb : b ≤ b') :
    P.Error a' b' := fun t x => ⟨(e t x).1.trans ha, (e t x).2.trans hb⟩

private lemma Close.mono {P Q : Sketch g h} {a' b' : ℝ} (e : P.Close Q a b)
    (ha : a ≤ a') (hb : b ≤ b') : P.Close Q a' b' :=
  fun z => ⟨(e z).1.trans ha, (e z).2.1.trans ha, (e z).2.2.trans hb⟩

private lemma Error.join {P : Sketch g h} {Q : Sketch h k} (e : P.Error a b) (f : Q.Error a b) :
    (P.join Q).Error (4*a) b := by
  have h0 := dist_nonneg.trans (e 0 0).1
  intro t x
  by_cases ht : t ≤ 1/2
  · simpa only [Sketch.join, if_pos ht] using e.mono (show a ≤ 4*a by linarith) le_rfl (4*t-1) x
  · simpa only [Sketch.join, if_neg ht] using f.mono (show a ≤ 4*a by linarith) le_rfl (4*t-2) x

private lemma Close.join {P P' : Sketch g h} {Q Q' : Sketch h k}
    (e : P.Close P' a b) (f : Q.Close Q' a b) : (P.join Q).Close (P'.join Q') (4*a) b := by
  have aux {u v : Plane ≃ₜ Plane} {S S' : Sketch u v} (h : S.Close S' a b) (z) :
      dist (S.F z) (S'.F z) ≤ 4*a ∧ dist ((4:ℝ) • S.V z) ((4:ℝ) • S'.V z) ≤ 4*a ∧
        dist (S.G z) (S'.G z) ≤ b := by
    rw [dist_smul₀, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact ⟨by linarith [(h z).1, dist_nonneg.trans (h z).1],
      mul_le_mul_of_nonneg_left (h z).2.1 (by norm_num), (h z).2.2⟩
  intro z
  by_cases ht : z.1 ≤ 1/2
  · simpa only [Sketch.join, if_pos ht] using aux e (4*z.1-1,z.2)
  · simpa only [Sketch.join, if_neg ht] using aux f (4*z.1-2,z.2)

private lemma Bounded.join {P : Sketch g h} {Q : Sketch h k} (hp : P.Bounded d) (hq : Q.Bounded d) :
    (P.join Q).Bounded (4*d) := by
  intro z
  change ‖if z.1 ≤ 1/2 then (4:ℝ) • _ else (4:ℝ) • _‖ ≤ _
  split
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left (hp _) (by norm_num)
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact mul_le_mul_of_nonneg_left (hq _) (by norm_num)

end Sketch

open Metric
namespace Sketch

variable {g h k : Plane ≃ₜ Plane} {c : Plane} {r a b : ℝ} {U : Set Plane}

/-- Uniform control of an enlarged disk in the original labels. -/
private def Narrow (g : Plane ≃ₜ Plane) (U : Set Plane) (b : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, dist (g.symm x) (g.symm y) ≤ b

private lemma ball_dist {x y : Plane} (hx : x ∈ ball c r) (hy : y ∈ ball c r) : dist x y ≤ 2*r := by
  linarith [mem_ball.mp hx, mem_ball.mp hy, dist_triangle_right x y c]

private lemma Stays.error {P : Sketch g h} (hp : P.Stays (ball c r)) (hr : 0 < r)
    (hn : Narrow g (ball c r) b) : P.Error (2*r) b := by
  have hb := dist_nonneg.trans (hn c (mem_ball_self hr) c (mem_ball_self hr))
  intro t x
  constructor
  · have h := (hp t).1.comp (hp t).2
    have h' : Local (ball c r) (fun x => P.F (t,P.G (t,x))) := by
      simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using h
    by_cases hx : x ∈ ball c r
    · exact ball_dist (h'.2 hx) hx
    · rw [show P.F (t,P.G (t,x)) = x from h'.1 _ hx, dist_self]; positivity
  · have h := (hp t).2.comp (hp t).1
    have he : ((fun y => g (P.G (t,y))) ∘ fun y => P.F (t,g.symm y)) (g x) =
        g (P.G (t,P.F (t,x))) := by simp
    by_cases hx : g x ∈ ball c r
    · have h' := hn _ (h.2 hx) _ hx
      rwa [he, g.symm_apply_apply, g.symm_apply_apply] at h'
    · have h' := h.1 _ hx
      rw [he] at h'
      rwa [g.injective h', dist_self]

private lemma Stays.close {P Q : Sketch g h} (hp : P.Stays (ball c r)) (hq : Q.Stays (ball c r))
    (hr : 0 < r) (hn : Narrow g (ball c r) b)
    (hb : P.Bounded a) (hc : Q.Bounded a) (hle : r ≤ a) :
    P.Close Q (2*a) b := by
  have hz := dist_nonneg.trans (hn c (mem_ball_self hr) c (mem_ball_self hr))
  rintro ⟨t,x⟩
  refine ⟨?_, ?_, ?_⟩
  · have e := (hp t).1
    have f := (hq t).1
    obtain ⟨y, rfl⟩ := g.symm.surjective x
    by_cases hy : y ∈ ball c r
    · exact (ball_dist (e.2 hy) (f.2 hy)).trans (by linarith)
    · rw [show P.F (t,g.symm y) = y from e.1 _ hy,
        show Q.F (t,g.symm y) = y from f.1 _ hy, dist_self]
      linarith
  · rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb (t,x), hc (t,x)])
  · by_cases hx : x ∈ ball c r
    · have he := hn _ ((hp t).2.2 hx) _ ((hq t).2.2 hx)
      simpa only [Homeomorph.symm_apply_apply] using he
    · have he : g (P.G (t,x)) = g (Q.G (t,x)) :=
        ((hp t).2.1 _ hx).trans ((hq t).2.1 _ hx).symm
      rwa [g.injective he, dist_self]

private def blend (C : Cutoff) (g h : Plane ≃ₜ Plane) : Sketch g h where
  F := fun z => g z.2 + C.ρ z.1 • (h z.2 - g z.2)
  V := fun z => deriv C.ρ z.1 • (h z.2 - g z.2)
  G := fun z => g.symm (z.2 + C.ρ z.1 • (g (h.symm z.2) - z.2))
  cont := by have := C.diff.continuous; fun_prop
  cv := by have := C.cont; fun_prop
  back := by have := C.diff.continuous; fun_prop
  diff := fun t x => (((C.diff t).hasDerivAt.smul_const (h x - g x)).const_add (g x))
  start := fun t ht x => by simp [C.left t ht]
  finish := fun t ht x => by simp [C.right t ht]
  g_start := fun t ht x => by simp [C.left t ht]
  g_finish := fun t ht x => by simp [C.right t ht]

private lemma blended (C : Cutoff) (t) (u : Plane ≃ₜ Plane) (hu : FixOff (ball c r) u) :
    Local (ball c r) (fun x => x + C.ρ t • (u x - x)) := by
  constructor
  · intro x hx
    simp [hu x hx]
  · intro x hx
    exact (convex_ball c r).add_smul_sub_mem hx (hu.maps u.injective hx) ⟨C.lo t, C.hi t⟩

private lemma blend_stays (C : Cutoff) (hfix : FixOff (ball c r) (h * g⁻¹ : Plane ≃ₜ Plane)) :
    (blend C g h).Stays (ball c r) := by
  intro t
  constructor
  · simp only [blend, Homeomorph.apply_symm_apply]
    have hm := blended C t (h * g⁻¹) hfix
    exact hm
  · simp only [blend, Homeomorph.apply_symm_apply]
    have hm := blended C t (h * g⁻¹).symm hfix.symm
    exact hm

private lemma blend_bound (C : Cutoff) (hr : 0 < r) (hf : FixOff (ball c r) (h * g⁻¹ : Plane ≃ₜ Plane)) :
    (blend C g h).Bounded (C.B * (2*r)) := by
  intro z
  have hd : dist (h z.2) (g z.2) ≤ 2*r := by
    have he : (h * g⁻¹ : Plane ≃ₜ Plane) (g z.2) = h z.2 := by
      change h (g.symm (g z.2)) = _
      rw [g.symm_apply_apply]
    rw [← he]
    by_cases hx : g z.2 ∈ ball c r
    · exact ball_dist (hf.maps (Homeomorph.injective _) hx) hx
    rw [hf _ hx, dist_self]
    positivity
  change ‖deriv C.ρ z.1 • (h z.2 - g z.2)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  exact mul_le_mul (C.bound _) hd dist_nonneg (by linarith [C.pos])

end Sketch

open Metric
namespace Sketch

variable {g h k : Plane ≃ₜ Plane} {U W : Set Plane} {a b d : ℝ} {C : Cutoff}

private def budget (C : Cutoff) (r : ℝ) := 64*C.B*r

private lemma budget_ge {r : ℝ} (C : Cutoff) (hr : 0 < r) : 4*r ≤ budget C r := by
  unfold budget
  nlinarith [C.pos]

/-- The three numerical indices are the uniform velocity bound, the
tolerance for the map and its velocity, and the inverse tolerance.
The last tolerance is unaffected by speeding up a time interval. -/
private inductive Built (C : Cutoff) :
    {g h : Plane ≃ₜ Plane} → Set Plane → ℝ → ℝ → ℝ → Sketch g h → Prop where
  | exactPath {g h : Plane ≃ₜ Plane} {U : Set Plane} {d : ℝ} {P : Sketch g h} (stay : P.Stays U) (bound : P.Bounded d)
      (perfect : P.Error 0 0) : Built C U d 0 0 P
  | hole {g h : Plane ≃ₜ Plane} {c : Plane} {r b : ℝ} (pos : 0 < r)
      (supp : FixOff (ball c r) (h * g⁻¹ : Plane ≃ₜ Plane))
      (small : Narrow g (ball c (4*r)) b) :
      Built C (ball c (4*r)) (budget C r) (2 * budget C r) b (blend C g h)
  | join {g h k : Plane ≃ₜ Plane} {U : Set Plane} {d a b : ℝ} {P : Sketch g h} {Q : Sketch h k}
      (left : Built C U d a b P) (right : Built C U d a b Q) :
      Built C U (4*d) (4*a) b (P.join Q)
  | weaken {g h : Plane ≃ₜ Plane} {U W : Set Plane} {d a b d' a' b' : ℝ} {P : Sketch g h} (prev : Built C U d a b P)
      (sub : U ⊆ W) (hd : d ≤ d') (ha : a ≤ a') (hb : b ≤ b') :
      Built C W d' a' b' P

private lemma Built.data {P : Sketch g h} (hp : Built C U d a b P) :
    P.Stays U ∧ P.Bounded d ∧ P.Error a b := by
  induction hp with
  | exactPath s h e => exact ⟨s,h,e⟩
  | @hole g h c r b hr hf hn =>
    have hs := (blend_stays C hf).mono (ball_subset_ball (by linarith : r ≤ 4*r))
    refine ⟨hs, fun z => (blend_bound C hr hf z).trans ?_,
      (hs.error (by positivity) hn).mono (by linarith [budget_ge C hr]) le_rfl⟩
    unfold budget
    nlinarith [C.pos]
  | join _ _ ih iq => exact ⟨ih.1.join iq.1, ih.2.1.join iq.2.1, ih.2.2.join iq.2.2⟩
  | weaken _ hs hd ha hb ih =>
    exact ⟨ih.1.mono hs, fun z => (ih.2.1 z).trans hd, ih.2.2.mono ha hb⟩

private def Make (C : Cutoff) (U : Set Plane) (d a b : ℝ) (g h : Plane ≃ₜ Plane) :=
  ∃ P : Sketch g h, Built C U d a b P

private lemma Make.weaken {a' b' d' : ℝ} (p : Make C U d a b g h)
    (hs : U ⊆ W) (hd : d ≤ d') (ha : a ≤ a') (hb : b ≤ b') :
    Make C W d' a' b' g h := by
  obtain ⟨P,hp⟩ := p
  exact ⟨P,hp.weaken hs hd ha hb⟩

private lemma Make.join (p : Make C U d a b g h) (q : Make C U d a b h k) :
    Make C U (4*d) (4*a) b g k := by
  obtain ⟨P,hp⟩ := p
  obtain ⟨Q,hq⟩ := q
  exact ⟨P.join Q,.join hp hq⟩

private lemma of_segment (C : Cutoff) {u v : Plane ≃ₜ Plane} (P : Segment U u v d)
    (g : Plane ≃ₜ Plane) (hu : FixOff U u) {K : Set Plane} (hk : IsCompact K) (hs : U ⊆ K) :
    Make C U d 0 0 (u*g) (v*g) := by
  obtain ⟨A, he, ha⟩ := compact_inverse P.cont P.bij hk
    (fun t => FixOff.mono (g := fun x => P.F (t,x)) (P.outside t) hs)
  have h0 (t) (ht : t ≤ 1/4) : A t = u :=
    Homeomorph.ext fun x => (he _ _).trans (P.start _ ht _)
  have h1 (t) (ht : 3/4 ≤ t) : A t = v :=
    Homeomorph.ext fun x => (he _ _).trans (P.finish _ ht _)
  let Q : Sketch (u*g) (v*g) := {
    F := fun z => P.F (z.1,g z.2)
    V := fun z => P.V (z.1,g z.2)
    G := fun z => g.symm ((A z.1).symm z.2)
    cont := P.cont.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
    cv := P.cv.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
    back := g.symm.continuous.comp ha
    diff := fun t x => P.diff t (g x)
    start := fun t ht x => P.start _ ht _
    finish := fun t ht x => P.finish _ ht _
    g_start := fun t ht x => by rw [h0 t ht]; rfl
    g_finish := fun t ht x => by rw [h1 t ht]; rfl
  }
  refine ⟨Q, .exactPath ?_ (fun z => P.bound (z.1,g z.2)) ?_⟩
  · intro t
    have hf : FixOff U (A t) := fun x hx => (he t x).trans (P.outside t x hx)
    constructor
    · change Local U (fun y => P.F (t, g (g.symm (u.symm y))))
      simp only [Homeomorph.apply_symm_apply, ← he]
      exact (local_homeo hf).comp (local_homeo hu.symm)
    · change Local U (fun y => u (g (g.symm ((A t).symm y))))
      simp only [Homeomorph.apply_symm_apply]
      exact (local_homeo hu).comp (local_homeo hf.symm)
  · intro t x
    simp only [Q, ← he, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply, dist_self,
      le_refl, and_self]

end Sketch

/-! A single radial compression leaves the exterior of the quadruple
disk unchanged. On the double disk it is an exact similarity. -/

open Metric
namespace Sketch

variable {c : Plane} {r ε : ℝ} {S : Plane ≃ₜ Plane}

private def Scales (S : Plane ≃ₜ Plane) (c : Plane) (r ε : ℝ) :=
  ∀ x ∈ ball c (2*r), ∀ y ∈ ball c (2*r), S x - S y = ε • (x-y)

private lemma radial (C : Cutoff) (c : Plane) (hr : 0 < r) (he : 0 < ε) (hle : ε ≤ 1) :
    ∃ S : Plane ≃ₜ Plane, FixOff (ball c (4*r)) S ∧ Scales S c r ε ∧
      Nonempty (Segment (ball c (4*r)) id S (4*C.B*r)) := by
  let A : ArrayOfDisks (ball c (4*r)) (2*r) := {
    centers := {c}
    pos := by positivity
    sep := by simp
    room := by
      intro d hd
      rw [Finset.mem_singleton.mp hd, show 2*(2*r) = 4*r by ring]
  }
  let P := A.ramp C (sub_nonneg.mpr hle) (show 1 - ε < 1 by linarith)
  obtain ⟨H, hH, _⟩ := compact_inverse P.cont P.bij (isCompact_closedBall c (4*r))
    (fun t => FixOff.mono (g := fun x => P.F (t,x)) (P.outside t) ball_subset_closedBall)
  have hS : ⇑(H 1) = A.shrink (1-ε) :=
    funext fun x => (hH _ _).trans (P.finish 1 (by norm_num) x)
  refine ⟨H 1, ?_, ?_, ?_⟩
  · intro x hx
    exact (hH _ _).trans (P.outside _ x hx)
  · intro x hx y hy
    have h0 (z : Plane) (hz : z ∈ ball c (2*r)) : A.move z = c - z :=
      eq_sub_of_add_eq' (A.core (show c ∈ A.centers by simp [A]) (mem_ball.mp hz).le)
    rw [hS]
    unfold ArrayOfDisks.shrink
    rw [h0 x hx, h0 y hy]
    module
  · rw [hS, show 4*C.B*r = 2*C.B*(2*r) by ring]
    exact ⟨P⟩

private lemma Scales.subdisk {y : Plane} {s : ℝ} (hs : Scales S c r ε) (he : 0 < ε)
    (hp : 0 < s) (hy : dist y c + s ≤ 2*r) (x : Plane) :
    x ∈ ball (S y) (ε*s) ↔ S.symm x ∈ ball y s := by
  have hy' : y ∈ ball c (2*r) := mem_ball.mpr (by linarith)
  have hd (z) (hz : z ∈ ball y s) : z ∈ ball c (2*r) :=
    mem_ball.mpr (by linarith [mem_ball.mp hz, dist_triangle z y c])
  constructor
  · intro hx
    let z := y + ε⁻¹ • (x - S y)
    have hz : z ∈ ball y s := by
      rw [mem_ball, dist_eq_norm]
      unfold z
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_pos.mpr he).le,
        ← dist_eq_norm, inv_mul_lt_iff₀ he]
      exact hx
    have h := hs z (hd _ hz) y hy'
    have heq : S z = x := by
      apply sub_left_injective (b := S y)
      change S z - S y = x - S y
      rw [h, show z - y = ε⁻¹ • (x - S y) by unfold z; abel, smul_inv_smul₀ he.ne']
    rwa [← heq, S.symm_apply_apply]
  · intro hx
    have h := hs (S.symm x) (hd _ hx) y hy'
    rw [S.apply_symm_apply] at h
    rw [mem_ball, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg he.le, ← dist_eq_norm]
    exact mul_lt_mul_of_pos_left (mem_ball.mp hx) he

end Sketch

/-! Only topological fragmentation is needed. The size condition is
on the inverse images of enlarged supporting disks under the preceding
partial products. There is no bound on the number of factors. -/

open Metric
namespace Sketch

private def Fine : Prop :=
  ∀ (c : Plane) (r : ℝ), 0 < r → ∀ k : Plane ≃ₜ Plane, FixOff (ball c r) k →
    ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (p : ℕ → Plane ≃ₜ Plane), p 0 = 1 ∧ p n = k ∧
      ∀ i < n, ∃ (y : Plane) (s : ℝ), 0 < s ∧ dist y c + 4*s ≤ 2*r ∧
        FixOff (ball y s) (p (i+1) * (p i)⁻¹ : Plane ≃ₜ Plane) ∧ Narrow (p i) (ball y (4*s)) δ

variable {c y : Plane} {r s ε b : ℝ} {S g h : Plane ≃ₜ Plane}

private lemma change_scale (hs : Scales S c r ε) (he : 0 < ε) (hp : 0 < s)
    (hy : dist y c + 4*s ≤ 2*r)
    (hf : FixOff (ball y s) (h * g⁻¹ : Plane ≃ₜ Plane)) :
    FixOff (ball (S y) (ε*s)) (S * h * (S * g)⁻¹ : Plane ≃ₜ Plane) := by
  intro x hx
  have h₀ := hf (S.symm x) (mt (hs.subdisk he hp (by linarith) x).mpr hx)
  change S (h (g.symm (S.symm x))) = x
  exact (congrArg S h₀).trans (S.apply_symm_apply _)

private lemma change_narrow (hs : Scales S c r ε) (he : 0 < ε) (hp : 0 < s)
    (hy : dist y c + 4*s ≤ 2*r) (hn : Narrow g (ball y (4*s)) b) :
    Narrow (S*g) (ball (S y) (4*(ε*s))) b := by
  rw [show 4*(ε*s) = ε*(4*s) by ring]
  have h := hs.subdisk he (show 0 < 4*s by positivity) hy
  intro x hx z hz
  exact hn _ ((h x).mp hx) _ ((h z).mp hz)

private lemma disk_subset (hy : dist y c + 4*s ≤ 2*r) : ball y (4*s) ⊆ ball c (2*r) :=
  fun x hx => mem_ball.mpr (by linarith [mem_ball.mp hx, dist_triangle x y c])

private lemma scaled_subset (hs : Scales S c r ε) (he : 0 < ε) (hp : 0 < s)
    (hy : dist y c + 4*s ≤ 2*r) (ho : FixOff (ball c (4*r)) S) :
    ball (S y) (4*(ε*s)) ⊆ ball c (4*r) := by
  rw [show 4*(ε*s) = ε*(4*s) by ring]
  intro x hx
  have h1 := disk_subset hy ((hs.subdisk he (by positivity) hy x).mp hx)
  have h2 := ho.maps S.injective (ball_subset_ball (show 2*r ≤ 4*r by
    linarith [dist_nonneg (x := y) (y := c)]) h1)
  rwa [S.apply_symm_apply] at h2

private lemma stationary (C : Cutoff) (U : Set Plane) (g : Plane ≃ₜ Plane) :
    Make C U 0 0 0 g g := by
  let P : Sketch g g := {
    F := fun z => g z.2
    V := fun _ => 0
    G := fun z => g.symm z.2
    cont := g.continuous.comp continuous_snd
    cv := continuous_const
    back := g.symm.continuous.comp continuous_snd
    diff := fun t x => hasDerivAt_const t (g x)
    start := fun _ _ _ => rfl
    finish := fun _ _ _ => rfl
    g_start := fun _ _ _ => rfl
    g_finish := fun _ _ _ => rfl
  }
  refine ⟨P, .exactPath ?_ (fun _ => (norm_zero).le) ?_⟩
  · intro t
    have hid : Local U (fun x => x) := ⟨fun _ _ => rfl, mapsTo_id _⟩
    simpa only [P, Homeomorph.apply_symm_apply] using And.intro hid hid
  · intro t x
    simp [P]

private lemma chain (C : Cutoff) (hs : Scales S c r ε) (he : 0 < ε) (ho : FixOff (ball c (4*r)) S)
    (hb : 0 ≤ b) {n : ℕ} (p : ℕ → Plane ≃ₜ Plane)
    (hf : ∀ i < n, ∃ (y : Plane) (s : ℝ), 0 < s ∧ dist y c + 4*s ≤ 2*r ∧
      FixOff (ball y s) (p (i+1) * (p i)⁻¹ : Plane ≃ₜ Plane) ∧ Narrow (p i) (ball y (4*s)) b)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hsmall : 4^n * (2 * budget C (ε*r)) ≤ min a d) :
    Make C (ball c (4*r)) d a b (S * p 0) (S * p n) := by
  induction n generalizing a d with
  | zero => exact (stationary C _ _).weaken Subset.rfl hd.le ha.le hb
  | succ n ih =>
    obtain ⟨y,s,hp,hy,hfx,hn⟩ := hf n (by omega)
    have hr : 0 < r := by linarith [dist_nonneg (x := y) (y := c)]
    have hle : 2 * budget C (ε*s) ≤ 4^n * (2 * budget C (ε*r)) := by
      have hsr : s ≤ r := by linarith [dist_nonneg (x := y) (y := c)]
      apply le_trans _ (le_mul_of_one_le_left (by
        have := C.pos; unfold budget; have hh : 0 < C.B := by linarith
        positivity) (one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num)))
      unfold budget
      have hh : 0 < C.B := by linarith [C.pos]
      gcongr
    rw [pow_succ] at hsmall
    have hm : 4^n * (2 * budget C (ε*r)) ≤ min (a/4) (d/4) := by
      rw [le_min_iff] at hsmall ⊢
      constructor <;> linarith
    have h1 := ih (fun i hi => hf i (by omega)) (by positivity : 0 < a/4)
      (by positivity : 0 < d/4) hm
    have h2 : Make C (ball c (4*r)) (d/4) (a/4) b (S * p n) (S * p (n+1)) := by
      have hb' := hle.trans hm
      refine ⟨_, (Built.hole (C := C) (mul_pos he hp) (change_scale hs he hp hy hfx)
        (change_narrow hs he hp hy hn)).weaken (scaled_subset hs he hp hy ho) ?_
          (hb'.trans (min_le_left _ _)) le_rfl⟩
      linarith [hb'.trans (min_le_right _ _), budget_ge C (mul_pos he hp)]
    exact (h1.join h2).weaken Subset.rfl (by linarith) (by linarith) le_rfl

end Sketch

open Metric
namespace Sketch

variable {c : Plane} {r a b d : ℝ} {U : Set Plane} {g h : Plane ≃ₜ Plane} {C : Cutoff}

private lemma labelled (fine : Fine) (hr : 0 < r) (hf : FixOff (ball c r) (h*g⁻¹ : Plane ≃ₜ Plane))
    (hb : 0 < b) :
    ∃ (n : ℕ) (p : ℕ → Plane ≃ₜ Plane), p 0 = g ∧ p n = h ∧
      ∀ i < n, ∃ (y : Plane) (s : ℝ), 0 < s ∧ dist y c + 4*s ≤ 2*r ∧
        FixOff (ball y s) (p (i+1) * (p i)⁻¹ : Plane ≃ₜ Plane) ∧ Narrow (p i) (ball y (4*s)) b := by
  have huc := (isCompact_closedBall c (2*r)).uniformContinuousOn_of_continuous
    g.symm.continuous.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp huc b hb
  obtain ⟨n,p,h0,hn,hp⟩ := fine _ _ hr _ hf _ (half_pos hδ)
  have hs (i) (hi : i ≤ n) : FixOff (ball c (2*r)) (p i) := by
    induction i with
    | zero => rw [h0]; exact fun _ _ => rfl
    | succ i ih =>
      obtain ⟨y,s,h,h1,h2,_⟩ := hp i hi
      have h3 := h2.mono ((ball_subset_ball (show s ≤ 4*s by linarith)).trans (disk_subset h1))
      have h4 : FixOff (ball c (2*r)) ((p (i+1) * (p i)⁻¹) * p i : Plane ≃ₜ Plane) :=
        h3.comp (ih (Nat.le_of_succ_le hi))
      rwa [inv_mul_cancel_right] at h4
  refine ⟨n, fun i => p i * g, by dsimp; rw [h0, one_mul], by dsimp; rw [hn, inv_mul_cancel_right], ?_⟩
  intro i hi
  obtain ⟨y,s,h,h1,h2,h3⟩ := hp i hi
  refine ⟨y,s,h,h1,?_,?_⟩
  · rwa [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  · have hm := (hs i hi.le).symm.maps (p i).symm.injective
    have hmem {x} (hx : x ∈ ball y (4*s)) : (p i).symm x ∈ closedBall c (2*r) :=
      ball_subset_closedBall (hm (disk_subset h1 hx))
    intro x hx z hz
    exact (hu _ (hmem hx) _ (hmem hz) ((h3 x hx z hz).trans_lt (half_lt_self hδ))).le

private lemma fill (fine : Fine) (C : Cutoff) (hr : 0 < r)
    (hf : FixOff (ball c r) (h*g⁻¹ : Plane ≃ₜ Plane)) (ha : 0 < a) (hb : 0 < b) :
    Make C (ball c (4*r)) (budget C r) a b g h := by
  obtain ⟨n,p,h0,hn,hp⟩ := labelled fine hr hf hb
  let D := 4*C.B*r
  have hd : 0 < D := by
    unfold D
    have : 0 < C.B := by linarith [C.pos]
    positivity
  have hm : 0 < min (a/16) D := lt_min (by positivity) hd
  obtain ⟨η,hη,hη'⟩ := exists_pos_mul_lt hm ((4:ℝ)^n * (2 * budget C r))
  let ε := min η 1
  have he : 0 < ε := lt_min hη one_pos
  have he' : 4^n * (2 * budget C (ε*r)) ≤ min (a/16) D := by
    apply le_trans _ hη'.le
    rw [show 4^n * (2 * budget C (ε*r)) = (4:ℝ)^n * (2 * budget C r) * ε by
      unfold budget; ring]
    apply mul_le_mul_of_nonneg_left (min_le_left _ _)
    have : 0 < C.B := by linarith [C.pos]
    unfold budget
    positivity
  obtain ⟨S, ho, hs, ⟨P⟩⟩ := radial C c hr he (min_le_right η 1)
  have hh := chain C hs he ho hb.le p hp (by positivity : 0 < a/16) hd he'
  rw [h0, hn] at hh
  have hm1 : Make C (ball c (4*r)) D 0 0 (1*g) (S*g) :=
    of_segment C (u := 1) P g (fun _ _ => rfl) (isCompact_closedBall _ _) ball_subset_closedBall
  have hm2 : Make C (ball c (4*r)) D 0 0 (S*h) (1*h) :=
    of_segment C (v := 1) P.reverse h ho (isCompact_closedBall _ _) ball_subset_closedBall
  rw [one_mul] at hm1 hm2
  have r1 := (hm1.weaken Subset.rfl le_rfl (by positivity : 0 ≤ a/16) hb.le).join hh
  have r2 := r1.join (hm2.weaken Subset.rfl (by linarith) (by positivity) hb.le)
  exact r2.weaken Subset.rfl (by unfold D budget; linarith) (by linarith) le_rfl

private lemma Built.refine_more (fine : Fine) {P : Sketch g h} (hp : Built C U d a b P)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ Q, Built C U d α β Q ∧ P.Close Q a b := by
  induction hp generalizing α β with
  | exactPath hs hd he =>
    exact ⟨_, (Built.exactPath hs hd he).weaken Subset.rfl le_rfl hα.le hβ.le, by
      intro z; simp⟩
  | @hole g h c r b hr hf hn =>
    obtain ⟨Q,hq⟩ := fill fine C hr hf hα hβ
    have h0 := (Built.hole (C := C) hr hf hn).data
    exact ⟨Q,hq,h0.1.close hq.data.1 (by positivity) hn h0.2.1 hq.data.2.1 (budget_ge C hr)⟩
  | join _ _ ih iq =>
    obtain ⟨P',hp',he⟩ := ih (by positivity : 0 < α/4) hβ
    obtain ⟨Q',hq',hf⟩ := iq (by positivity : 0 < α/4) hβ
    exact ⟨_, (hp'.join hq').weaken Subset.rfl le_rfl (by linarith) le_rfl, he.join hf⟩
  | weaken _ hs hd ha hb ih =>
    obtain ⟨Q,hq,he⟩ := ih hα hβ
    exact ⟨Q,hq.weaken hs hd le_rfl le_rfl,he.mono ha hb⟩

end Sketch

/-! Uniform convergence controls the inverse even at times contained
in infinitely many nested intervals. The provisional velocities converge
uniformly too, so the limit has the required derivative. -/

open Metric
namespace Sketch

private lemma uniform_limit {X : Type*} [TopologicalSpace X] (u : ℕ → X → Plane)
    (hc : ∀ n, Continuous (u n)) (hd : ∀ n x, dist (u n x) (u (n+1) x) ≤ width n) :
    ∃ v : X → Plane, Continuous v ∧ TendstoUniformly u v atTop := by
  have h (x : X) := cauchySeq_of_dist_le_of_summable (f := fun n => u n x)
    width (fun n => hd n x) sum_width
  choose v hv using fun x => cauchySeq_tendsto_of_complete (h x)
  have hh : TendstoUniformly u v atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have ht := sum_width.tendsto_atTop_zero.div_const (1 - 1/2)
    rw [zero_div] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro x
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto (1/2) (1/4) (by norm_num)
      (fun i => hd i x) (hv x) n).trans_lt hn
  exact ⟨v, hh.continuous (Eventually.of_forall hc).frequently, hh⟩

variable {g h : Plane ≃ₜ Plane} {C : Cutoff} {U : Set Plane} {d : ℝ}

private lemma stream (fine : Fine) (h0 : ∀ a b : ℝ, 0 < a → 0 < b → Make C U d a b g h) :
    ∃ P : ℕ → Sketch g h, (∀ n, Built C U d (width n) (width n) (P n)) ∧
      ∀ n, (P n).Close (P (n+1)) (width n) (width n) := by
  let X := fun n => {P : Sketch g h // Built C U d (width n) (width n) P}
  have start := h0 _ _ (width_pos 0) (width_pos 0)
  let next (n) (p : X n) := Built.refine_more fine p.property (width_pos (n+1)) (width_pos (n+1))
  let seq := Nat.rec (motive := X) ⟨start.choose,start.choose_spec⟩
    (fun n p => ⟨(next n p).choose,(next n p).choose_spec.1⟩)
  exact ⟨fun n => (seq n).val, fun n => (seq n).property,
    fun n => (next n (seq n)).choose_spec.2⟩

private lemma limit_inverse (F G : ℝ × Plane → Plane) (A B : ℕ → ℝ × Plane → Plane)
    (ha : TendstoUniformly A F atTop) (hb : TendstoUniformly B G atTop)
    (hc : Continuous F) (he : ∀ n t x, dist (A n (t,B n (t,x))) x ≤ width n)
    (t : ℝ) (x : Plane) : F (t,G (t,x)) = x := by
  have ht : Tendsto (fun n => (t,B n (t,x))) atTop (𝓝 (t,G (t,x))) :=
    tendsto_const_nhds.prodMk_nhds (hb.tendsto_at _)
  have hl := ha.tendsto_comp hc.continuousAt ht
  have hx : Tendsto (fun n => A n (t,B n (t,x))) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => he n t x) sum_width.tendsto_atTop_zero)
  exact tendsto_nhds_unique hl hx

private lemma realize (fine : Fine) (h0 : ∀ a b : ℝ, 0 < a → 0 < b → Make C U d a b 1 h) :
    Nonempty (Segment U id h d) := by
  obtain ⟨P,hp,hq⟩ := stream fine h0
  obtain ⟨F,cf,hF⟩ := uniform_limit (fun n => (P n).F) (fun n => (P n).cont)
    (fun n x => (hq n x).1)
  obtain ⟨V,cv,hV⟩ := uniform_limit (fun n => (P n).V) (fun n => (P n).cv)
    (fun n x => (hq n x).2.1)
  obtain ⟨G,cg,hG⟩ := uniform_limit (fun n => (P n).G) (fun n => (P n).back)
    (fun n x => (hq n x).2.2)
  refine ⟨⟨F,V,cf,cv,?_,?_,?_,?_,?_,?_⟩⟩
  · intro t x
    exact hasDerivAt_of_tendstoUniformly (f := fun n s => (P n).F (s,x))
      (g := fun s => F (s,x)) (hV.comp (fun s => (s,x)))
      (Eventually.of_forall (fun n s => (P n).diff s x)) (fun s => hF.tendsto_at (s,x)) t
  · intro z
    exact le_of_tendsto (hV.tendsto_at z).norm
      (Eventually.of_forall fun n => (hp n).data.2.1 z)
  · intro t
    have hf := limit_inverse F G _ _ hF hG cf (fun n s x => ((hp n).data.2.2 s x).1) t
    have hg := limit_inverse G F _ _ hG hF cg (fun n s x => ((hp n).data.2.2 s x).2) t
    exact ⟨LeftInverse.injective (g := fun x => G (t,x)) hg,
      RightInverse.surjective (g := fun x => G (t,x)) hf⟩
  · intro t x hx
    exact tendsto_nhds_unique (hF.tendsto_at (t,x))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (((hp n).data.1 t).1.1 x hx).symm))
  · intro t ht x
    exact tendsto_nhds_unique (hF.tendsto_at (t,x))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((P n).start t ht x).symm))
  · intro t ht x
    exact tendsto_nhds_unique (hF.tendsto_at (t,x))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((P n).finish t ht x).symm))

private theorem disk_motion (fine : Fine) {c : Plane} {r : ℝ} (hr : 0 ≤ r)
    {k : Plane ≃ₜ Plane} (hk : FixOff (ball c r) k) :
    ∃ M, Nonempty (Segment (ball c (4*r)) id k M) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have he : (k : Plane → Plane) = id := funext fun x => hk x (by simp)
    rw [he]
    exact ⟨_, ⟨Segment.stationary _⟩⟩
  obtain ⟨C⟩ := cutoff_exists
  refine ⟨budget C r, realize (C := C) fine (fun a b ha hb => fill fine C h ?_ ha hb)⟩
  rwa [inv_one, mul_one]

end Sketch

end

section

/-! Transport through a chart. The closed, enlarged disk lies in the
target, so its inverse image gives compact control at the chart boundary. -/

open Metric
variable {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X Plane)
    {c : Plane} {r : ℝ}

open scoped Classical in
private def plug (g : Plane → Plane) (x : X) : X :=
  if x ∈ e.source then e.symm (g (e x)) else x

private def region (c : Plane) (r : ℝ) : Set X := e.source ∩ e ⁻¹' ball c r

private lemma plug_in (g : Plane → Plane) {x : X} (hx : x ∈ e.source) :
    plug e g x = e.symm (g (e x)) := by simp [plug, hx]

private lemma plug_out (g : Plane → Plane) {x : X} (hx : x ∉ e.source) :
    plug e g x = x := by simp [plug, hx]

private lemma plug_fixed {g : Plane → Plane} (hg : FixOff (ball c r) g) :
    FixOff (region e c r) (plug e g) := by
  intro x hx
  by_cases he : x ∈ e.source
  · rw [plug_in e g he, hg (e x) (fun h => hx ⟨he, h⟩), e.left_inv he]
  · exact plug_out e g he

private lemma plug_id (x : X) : plug e id x = x := by
  by_cases he : x ∈ e.source
  · rw [plug_in e id he, id_eq, e.left_inv he]
  · exact plug_out e id he

private lemma plug_bij {g : Plane → Plane} (h : Bijective g) (hg : FixOff e.target g) :
    Bijective (plug e g) := by
  have hm := hg.maps h.1
  have hs : MapsTo (plug e g) e.source e.source := by
    intro x hx
    rw [plug_in e g hx]
    exact e.map_target (hm (e.map_source hx))
  constructor
  · intro x y he
    by_cases hx : x ∈ e.source
    · by_cases hy : y ∈ e.source
      · rw [plug_in e g hx, plug_in e g hy] at he
        exact e.injOn hx hy (h.1 (e.symm.injOn (hm (e.map_source hx)) (hm (e.map_source hy)) he))
      · rw [plug_out e g hy] at he
        exact (hy (he ▸ hs hx)).elim
    · rw [plug_out e g hx] at he
      by_cases hy : y ∈ e.source
      · exact (hx (he.symm ▸ hs hy)).elim
      · exact he.trans (plug_out e g hy)
  · intro y
    by_cases hy : y ∈ e.source
    · obtain ⟨x, hx⟩ := h.2 (e y)
      have hxt : x ∈ e.target := by
        by_contra hn
        rw [hg x hn] at hx
        exact hn (hx.symm ▸ e.map_source hy)
      refine ⟨e.symm x, ?_⟩
      rw [plug_in e g (e.map_target hxt), e.right_inv hxt, hx, e.left_inv hy]
    · exact ⟨y, plug_out e g hy⟩

private lemma region_subset (c : Plane) (r : ℝ) :
    region e c r ⊆ e.symm '' closedBall c r := by
  rintro x ⟨hx, hy⟩
  exact ⟨e x, ball_subset_closedBall hy, e.left_inv hx⟩

private lemma region_safe [T2Space X] (hr : closedBall c r ⊆ e.target) (x : X) :
    x ∈ e.source ∨ ∀ᶠ y in 𝓝 x, y ∉ region e c r := by
  by_cases hx : x ∈ e.source
  · exact .inl hx
  right
  have hc := (isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono hr)
  have h : x ∉ e.symm '' closedBall c r := by
    rintro ⟨y, hy, rfl⟩
    exact hx (e.map_target (hr hy))
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h] with y hy
  exact fun z => hy (region_subset e c r z)

private lemma plug_cont [T2Space X] (hr : closedBall c r ⊆ e.target)
    {F : ℝ × Plane → Plane} (hc : Continuous F)
    (hi : ∀ t, Injective (fun x => F (t, x))) (hf : ∀ t, FixOff (ball c r) (fun x => F (t, x))) :
    Continuous (fun z : ℝ × X => plug e (fun x => F (z.1, x)) z.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rcases region_safe e hr z.2 with hx | hx
  · have hm := ((hf z.1).mono (ball_subset_closedBall.trans hr)).maps (hi z.1) (e.map_source hx)
    have hu : ContinuousAt (fun a : ℝ × X => (a.1, e a.2)) z :=
      continuousAt_fst.prodMk ((e.continuousAt hx).comp continuousAt_snd)
    have hF := hc.continuousAt.comp hu
    have hs : ContinuousAt (fun a : ℝ × X => e.symm (F (a.1, e a.2))) z :=
      (e.symm.continuousAt hm).comp (f := fun a : ℝ × X => F (a.1, e a.2)) hF
    apply hs.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx)]
      with a ha
    exact plug_in e _ ha
  · apply continuousAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hx] with a ha
    exact plug_fixed e (hf a.1) _ ha

end

section

open Metric

private lemma Segment.time {U : Set Plane} {g h : Plane → Plane} {B : ℝ}
    (P : Segment U g h B) (n : ℕ) :
    TimeC1 (𝓡 2) (fun z : ℝ × Plane => P.F (phase n z.1, z.2)) := by
  let u : ℝ × Plane → ℝ × Plane := fun z => (phase n z.1, z.2)
  have cu : Continuous u := ((phase_cont n).comp continuous_fst).prodMk continuous_snd
  have hv (a : ℝ × Plane) : HasDerivAt (fun s => P.F (phase n s, a.2))
      ((width n)⁻¹ • P.V (u a)) a.1 :=
    (P.diff (phase n a.1) a.2).scomp a.1 (phase_deriv n a.1)
  constructor
  · exact fun x t => (hv (t,x)).differentiableAt.mdifferentiableAt
  · have hc : Continuous (fun a => (P.F (u a), (width n)⁻¹ • P.V (u a))) :=
      (P.cont.comp cu).prodMk ((P.cv.comp cu).const_smul (width n)⁻¹)
    apply ((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp hc).congr
    intro a
    have he : vel (𝓡 2) (fun s => P.F (phase n s, a.2)) a.1 =
        (width n)⁻¹ • P.V (u a) := by
      unfold vel
      rw [mfderiv_eq_fderiv]
      exact (hv a).deriv
    unfold speed
    rw [he]
    rfl

variable {L : Type*} [TopologicalSpace L] [ChartedSpace Plane L] [IsManifold (𝓡 2) ∞ L]

private lemma time_const (k : L ≃ₜ L) : TimeC1 (𝓡 2) (fun a : ℝ × L => k a.2) := by
  constructor
  · intro x t
    change MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun _ : ℝ => k x) t
    exact mdifferentiableAt_const
  · have h : Continuous (Bundle.zeroSection Plane (TangentSpace (𝓡 2) : L → Type)) :=
      Bundle.Trivialization.continuous_zeroSection ℝ
    apply (h.comp (k.continuous.comp continuous_snd)).congr
    intro a
    have he : vel (𝓡 2) (fun _ : ℝ => k a.2) a.1 = 0 := by
      unfold vel
      rw [mfderiv_const]
      rfl
    change _ = jet (𝓡 2) (k a.2) (vel (𝓡 2) (fun _ : ℝ => k a.2) a.1)
    rw [he]
    rfl

private lemma time_plug [T2Space L] {e : OpenPartialHomeomorph L Plane}
    (hs : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {c : Plane} {r : ℝ} (hr : closedBall c r ⊆ e.target)
    {F : ℝ × Plane → Plane} (hF : TimeC1 (𝓡 2) F)
    (hi : ∀ t, Injective (fun x => F (t, x))) (hf : ∀ t, FixOff (ball c r) (fun x => F (t, x))) :
    TimeC1 (𝓡 2) (fun z : ℝ × L => plug e (fun x => F (z.1, x)) z.2) := by
  let q : ℝ × L → L := fun z => plug e (fun x => F (z.1, x)) z.2
  let u : ℝ × L → ℝ × Plane := fun z => (z.1, e z.2)
  have hm (a : ℝ × L) (hx : a.2 ∈ e.source) : F (u a) ∈ e.target :=
    ((hf a.1).mono (ball_subset_closedBall.trans hr)).maps (hi a.1) (e.map_source hx)
  have hd {y : Plane} (hy : y ∈ e.target) : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm y :=
    (hs.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have eq (a : ℝ × L) (ha : a.2 ∈ e.source) :
      q =ᶠ[𝓝 a] e.symm ∘ F ∘ u := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ha)]
      with z hz
    exact plug_in e _ hz
  constructor
  · intro x t
    by_cases hx : x ∈ e.source
    · apply (along_time (eq (t,x) hx)).mdifferentiableAt_iff.mpr
      exact (hd (hm (t,x) hx)).comp t (hF.diff (e x) t)
    · have he : (fun s => q (s, x)) = fun _ : ℝ => x := funext fun s => plug_out e _ hx
      rw [he]
      exact mdifferentiableAt_const
  · refine continuous_iff_continuousAt.mpr fun a => ?_
    rcases region_safe e hr a.2 with ha|ha
    · have hu : ContinuousAt u a :=
        continuousAt_fst.prodMk ((e.continuousAt ha).comp continuousAt_snd)
      have huq := e.open_target.uniqueMDiffOn (I := 𝓡 2)
      have ht := hs.continuousOn_tangentMapWithin (by simp) huq
      have hp : Continuous (Bundle.TotalSpace.proj : TangentBundle (𝓡 2) Plane → Plane) :=
        (tangentBundleModelSpaceHomeomorph (𝓡 2)).continuous.fst
      have ht' := ht.continuousAt (x := speed (𝓡 2) F (u a))
        ((e.open_target.preimage hp).mem_nhds (hm a ha))
      apply ContinuousAt.congr_of_eventuallyEq _ (speed_local (eq a ha))
      have hh := hF.cont.continuousAt.comp hu
      apply (ht'.comp (f := speed (𝓡 2) F ∘ u) hh).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ha)]
        with b hb
      simp only [Function.comp_apply]
      rw [tangentMapWithin_eq_tangentMap (huq _ (hm b hb)) (hd (hm b hb))]
      exact tangentMap_comp_at (⟨b.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
        (hd (hm b hb)) (hF.diff (e b.2) b.1)
    · have he : q =ᶠ[𝓝 a] (fun z => (1 : L ≃ₜ L) z.2) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds ha] with b hb
        exact plug_fixed e (hf b.1) _ hb
      exact (time_const 1).cont.continuousAt.congr_of_eventuallyEq (speed_local he)

end

section

/-! Purely topological local factors, with eventual stationarity
on a neighborhood of each point of a possibly noncompact surface. -/

open Metric
variable {X : Type*} [TopologicalSpace X]

private structure Patch (D : X → OpenPartialHomeomorph X Plane) where
  owner : X
  c : Plane
  r : ℝ
  nonneg : 0 ≤ r
  room : closedBall c (4*r) ⊆ (D owner).target
  u : Plane ≃ₜ Plane
  fixed : FixOff (ball c r) u

variable {D : X → OpenPartialHomeomorph X Plane}

private def Patch.op (b : Patch D) : X → X := plug (D b.owner) b.u

private def Patch.area (b : Patch D) : Set X := region (D b.owner) b.c (4*b.r)

private structure LocalSeries (D : X → OpenPartialHomeomorph X Plane) (k : X ≃ₜ X) where
  g : ℕ → X ≃ₜ X
  patch : ℕ → Patch D
  start : ∀ x, g 0 x = x
  step : ∀ n x, g (n+1) x = (patch n).op (g n x)
  tail : ∀ x, ∃ V ∈ 𝓝 x, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ V,
    g n y = k y ∧ k y ∉ (patch n).area

end

section

/-! Continuous paths in the homeomorphism group, written using joint
continuity so that no choice of topology on the group is needed. -/

open Metric
variable {X : Type*} [TopologicalSpace X]

private structure Family (X : Type*) [TopologicalSpace X] where
  op : ℝ → X ≃ₜ X
  cont : Continuous (fun a : ℝ × X => op a.1 a.2)
  back : Continuous (fun a : ℝ × X => (op a.1).symm a.2)

namespace Family

private def const (k : X ≃ₜ X) : Family X :=
  ⟨fun _ => k, k.continuous.comp continuous_snd, k.symm.continuous.comp continuous_snd⟩

private def inv (P : Family X) : Family X := ⟨fun t => (P.op t)⁻¹, P.back, P.cont⟩

private def mul (P Q : Family X) : Family X :=
  ⟨fun t => P.op t * Q.op t, P.cont.comp (continuous_fst.prodMk Q.cont),
    Q.back.comp (continuous_fst.prodMk P.back)⟩

private def along (P : Family X) {f : ℝ → ℝ} (hf : Continuous f) : Family X :=
  ⟨fun t => P.op (f t), P.cont.comp ((hf.comp continuous_fst).prodMk continuous_snd),
    P.back.comp ((hf.comp continuous_fst).prodMk continuous_snd)⟩

private lemma of_isotopy {k : X ≃ₜ X} (hk : FromId k) : ∃ P : Family X, P.op 0 = 1 ∧ P.op 1 = k := by
  obtain ⟨H, ht, h0, h1⟩ := hk
  have ht' (a : ℝ × X) : (H.symm a).1 = a.1 :=
    (ht (H.symm a)).symm.trans (congrArg Prod.fst (H.apply_symm_apply a))
  let K : ℝ → X ≃ₜ X := fun t => {
    toFun := fun x => (H (t, x)).2
    invFun := fun x => (H.symm (t, x)).2
    left_inv := by
      intro x
      have h : (t, (H (t, x)).2) = H (t, x) := Prod.ext (ht (t,x)).symm rfl
      change (H.symm (t, (H (t, x)).2)).2 = x
      rw [h, H.symm_apply_apply]
    right_inv := by
      intro x
      have h : (t, (H.symm (t, x)).2) = H.symm (t, x) := Prod.ext (ht' (t,x)).symm rfl
      change (H (t, (H.symm (t, x)).2)).2 = x
      rw [h, H.apply_symm_apply]
    continuous_toFun := (H.continuous.comp (continuous_const.prodMk continuous_id)).snd
    continuous_invFun := (H.symm.continuous.comp (continuous_const.prodMk continuous_id)).snd
  }
  exact ⟨⟨K, H.continuous.snd, H.symm.continuous.snd⟩,
    Homeomorph.ext fun x => congrArg Prod.snd (h0 x), Homeomorph.ext fun x => congrArg Prod.snd (h1 x)⟩

end Family

variable {D : X → OpenPartialHomeomorph X Plane} {Z : Set X}

private structure Site (D : X → OpenPartialHomeomorph X Plane) (Z : Set X) where
  owner : X
  c : Plane
  r : ℝ
  pos : 0 < r
  room : closedBall c (4*r) ⊆ (D owner).target
  avoid : Disjoint (region (D owner) c (4*r)) Z

private def Site.core (b : Site D Z) : Set X := region (D b.owner) b.c (b.r/2)

private lemma Site.open_core (b : Site D Z) : IsOpen b.core :=
  (D b.owner).isOpen_inter_preimage isOpen_ball

/-- A word may use only enlarged disks disjoint from the protected set. -/
private inductive Word (D : X → OpenPartialHomeomorph X Plane) (Z : Set X) : (X ≃ₜ X) → Prop where
  | nil : Word D Z 1
  | cons {u g : X ≃ₜ X} (b : Patch D) (avoid : Disjoint b.area Z)
      (eq : ∀ x, u x = b.op x) (tail : Word D Z g) : Word D Z (u * g)

private lemma Word.mul {u g : X ≃ₜ X} (hu : Word D Z u) (hg : Word D Z g) : Word D Z (u*g) := by
  induction hu with
  | nil => rwa [one_mul]
  | cons b ha he _ ih =>
    rw [mul_assoc]
    exact .cons b ha he ih

private def Patch.inv (b : Patch D) : Patch D :=
  ⟨b.owner, b.c, b.r, b.nonneg, b.room, b.u.symm, b.fixed.symm⟩

private lemma Patch.inv_op (b : Patch D) (x : X) : b.inv.op (b.op x) = x := by
  let e := D b.owner
  by_cases hx : x ∈ e.source
  · have hs : ball b.c b.r ⊆ e.target := (ball_subset_ball (by linarith [b.nonneg] :
        b.r ≤ 4*b.r)).trans (ball_subset_closedBall.trans b.room)
    have hm := (b.fixed.mono hs).maps b.u.injective (e.map_source hx)
    change plug e b.u.symm (plug e b.u x) = x
    rw [plug_in e b.u hx, plug_in e _ (e.map_target hm), e.right_inv hm,
      b.u.symm_apply_apply, e.left_inv hx]
  · change plug e b.u.symm (plug e b.u x) = x
    rw [plug_out _ _ hx, plug_out _ _ hx]

private lemma Word.inv {g : X ≃ₜ X} (hg : Word D Z g) : Word D Z g⁻¹ := by
  induction hg with
  | nil => rw [inv_one]; exact .nil
  | @cons u g b ha he _ ih =>
    rw [mul_inv_rev]
    apply ih.mul
    have he' (x : X) : (u⁻¹ : X ≃ₜ X) x = b.inv.op x := by
      obtain ⟨y, rfl⟩ := u.surjective x
      change u.symm (u y) = b.inv.op (u y)
      rw [u.symm_apply_apply, he, b.inv_op]
    simpa only [mul_one] using Word.cons b.inv ha he' (Word.nil (D := D) (Z := Z))

/-- Relative extension for a path of germs of local homeomorphisms of
the plane. The closed disk is in both the source and the target. -/
private def DiskIsotopy : Prop :=
  ∀ (c : Plane) (r : ℝ), 0 < r → ∀ (F V : Set Plane), IsClosed F → IsOpen V → F ⊆ V →
    ∀ (a : ℝ) (I : Set ℝ), IsOpen I → a ∈ I → ∀ P : ℝ → OpenPartialHomeomorph Plane Plane,
      (∀ t ∈ I, closedBall c r ⊆ (P t).source ∩ (P t).target) →
      ContinuousOn (fun z : ℝ × Plane => P z.1 z.2) (I ×ˢ closedBall c r) →
      ContinuousOn (fun z : ℝ × Plane => (P z.1).symm z.2) (I ×ˢ closedBall c r) →
      (∀ x ∈ closedBall c r, P a x = x) →
      (∀ t ∈ I, EqOn (P t) id (ball c r ∩ V)) →
      ∃ B : ℝ → Plane ≃ₜ Plane, Continuous (fun z : ℝ × Plane => B z.1 z.2) ∧
        B a = 1 ∧ (∀ t, FixOff (ball c r) (B t)) ∧
        ∀ᶠ t in 𝓝 a, EqOn (B t) (P t) (ball c (r/2)) ∧ EqOn (B t) id F

end

section

open Metric
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {D : X → OpenPartialHomeomorph X Plane} {Z F V : Set X} {a : ℝ}

private lemma lift_disk (ex : DiskIsotopy) (b : Site D Z)
    (hf : IsClosed F) (hv : IsOpen V) (hfv : F ⊆ V)
    (P : Family X) (ha : P.op a = 1) (hp : ∀ᶠ t in 𝓝 a, EqOn (P.op t) id V) :
    ∃ B : Family X, B.op a = 1 ∧ (∀ t, Word D Z (B.op t)) ∧
      ∀ᶠ t in 𝓝 a, EqOn (B.op t) (P.op t) b.core ∧ EqOn (B.op t) id F := by
  let e := D b.owner
  let C := closedBall b.c b.r
  have hC : C ⊆ e.target := (closedBall_subset_closedBall (by linarith [b.pos] :
    b.r ≤ 4*b.r)).trans b.room
  have hbt : ball b.c b.r ⊆ e.target := ball_subset_closedBall.trans hC
  let H : ℝ × X → X := fun z => P.op z.1 z.2
  let R : ℝ × X → X := fun z => (P.op z.1).symm z.2
  let K := e.symm '' C
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hC)
  have hsub : ({a} : Set ℝ) ×ˢ K ⊆ (H ⁻¹' e.source ∩ R ⁻¹' e.source) := by
    rintro ⟨t,x⟩ ⟨ht, y, hy, rfl⟩
    change t = a at ht
    change P.op t (e.symm y) ∈ e.source ∧ (P.op t).symm (e.symm y) ∈ e.source
    rw [ht, ha]
    exact ⟨e.map_target (hC hy),e.map_target (hC hy)⟩
  obtain ⟨I,T,hi,_,hi',ht,hs⟩ := generalized_tube_lemma isCompact_singleton hk
    ((e.open_source.preimage P.cont).inter (e.open_source.preimage P.back)) hsub
  obtain ⟨J,hj,ho,haJ⟩ := _root_.mem_nhds_iff.mp hp
  have hI : a ∈ I ∩ J := ⟨hi' (mem_singleton a), haJ⟩
  have hm (t) (htt : t ∈ I) (y) (hy : y ∈ C) :
      P.op t (e.symm y) ∈ e.source ∧ (P.op t).symm (e.symm y) ∈ e.source :=
    @hs (t, e.symm y) ⟨htt, ht ⟨y,hy,rfl⟩⟩
  let G := fun t => e.symm.trans ((P.op t).toOpenPartialHomeomorph.trans e)
  have gd (t) (htt : t ∈ I ∩ J) : C ⊆ (G t).source ∩ (G t).target := by
    intro y hy
    exact ⟨⟨hC hy,mem_univ _,(hm t htt.1 y hy).1⟩,⟨hC hy,mem_univ _⟩,(hm t htt.1 y hy).2⟩
  have cc : ContinuousOn (fun z : ℝ × Plane => (z.1, e.symm z.2)) ((I ∩ J) ×ˢ C) :=
    continuousOn_fst.prodMk (e.continuousOn_symm.comp continuousOn_snd (fun _ h => hC h.2))
  have cg : ContinuousOn (fun z : ℝ × Plane => G z.1 z.2) ((I ∩ J) ×ˢ C) :=
    e.continuousOn.comp (P.cont.comp_continuousOn cc) (fun _ h => (hm _ h.1.1 _ h.2).1)
  have ci : ContinuousOn (fun z : ℝ × Plane => (G z.1).symm z.2) ((I ∩ J) ×ˢ C) :=
    e.continuousOn.comp (P.back.comp_continuousOn cc) (fun _ h => (hm _ h.1.1 _ h.2).2)
  have gid (y) (hy : y ∈ C) : G a y = y := by
    change e (P.op a (e.symm y)) = _
    rw [ha]
    exact e.right_inv (hC hy)
  have gfix (t) (ht' : t ∈ I ∩ J) :
      EqOn (G t) id (ball b.c b.r ∩ (e.target ∩ e.symm ⁻¹' V)) := by
    intro x hx
    change e (P.op t (e.symm x)) = x
    rw [show P.op t (e.symm x) = e.symm x from (hj ht'.2) hx.2.2, e.right_inv hx.2.1]
  have hfc := (e.continuousOn_symm.mono hC).preimage_isClosed_of_isClosed isClosed_closedBall hf
  obtain ⟨B, cb, ba, hb, eb⟩ := ex b.c b.r b.pos _ _ hfc (e.isOpen_inter_preimage_symm hv)
    (fun _ h => ⟨hC h.1, hfv h.2⟩) a _ (hi.inter ho) hI G gd cg ci gid gfix
  let G' : ℝ × X → X := fun z => plug e (B z.1) z.2
  have cg' : Continuous G' := plug_cont e hC cb (fun t => (B t).injective) hb
  have bg' (t : ℝ) : Bijective (fun x => G' (t,x)) :=
    plug_bij e (B t).bijective ((hb t).mono hbt)
  obtain ⟨A, he, hback⟩ := compact_inverse cg' bg' hk
    (fun t => (plug_fixed e (hb t)).mono (region_subset e _ _))
  have heq : (fun z : ℝ × X => A z.1 z.2) = G' := funext fun z => he _ _
  refine ⟨⟨A, heq.symm ▸ cg', hback⟩, ?_, ?_, ?_⟩
  · change A a = 1
    apply Homeomorph.ext
    intro x
    rw [he]
    change plug e (B a) x = x
    rw [ba]
    exact plug_id e x
  · intro t
    let p : Patch D := ⟨b.owner, b.c, b.r, b.pos.le, b.room, B t, hb t⟩
    have hw : Word D Z (A t * 1) := .cons p b.avoid (he t) .nil
    rwa [mul_one] at hw
  · filter_upwards [eb, hi.mem_nhds hI.1] with t ht' htI
    constructor
    · rintro x ⟨hx, hy⟩
      have hy' : e x ∈ ball b.c b.r := ball_subset_ball (by linarith [b.pos] : b.r/2 ≤ b.r) hy
      change A t x = P.op t x
      rw [he]
      change plug e (B t) x = _
      rw [plug_in e _ hx, show B t (e x) = e (P.op t (e.symm (e x))) from ht'.1 hy,
        e.left_inv (hm t htI _ (ball_subset_closedBall hy')).1, e.left_inv hx]
    · intro x hx
      change A t x = x
      rw [he]
      by_cases hy : x ∈ region e b.c b.r
      · change plug e (B t) x = x
        have hxf : e.symm (e x) ∈ F := (e.left_inv hy.1).symm ▸ hx
        have hxx : B t (e x) = e x := ht'.2 ⟨ball_subset_closedBall hy.2, hxf⟩
        rw [plug_in e _ hy.1, hxx, e.left_inv hy.1]
      · exact plug_fixed e (hb t) _ hy

end

section

/-! A finite number of local extensions matches any compact restriction
of a sufficiently short interval of an isotopy. -/

open Metric

variable {X : Type*} [TopologicalSpace X] {D : X → OpenPartialHomeomorph X Plane}
    {Z V K : Set X} {a : ℝ}

private lemma site_at (hD : ∀ x, x ∈ (D x).source) (hz : IsClosed Z) (x : X) (hx : x ∉ Z) :
    ∃ b : Site D Z, x ∈ b.core := by
  let e := D x
  have he : e x ∈ e.target ∩ e.symm ⁻¹' Zᶜ :=
    ⟨e.map_source (hD x), show e.symm (e x) ∉ Z by rwa [e.left_inv (hD x)]⟩
  obtain ⟨ε, hε, hs⟩ := nhds_basis_closedBall.mem_iff.mp
    ((e.isOpen_inter_preimage_symm hz.isOpen_compl).mem_nhds he)
  let r := ε/4
  have hp : 0 < r := by unfold r; positivity
  have hs' : closedBall (e x) (4*r) ⊆ e.target ∩ e.symm ⁻¹' Zᶜ := by
    rwa [show 4*r = ε by unfold r; ring]
  have ha : Disjoint (region e (e x) (4*r)) Z := by
    rw [disjoint_left]
    intro y hy hzy
    have h : e.symm (e y) ∉ Z := (hs' (ball_subset_closedBall hy.2)).2
    exact h (by rwa [e.left_inv hy.1])
  exact ⟨⟨x, e x, r, hp, fun _ h => (hs' h).1, ha⟩, hD x, mem_ball_self (half_pos hp)⟩

private lemma finite_sites (hD : ∀ x, x ∈ (D x).source) (hz : IsClosed Z) (hv : IsOpen V)
    (hzv : Z ⊆ V) (hk : IsCompact K) :
    ∃ s : Finset (Site D Z), ∀ x ∈ K, x ∈ V ∨ ∃ b ∈ s, x ∈ b.core := by
  have hs : K \ V ⊆ ⋃ b : Site D Z, b.core := by
    rintro x ⟨_, hvx⟩
    obtain ⟨b, hb⟩ := site_at hD hz x (fun h => hvx (hzv h))
    exact mem_iUnion.mpr ⟨b, hb⟩
  obtain ⟨s, h⟩ := (hk.diff hv).elim_finite_subcover _ Site.open_core hs
  refine ⟨s, fun x hx => or_iff_not_imp_left.mpr fun he => ?_⟩
  obtain ⟨b, hb, hx'⟩ := mem_iUnion₂.mp (h ⟨hx, he⟩)
  exact ⟨b, hb, hx'⟩

private lemma match_compact [T2Space X] [LocallyCompactSpace X] [NormalSpace X]
    (ex : DiskIsotopy) (hk : IsCompact K) (s : Finset (Site D Z))
    (hv : IsOpen V) (hcover : ∀ x ∈ K, x ∈ V ∨ ∃ b ∈ s, x ∈ b.core)
    (P : Family X) (ha : P.op a = 1) (hp : ∀ᶠ t in 𝓝 a, EqOn (P.op t) id V) :
    ∃ B : Family X, (∀ t, Word D Z (B.op t)) ∧ ∀ᶠ t in 𝓝 a, EqOn (B.op t) (P.op t) K := by
  classical
  induction s using Finset.induction_on generalizing V P with
  | empty =>
    have hkv : K ⊆ V := fun x hx => by simpa using hcover x hx
    refine ⟨Family.const 1, fun _ => .nil, ?_⟩
    filter_upwards [hp] with t ht
    exact fun _ hx => (ht (hkv hx)).symm
  | @insert b s _ ih =>
    let W := ⋃ c ∈ s, c.core
    have hw : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Site.open_core _
    have hsub : K \ (b.core ∪ W) ⊆ V := by
      rintro x ⟨hx, hn⟩
      apply (hcover x hx).resolve_right
      rintro ⟨c, hc, hxc⟩
      rcases Finset.mem_insert.mp hc with rfl|h
      · exact hn (.inl hxc)
      exact hn (.inr (mem_iUnion₂.mpr ⟨c,h,hxc⟩))
    obtain ⟨U, hu, hu', hcl⟩ := normal_exists_closure_subset
      (hk.isClosed.inter (b.open_core.union hw).isClosed_compl) hv hsub
    obtain ⟨B, ba, bw, hb⟩ := lift_disk ex b isClosed_closure hv hcl P ha hp
    let Q := B.inv.mul P
    have qa : Q.op a = 1 := by
      change (B.op a)⁻¹ * P.op a = _
      rw [ba, ha, inv_one, one_mul]
    have qh : ∀ᶠ t in 𝓝 a, EqOn (Q.op t) id (b.core ∪ U) := by
      filter_upwards [hp, hb] with t ht ht'
      intro x hx
      have he : B.op t x = P.op t x := by
        rcases hx with h|h
        · exact ht'.1 h
        · exact (ht'.2 (subset_closure h)).trans (ht (hcl (subset_closure h))).symm
      change (B.op t).symm (P.op t x) = x
      rw [← he, Homeomorph.symm_apply_apply]
    have cov (x) (hx : x ∈ K) : x ∈ b.core ∪ U ∨ ∃ c ∈ s, x ∈ Site.core c := by
      by_cases h : x ∈ b.core ∪ W
      · refine h.imp Or.inl fun h' => ?_
        obtain ⟨c, hc, hx'⟩ := mem_iUnion₂.mp h'
        exact ⟨c, hc, hx'⟩
      exact .inl (.inr (hu' ⟨hx, h⟩))
    obtain ⟨C, cw, hc⟩ := ih (b.open_core.union hu) cov Q qa qh
    refine ⟨B.mul C, fun t => (bw t).mul (cw t), ?_⟩
    filter_upwards [hc] with t ht
    intro x hx
    change B.op t (C.op t x) = _
    rw [ht hx]
    exact (B.op t).apply_symm_apply (P.op t x)

end

section

/-! Short lifts give local constancy of a relative isotopy class.
Connectedness of the real line then supplies a finite word at time one. -/

variable {X : Type*} [TopologicalSpace X] {D : X → OpenPartialHomeomorph X Plane}
    {Z K V : Set X} {g f : X ≃ₜ X}

private def Stationary (K : Set X) (g : X ≃ₜ X) : Prop :=
  ∃ P : Family X, P.op 0 = 1 ∧ P.op 1 = g ∧ ∀ t, EqOn (P.op t) id K

private lemma Stationary.one (K : Set X) : Stationary K 1 :=
  ⟨Family.const 1, rfl, rfl, fun _ _ _ => rfl⟩

private lemma Stationary.mul (hg : Stationary K g) (hf : Stationary K f) : Stationary K (g * f) := by
  obtain ⟨P, ha, hb, hp⟩ := hg
  obtain ⟨Q, hc, hd, hq⟩ := hf
  refine ⟨P.mul Q, ?_, ?_, ?_⟩
  · change P.op 0 * Q.op 0 = 1
    rw [ha, hc, mul_one]
  · change P.op 1 * Q.op 1 = _
    rw [hb, hd]
  · intro t x hx
    change P.op t (Q.op t x) = _
    rw [hq t hx]
    exact hp t hx

private lemma Stationary.inv (hg : Stationary K g) : Stationary K g⁻¹ := by
  obtain ⟨P, ha, rfl, hp⟩ := hg
  refine ⟨P.inv, ?_, rfl, ?_⟩
  · change (P.op 0)⁻¹ = 1
    rw [ha, inv_one]
  · intro t x hx
    change (P.op t).symm x = x
    exact (P.op t).injective (((P.op t).apply_symm_apply _).trans (hp t hx).symm)

private lemma Stationary.mono (hg : Stationary K g) (h : V ⊆ K) : Stationary V g := by
  obtain ⟨P, ha, hb, hp⟩ := hg
  exact ⟨P, ha, hb, fun t => (hp t).mono h⟩

private lemma interval_move {s t l u : ℝ} (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l u) :
    ∃ m : ℝ → ℝ, Continuous m ∧ m 0 = s ∧ m 1 = t ∧ ∀ x, m x ∈ Ioo l u := by
  let m := fun x : ℝ => max (min s t) (min (max s t) (s + (t - s) * x))
  refine ⟨m, by unfold m; fun_prop, ?_, ?_, ?_⟩
  · simp [m]
  · simp [m]
  · exact fun _ => ⟨lt_of_lt_of_le (lt_min hs.1 ht.1) (le_max_left _ _),
      max_lt ((min_le_left s t).trans_lt hs.2) ((min_le_left _ _).trans_lt (max_lt hs.2 ht.2))⟩

private def Reached (D : X → OpenPartialHomeomorph X Plane) (Z K : Set X) (P : Family X) (t : ℝ) : Prop :=
  ∃ v : X ≃ₜ X, Word D Z v ∧ Stationary K ((P.op t)⁻¹ * v)

private lemma reached_transfer {P B : Family X} {s t l u : ℝ} {a : ℝ}
    (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l u)
    (bw : ∀ x, Word D Z (B.op x))
    (hb : ∀ y ∈ Ioo l u, ∀ x ∈ K, B.op y (P.op a x) = P.op y x)
    (h : Reached D Z K P s) : Reached D Z K P t := by
  obtain ⟨v, hv, hr⟩ := h
  obtain ⟨m, cm, hm, hm', hI⟩ := interval_move hs ht
  let Q := ((P.inv.mul B).mul (Family.const ((B.op s)⁻¹ * P.op s))).along cm
  have hq : Stationary K ((P.op t)⁻¹ * B.op t * ((B.op s)⁻¹ * P.op s)) := by
    refine ⟨Q, ?_, ?_, ?_⟩
    · change (P.op (m 0))⁻¹ * B.op (m 0) * ((B.op s)⁻¹ * P.op s) = 1
      rw [hm, mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
    · change (P.op (m 1))⁻¹ * B.op (m 1) * ((B.op s)⁻¹ * P.op s) = _
      rw [hm']
    · intro y x hx
      change (P.op (m y)).symm (B.op (m y) ((B.op s).symm (P.op s x))) = x
      rw [← hb s hs x hx, Homeomorph.symm_apply_apply, hb _ (hI y) x hx,
        Homeomorph.symm_apply_apply]
  refine ⟨B.op t * ((B.op s)⁻¹ * v), (bw t).mul ((bw s).inv.mul hv), ?_⟩
  have hx := hq.mul hr
  simpa only [mul_assoc, mul_inv_cancel_left] using hx

private lemma relative_word [T2Space X] [LocallyCompactSpace X] [NormalSpace X]
    (ex : DiskIsotopy) (hD : ∀ x, x ∈ (D x).source)
    (hz : IsClosed Z) (hv : IsOpen V) (hzv : Z ⊆ V) (hk : IsCompact K)
    (hg : Stationary V g) : ∃ v, Word D Z v ∧ Stationary K (v * g) := by
  obtain ⟨P, h0, rfl, hp⟩ := hg
  let A := {t | Reached D Z K P t}
  have he (a : ℝ) : ∀ᶠ t in 𝓝 a, t ∈ A ↔ a ∈ A := by
    let R := P.mul (Family.const (P.op a)⁻¹)
    have ha : R.op a = 1 := mul_inv_cancel _
    have hr : ∀ᶠ t in 𝓝 a, EqOn (R.op t) id V := by
      apply Eventually.of_forall
      intro t x hx
      change P.op t ((P.op a).symm x) = x
      have h : (P.op a).symm x = x :=
        (P.op a).injective (((P.op a).apply_symm_apply _).trans (hp a hx).symm)
      rw [h]
      exact hp t hx
    have hK := hk.image (P.op a).continuous
    obtain ⟨s, hs⟩ := finite_sites hD hz hv hzv hK
    obtain ⟨B, bw, hb⟩ := match_compact ex hK s hv hs R ha hr
    obtain ⟨l, u, hau, hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hb
    have hb' (t : ℝ) (ht : t ∈ Ioo l u) (x) (hx : x ∈ K) : B.op t (P.op a x) = P.op t x := by
      have h : B.op t (P.op a x) = P.op t ((P.op a).symm (P.op a x)) :=
        (hu ht) (mem_image_of_mem _ hx)
      rwa [Homeomorph.symm_apply_apply] at h
    filter_upwards [isOpen_Ioo.mem_nhds hau] with t ht
    exact ⟨reached_transfer ht hau bw hb', reached_transfer hau ht bw hb'⟩
  have hA : IsClopen A := by
    constructor
    · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun a ha =>
        (he a).mono fun _ h => mt h.mp ha)
    · exact isOpen_iff_mem_nhds.mpr fun a ha => (he a).mono fun _ h => h.mpr ha
  have hin : (0 : ℝ) ∈ A := ⟨1, .nil, by rw [h0, inv_one, mul_one]; exact .one K⟩
  have h1 : (1 : ℝ) ∈ A := by rw [hA.eq_univ ⟨0, hin⟩]; exact mem_univ _
  obtain ⟨v, hw, hs⟩ := h1
  refine ⟨v⁻¹, hw.inv, ?_⟩
  simpa only [mul_inv_rev, inv_inv] using hs.inv

end

section

/-! Finite words with a positive length and intermediate products.
An empty word takes a single stationary slot in a disk of radius zero. -/

open Metric
variable {X : Type*} [TopologicalSpace X] {D : X → OpenPartialHomeomorph X Plane}
    {Z : Set X} {g : X ≃ₜ X}

private structure Block (D : X → OpenPartialHomeomorph X Plane) (Z : Set X) (g : X ≃ₜ X) where
  len : ℕ
  pos : 0 < len
  path : ℕ → X ≃ₜ X
  part : ℕ → Patch D
  start : path 0 = 1
  finish : path len = g
  step : ∀ j < len, ∀ x, path (j+1) x = (part j).op (path j x)
  away : ∀ j < len, Disjoint (part j).area Z

private lemma Word.block [Nonempty X] (hD : ∀ x, x ∈ (D x).source) (h : Word D Z g) :
    Nonempty (Block D Z g) := by
  induction h with
  | nil =>
    let x := Classical.arbitrary X
    let c := D x x
    have hr : closedBall c (4*0) ⊆ (D x).target := by
      simpa only [mul_zero, closedBall_zero, singleton_subset_iff] using (D x).map_source (hD x)
    let b : Patch D := ⟨x, c, 0, le_rfl, hr, 1, fun _ _ => rfl⟩
    refine ⟨⟨1, one_pos, fun _ => 1, fun _ => b, rfl, rfl, ?_, ?_⟩⟩
    · exact fun _ _ y => (plug_id (D x) y).symm
    · intro j _
      change Disjoint (region (D x) c (4*0)) Z
      simp [region]
  | @cons u f b ha he _ ih =>
    obtain ⟨B⟩ := ih
    refine ⟨⟨B.len+1, Nat.succ_pos _, fun j => if j ≤ B.len then B.path j else u*f,
      fun j => if j < B.len then B.part j else b, ?_, ?_, ?_, ?_⟩⟩
    · rw [if_pos (Nat.zero_le _), B.start]
    · rw [if_neg (Nat.not_succ_le_self _)]
    · intro j hj x
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with h|h
      · subst j
        rw [if_neg (Nat.not_succ_le_self _), if_neg (lt_irrefl _), if_pos le_rfl, B.finish]
        exact he (f x)
      · rw [if_pos h, if_pos (Nat.succ_le_of_lt h), if_pos h.le]
        exact B.step _ h x
    · intro j hj
      split
      · exact B.away _ (by assumption)
      · exact ha

private lemma Block.fixes (B : Block D Z g) {y : X} (hy : y ∈ Z) {i : ℕ} (hi : i ≤ B.len) :
    B.path i y = y := by
  induction i with
  | zero => rw [B.start]; rfl
  | succ i ih =>
    rw [B.step i hi, ih (Nat.le_of_succ_le hi)]
    let b := B.part i
    have h : FixOff (ball b.c (4*b.r)) b.u := b.fixed.mono (ball_subset_ball (by linarith [b.nonneg]))
    exact plug_fixed (D b.owner) h _ (fun he => disjoint_left.mp (B.away i hi) he hy)

end

section

/-! Reindex a sequence of positive finite blocks by a single natural
number, including the equality at the last slot in each block. -/

namespace Slots

variable (b : ℕ → ℕ)

private def offset : ℕ → ℕ
  | 0 => 0
  | n+1 => offset n + b n

private lemma step (n : ℕ) : offset b (n+1) = offset b n + b n := rfl

variable (hb : ∀ n, 0 < b n)

include hb in
private lemma mono : StrictMono (offset b) :=
  strictMono_nat_of_lt_succ fun n => by rw [step]; exact Nat.lt_add_of_pos_right (hb n)

include hb in
private lemma exists_slot (m : ℕ) : ∃ n, offset b n ≤ m ∧ m < offset b (n+1) := by
  have h : ∃ n, m < offset b (n+1) := ⟨m, lt_of_lt_of_le (Nat.lt_succ_self _) ((mono b hb).id_le _)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases he : Nat.find h with
  | zero => exact Nat.zero_le _
  | succ n => exact le_of_not_gt (Nat.find_min h (show n < Nat.find h by omega))

private def slot (hb : ∀ n, 0 < b n) (m : ℕ) := (exists_slot b hb m).choose

private lemma bounds (m : ℕ) : offset b (slot b hb m) ≤ m ∧ m < offset b (slot b hb m + 1) :=
  (exists_slot b hb m).choose_spec

private lemma le_slot {n m : ℕ} (h : offset b n ≤ m) : n ≤ slot b hb m :=
  Nat.le_of_lt_succ ((mono b hb).lt_iff_lt.mp (h.trans_lt (bounds b hb m).2))

private lemma slot_add {i n : ℕ} (hi : i < b n) : slot b hb (offset b n + i) = n := by
  apply le_antisymm _ (le_slot b hb (Nat.le_add_right _ _))
  apply Nat.le_of_lt_succ
  apply (mono b hb).lt_iff_lt.mp
  exact (bounds b hb _).1.trans_lt (Nat.add_lt_add_left hi _)

end Slots

variable {X : Type*} [TopologicalSpace X] {D : X → OpenPartialHomeomorph X Plane}
    {k : X ≃ₜ X}

open Slots in
private lemma flatten (K : CompactExhaustion X) (g v : ℕ → X ≃ₜ X)
    (h0 : g 0 = 1) (hs : ∀ n, g (n+1) = v n * g n)
    (hfix : ∀ n y, k y ∈ K n → g n y = k y)
    (B : ∀ n, Block D (K n) (v n)) : Nonempty (LocalSeries D k) := by
  let b := fun n => (B n).len
  have hb (n) : 0 < b n := (B n).pos
  let j := slot b hb
  let d := fun m => m - offset b (j m)
  let G := fun m => (B (j m)).path (d m) * g (j m)
  let p := fun m => (B (j m)).part (d m)
  have hlt (m) : d m < b (j m) := by
    have hl : offset b (j m) ≤ m ∧ m < offset b (j m + 1) := bounds b hb m
    rw [step] at hl
    unfold d
    omega
  have hmain (n i) (hi : i < b n) : G (offset b n + i) = (B n).path i * g n := by
    have he : j (offset b n + i) = n := slot_add b hb hi
    unfold G d
    rw [he, Nat.add_sub_cancel_left]
  have hleft (n) : G (offset b n) = g n := by
    simpa only [Nat.add_zero, (B n).start, one_mul] using hmain n 0 (hb n)
  have hall (n i) (hi : i ≤ b n) : G (offset b n + i) = (B n).path i * g n := by
    rcases hi.eq_or_lt with h|h
    · subst i
      rw [← step, hleft, hs, show (B n).path (b n) = _ from (B n).finish]
    · exact hmain n i h
  refine ⟨⟨G, p, ?_, ?_, ?_⟩⟩
  · intro x
    change G (offset b 0) x = _
    rw [hleft, h0]
    rfl
  · intro m x
    have he : m+1 = offset b (j m) + (d m + 1) := by
      have h : offset b (j m) ≤ m := (bounds b hb m).1
      unfold d
      omega
    rw [he, hall _ _ (hlt m)]
    exact (B (j m)).step _ (hlt m) _
  · intro x
    obtain ⟨n, hn⟩ := K.exists_mem_nhds (k x)
    refine ⟨k ⁻¹' K n, k.continuous.continuousAt.preimage_mem_nhds hn, offset b n, ?_⟩
    intro m hm y hy
    have hk : k y ∈ K (j m) := K.subset (le_slot b hb hm) hy
    constructor
    · change (B (j m)).path (d m) (g (j m) y) = _
      rw [hfix _ _ hk]
      exact (B (j m)).fixes hk (hlt m).le
    · exact fun h => disjoint_left.mp ((B (j m)).away _ (hlt m)) h hk

end

section

/-! Fine fragmentation follows from relative extension without
quantitative bounds. We keep track of where the disks are pulled back
by the preceding factors. -/

open Metric
namespace Sketch

variable {c : Plane} {r δ : ℝ} {g h k : Plane ≃ₜ Plane}

private def Link (c : Plane) (r δ : ℝ) (g h : Plane ≃ₜ Plane) : Prop :=
  ∃ (y : Plane) (s : ℝ), 0 < s ∧ dist y c + 4*s ≤ 2*r ∧
    FixOff (ball y s) (h * g⁻¹ : Plane ≃ₜ Plane) ∧ Narrow g (ball y (4*s)) δ

private lemma Link.symm (hl : Link c r δ g h) : Link c r δ h g := by
  obtain ⟨y,s,hs,hy,hf,hn⟩ := hl
  have hi : FixOff (ball y s) (g * h⁻¹ : Plane ≃ₜ Plane) := by
    have hx : FixOff (ball y s) ((h * g⁻¹)⁻¹ : Plane ≃ₜ Plane) := hf.symm
    rwa [mul_inv_rev, inv_inv] at hx
  have hm := (hi.mono (ball_subset_ball (by linarith : s ≤ 4*s))).maps (Homeomorph.injective _)
  refine ⟨y,s,hs,hy,hi,fun x hx z hz => ?_⟩
  have h' := hn _ (hm hx) _ (hm hz)
  change dist (g.symm (g (h.symm x))) (g.symm (g (h.symm z))) ≤ δ at h'
  rwa [g.symm_apply_apply, g.symm_apply_apply] at h'

private abbrev Walk (c : Plane) (r δ : ℝ) := Relation.ReflTransGen (Link c r δ)

private lemma walk_symm (hw : Walk c r δ g h) : Walk c r δ h g := by
  induction hw with
  | refl => exact .refl
  | tail _ hl ih => exact ih.head hl.symm

private lemma walk_list (hw : Walk c r δ g h) :
    ∃ (n : ℕ) (p : ℕ → Plane ≃ₜ Plane), p 0 = g ∧ p n = h ∧
      ∀ i < n, Link c r δ (p i) (p (i+1)) := by
  induction hw with
  | refl => exact ⟨0,fun _ => g,rfl,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | @tail u v _ hl ih =>
    obtain ⟨n,p,h0,hn,hp⟩ := ih
    refine ⟨n+1,fun i => if i ≤ n then p i else v,by simp [h0],by simp,?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|e
    · subst i
      simpa only [if_pos le_rfl, if_neg (Nat.not_succ_le_self _), hn] using hl
    · dsimp only
      rw [if_pos e.le, if_pos (Nat.succ_le_of_lt e)]
      exact hp i e

private lemma narrow_near {a s : ℝ} {y : Plane} {L : Family Plane}
    (h : ∀ x ∈ closedBall y (4*s), ∀ z ∈ closedBall y (4*s),
      dist ((L.op a).symm x) ((L.op a).symm z) < δ) :
    ∀ᶠ t in 𝓝 a, Narrow (L.op t) (ball y (4*s)) δ := by
  let Q : ℝ × (Plane × Plane) → ℝ := fun z =>
    dist ((L.op z.1).symm z.2.1) ((L.op z.1).symm z.2.2)
  have cq : Continuous Q := (L.back.comp (continuous_fst.prodMk continuous_snd.fst)).dist
    (L.back.comp (continuous_fst.prodMk continuous_snd.snd))
  have hk := isCompact_closedBall y (4*s)
  have hs : ({a} : Set ℝ) ×ˢ (closedBall y (4*s) ×ˢ closedBall y (4*s)) ⊆ Q ⁻¹' Iio δ := by
    rintro ⟨t,x,z⟩ ⟨ht,hx,hz⟩
    change t = a at ht
    subst t
    exact h x hx z hz
  obtain ⟨I,_,hi,_,ha,hb,hc⟩ := generalized_tube_lemma isCompact_singleton (hk.prod hk)
    (isOpen_Iio.preimage cq) hs
  filter_upwards [hi.mem_nhds (ha (mem_singleton a))] with t ht
  intro x hx z hz
  exact le_of_lt (@hc (t,x,z) ⟨ht,hb ⟨ball_subset_closedBall hx, ball_subset_closedBall hz⟩⟩)

private lemma family_of_disk (B : ℝ → Plane ≃ₜ Plane) (hc : Continuous (fun z : ℝ × Plane => B z.1 z.2))
    (ho : ∀ t, FixOff (ball c r) (B t)) : ∃ P : Family Plane, P.op = B := by
  obtain ⟨A,he,ha⟩ := compact_inverse hc (fun t => (B t).bijective)
    (isCompact_closedBall c r) (fun t => (ho t).mono ball_subset_closedBall)
  have h : A = B := funext fun t => Homeomorph.ext (he t)
  subst A
  exact ⟨⟨B,hc,ha⟩,rfl⟩

private lemma extend_inverse (ex : DiskIsotopy) {y : Plane} {s a : ℝ} (hs : 0 < s)
    {F V : Set Plane} (hf : IsClosed F) (hv : IsOpen V) (hsu : F ⊆ V)
    (P : Family Plane) (ha : P.op a = 1) (hp : ∀ᶠ t in 𝓝 a, EqOn (P.op t) id V) :
    ∃ B : Family Plane, B.op a = 1 ∧ (∀ t, FixOff (ball y s) (B.op t)) ∧
      ∀ᶠ t in 𝓝 a, EqOn (B.op t) (P.op t).symm (ball y (s/2)) ∧ EqOn (B.op t) id F := by
  obtain ⟨I,hi,ho,ha'⟩ := _root_.mem_nhds_iff.mp hp
  have he (t) (ht : t ∈ I) : EqOn (P.op t).symm id (ball y s ∩ V) := by
    intro x hx
    exact (P.op t).injective (((P.op t).apply_symm_apply x).trans ((hi ht) hx.2).symm)
  obtain ⟨B,bc,ba,bo,be⟩ := ex y s hs F V hf hv hsu a I ho ha'
    (fun t => (P.op t).symm.toOpenPartialHomeomorph) (fun _ _ _ _ => ⟨mem_univ _,mem_univ _⟩)
    P.back.continuousOn P.cont.continuousOn (fun x _ => by change (P.op a).symm x = x; rw [ha]; rfl) he
  obtain ⟨Q,hq⟩ := family_of_disk B bc bo
  subst B
  exact ⟨Q,ba,bo,be⟩

end Sketch

open Metric
namespace Sketch
variable {c : Plane} {r δ a s : ℝ}

private lemma nearby_walk (ex : DiskIsotopy) (hs : 0 < s) (T : Finset Plane)
    (ht : ∀ y ∈ T, dist y c + 4*s ≤ 2*r)
    {V : Set Plane} (hv : IsOpen V) (cover : ∀ x, x ∈ V ∨ ∃ y ∈ T, x ∈ ball y (s/2))
    (L P : Family Plane) (ha : P.op a = 1) (hp : ∀ᶠ t in 𝓝 a, EqOn (P.op t) id V)
    (hn : ∀ y ∈ T, ∀ x ∈ closedBall y (4*s), ∀ z ∈ closedBall y (4*s),
      dist ((L.op a).symm x) ((L.op a).symm z) < δ) :
    ∀ᶠ t in 𝓝 a, Walk c r δ (L.op t) (P.op t * L.op t) := by
  classical
  induction T using Finset.induction_on generalizing V L P with
  | empty =>
    filter_upwards [hp] with t h
    have he : P.op t = 1 := Homeomorph.ext fun x => h (show x ∈ V by simpa using cover x)
    rw [he, one_mul]
  | @insert y T _ ih =>
    let W := ⋃ z ∈ T, ball z (s/2)
    have hw : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    have hsub : (ball y (s/2) ∪ W)ᶜ ⊆ V := by
      intro x hx
      apply (cover x).resolve_right
      rintro ⟨z,hz,hh⟩
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact hx (.inl hh)
      exact hx (.inr (mem_iUnion₂.mpr ⟨z,h,hh⟩))
    obtain ⟨U,hu,hu',hcl⟩ := normal_exists_closure_subset
      (isOpen_ball.union hw).isClosed_compl hv hsub
    obtain ⟨B,ba,bo,be⟩ := extend_inverse (y := y) ex hs isClosed_closure hv hcl P ha hp
    let Q := P.mul B
    let M := B.inv.mul L
    have qa : Q.op a = 1 := by change P.op a * B.op a = 1; rw [ha,ba,mul_one]
    have ma : M.op a = L.op a := by change (B.op a)⁻¹ * L.op a = _; rw [ba,inv_one,one_mul]
    have qh : ∀ᶠ t in 𝓝 a, EqOn (Q.op t) id (ball y (s/2) ∪ U) := by
      filter_upwards [hp,be] with t ht he
      intro x hx
      change P.op t (B.op t x) = x
      rcases hx with hx|hx
      · rw [he.1 hx, Homeomorph.apply_symm_apply]
      · rw [he.2 (subset_closure hx)]
        exact ht (hcl (subset_closure hx))
    have hcov (x) : x ∈ ball y (s/2) ∪ U ∨ ∃ z ∈ T, x ∈ ball z (s/2) := by
      by_cases h : x ∈ ball y (s/2) ∪ W
      · refine h.imp Or.inl fun h' => ?_
        obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp h'
        exact ⟨z,hz,hx⟩
      exact .inl (.inr (hu' h))
    have ih' := ih (fun z hz => ht z (Finset.mem_insert_of_mem hz)) (isOpen_ball.union hu)
      hcov M Q qa qh (fun z hz => by rw [ma]; exact hn z (Finset.mem_insert_of_mem hz))
    filter_upwards [ih', narrow_near (hn y (Finset.mem_insert_self _ _))] with t hi he
    have hl : Link c r δ (L.op t) (M.op t) := by
      refine ⟨y,s,hs,ht y (Finset.mem_insert_self _ _),?_,he⟩
      change FixOff _ ((B.op t)⁻¹ * L.op t * (L.op t)⁻¹ : Plane ≃ₜ Plane)
      rw [mul_inv_cancel_right]
      exact (bo t).symm
    have heq : Q.op t * M.op t = P.op t * L.op t := by
      change P.op t * B.op t * ((B.op t)⁻¹ * L.op t) = _
      rw [mul_assoc, mul_inv_cancel_left]
    rw [heq] at hi
    exact hi.head hl

private lemma walk_neighborhood (ex : DiskIsotopy) (hr : 0 < r) (hd : 0 < δ)
    (P : Family Plane) (ho : ∀ t, FixOff (ball c r) (P.op t)) (a : ℝ) :
    ∀ᶠ t in 𝓝 a, Walk c r δ (P.op a) (P.op t) := by
  let L := Family.const (P.op a)
  let R := P.mul L.inv
  have ra : R.op a = 1 := mul_inv_cancel _
  have rp : ∀ᶠ t in 𝓝 a, EqOn (R.op t) id (closedBall c r)ᶜ :=
    Eventually.of_forall fun t x hx => ((ho t).comp (ho a).symm).mono ball_subset_closedBall x hx
  have huc := (isCompact_closedBall c (2*r)).uniformContinuousOn_of_continuous
    (P.op a).symm.continuous.continuousOn
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuousOn_iff.mp huc δ hd
  let s := min (r/4) (η/16)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs1 : s ≤ r/4 := min_le_left _ _
  have hs2 : s ≤ η/16 := min_le_right _ _
  let K := closedBall c r
  have hc : K ⊆ ⋃ y ∈ K, ball y (s/2) :=
    fun y hy => mem_iUnion₂.mpr ⟨y,hy,mem_ball_self (half_pos hs)⟩
  obtain ⟨T,ht,hfin,hT⟩ := (isCompact_closedBall c r).elim_finite_subcover_image
    (c := fun y => ball y (s/2)) (fun _ _ => isOpen_ball) hc
  have hmem (y) (hy : y ∈ hfin.toFinset) : dist y c ≤ r :=
    mem_closedBall.mp (ht (hfin.mem_toFinset.mp hy))
  have cover (x) : x ∈ (closedBall c r)ᶜ ∨ ∃ y ∈ hfin.toFinset, x ∈ ball y (s/2) := by
    by_cases h : x ∈ K
    · obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hT h)
      exact .inr ⟨y,hfin.mem_toFinset.mpr hy,hxy⟩
    exact .inl h
  have hsmall (y) (hy : y ∈ hfin.toFinset) (x) (hx : x ∈ closedBall y (4*s)) :
      x ∈ closedBall c (2*r) := mem_closedBall.mpr (by
    linarith [hmem _ hy, mem_closedBall.mp hx, dist_triangle x y c])
  have h := nearby_walk (c := c) (r := r) (δ := δ) ex hs hfin.toFinset
    (fun y hy => by linarith [hmem y hy]) isClosed_closedBall.isOpen_compl cover L R ra rp
    (fun y hy x hx z hz => hu _ (hsmall y hy x hx) _ (hsmall y hy z hz) (by
      linarith [mem_closedBall.mp hx, mem_closedBall.mp hz, dist_triangle_right x z y]))
  filter_upwards [h] with t ht'
  change Walk _ _ _ (P.op a) (P.op t * (P.op a)⁻¹ * P.op a) at ht'
  rwa [inv_mul_cancel_right] at ht'

end Sketch

open Metric
namespace Sketch

private lemma alexander_path {c : Plane} {r : ℝ} {k : Plane ≃ₜ Plane} (hk : FixOff (ball c r) k) :
    ∃ P : Family Plane, P.op 0 = 1 ∧ P.op 1 = k ∧ ∀ t, FixOff (ball c r) (P.op t) := by
  obtain ⟨C⟩ := cutoff_exists
  let b := fun x => k x - x
  have cb : Continuous b := k.continuous.sub continuous_id
  have hb := ball_bound cb (c := c) (r := r)
    (fun x h => sub_eq_zero.mpr (hk x (mt mem_ball.mp h.not_gt)))
  let F := fun z : ℝ × Plane => z.2 + C.ρ z.1 • b (Alexander.arg C c z)
  have cf : Continuous F :=
    continuous_snd.add (Alexander.weighted C c C.diff.continuous (fun _ h => h) cb hb)
  have hf (t) : FixOff (ball c r) (fun x => F (t,x)) :=
    fun x hx => Alexander.support C c x t r hk hx
  obtain ⟨A,he,ha⟩ := compact_inverse cf (fun t => Alexander.slices C t c k)
    (isCompact_closedBall c r) (fun t => (hf t).mono ball_subset_closedBall)
  have hh : (fun z : ℝ × Plane => A z.1 z.2) = F := funext fun z => he _ _
  refine ⟨⟨A,hh.symm ▸ cf,ha⟩, ?_, ?_, ?_⟩
  · change A 0 = 1
    apply Homeomorph.ext
    intro x
    rw [he]
    simp [F, C.left 0 (by norm_num)]
  · change A 1 = k
    apply Homeomorph.ext
    intro x
    rw [he]
    simp [F, b, Alexander.arg, C.right 1 (by norm_num)]
  · exact fun t x hx => (he t x).trans (hf t x hx)

private theorem fine_of_extension (ex : DiskIsotopy) : Fine := by
  intro c r hr k hk δ hδ
  obtain ⟨P,h0,h1,ho⟩ := alexander_path hk
  let A := {t : ℝ | Walk c r δ 1 (P.op t)}
  have hx (a) : ∀ᶠ t in 𝓝 a, t ∈ A ↔ a ∈ A := by
    filter_upwards [walk_neighborhood ex hr hδ P ho a] with t ht
    exact ⟨fun h => Relation.ReflTransGen.trans h (walk_symm ht),
      fun h => Relation.ReflTransGen.trans h ht⟩
  have hc : IsClopen A := by
    constructor
    · exact isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun a ha =>
        (hx a).mono fun _ h => mt h.mp ha)
    · exact isOpen_iff_mem_nhds.mpr fun a ha => (hx a).mono fun _ h => h.mpr ha
  have hz : (0 : ℝ) ∈ A := by
    change Walk c r δ 1 (P.op 0)
    rw [h0]
  have h : (1 : ℝ) ∈ A := by rw [hc.eq_univ ⟨0,hz⟩]; exact mem_univ _
  change Walk c r δ 1 (P.op 1) at h
  rw [h1] at h
  exact walk_list h

end Sketch

end

section

/-! The surface motion for one entry of the series. -/

open Metric
variable {L : Type*} [TopologicalSpace L] [ChartedSpace Plane L] [IsManifold (𝓡 2) ∞ L]

private structure Motion (n : ℕ) (g h : L ≃ₜ L) (U : Set L) where
  op : ℝ → L ≃ₜ L
  cont : Continuous (fun z : ℝ × L => op z.1 z.2)
  back : Continuous (fun z : ℝ × L => (op z.1).symm z.2)
  reg : TimeC1 (𝓡 2) (fun z : ℝ × L => op z.1 z.2)
  start : ∀ t, phase n t ≤ 1/4 → op t = g
  finish : ∀ t, 3/4 ≤ phase n t → op t = h
  fixed : ∀ t x, g x ∉ U → op t x = g x

private lemma patch_motion [T2Space L] (fine : Sketch.Fine)
    (b : Patch (chartAt Plane : L → OpenPartialHomeomorph L Plane))
    (g h : L ≃ₜ L) (hg : ∀ x, h x = b.op (g x)) (n : ℕ) :
    Nonempty (Motion n g h b.area) := by
  let := ChartedSpace.locallyCompactSpace Plane L
  let e := chartAt Plane b.owner
  obtain ⟨_, ⟨P⟩⟩ := Sketch.disk_motion fine b.nonneg b.fixed
  let F : ℝ × Plane → Plane := fun z => P.F (phase n z.1, z.2)
  have hc : Continuous F := P.cont.comp (((phase_cont n).comp continuous_fst).prodMk continuous_snd)
  have hi (t : ℝ) : Bijective (fun x => F (t, x)) := P.bij (phase n t)
  have hf (t : ℝ) : FixOff (ball b.c (4*b.r)) (fun x => F (t, x)) := P.outside (phase n t)
  let G : ℝ × L → L := fun z => plug e (fun x => F (z.1, x)) z.2
  have cg : Continuous G := plug_cont e b.room hc (fun t => (hi t).1) hf
  have hg' : TimeC1 (𝓡 2) G :=
    time_plug (e := e) contMDiffOn_chart_symm b.room (P.time n) (fun t => (hi t).1) hf
  have bg (t : ℝ) : Bijective (fun x => G (t, x)) :=
    plug_bij e (hi t) ((hf t).mono (ball_subset_closedBall.trans b.room))
  have co := (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono b.room)
  obtain ⟨A, ha, hback⟩ := compact_inverse cg bg co
    (fun t => (plug_fixed e (hf t)).mono (region_subset e _ _))
  have he : (fun z : ℝ × L => A z.1 z.2) = G := funext fun z => ha z.1 z.2
  have ca : Continuous (fun z : ℝ × L => A z.1 z.2) := he.symm ▸ cg
  have ra : TimeC1 (𝓡 2) (fun z : ℝ × L => A z.1 z.2) := he.symm ▸ hg'
  refine ⟨⟨fun t => g.trans (A t), ca.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)),
    g.symm.continuous.comp hback, ?_, ?_, ?_, ?_⟩⟩
  · change TimeC1 (𝓡 2) (fun z : ℝ × L => A z.1 (g z.2))
    simpa only [add_zero] using ra.relabel 0 g.continuous
  · intro t ht
    ext x
    change A t (g x) = g x
    rw [ha]
    change plug e (fun y => P.F (phase n t, y)) (g x) = _
    simp only [P.start _ ht, id_eq]
    exact plug_id e _
  · intro t ht
    ext x
    change A t (g x) = h x
    rw [ha, hg]
    change plug e (fun y => P.F (phase n t, y)) (g x) = _
    simp only [P.finish _ ht]
    rfl
  · intro t x hx
    change A t (g x) = _
    rw [ha]
    exact plug_fixed e (hf t) _ hx

end

section

/-! Concatenate the surface motions. At each internal junction the two
descriptions agree on an open collar. At the limit, on any sufficiently
small neighborhood in the surface only finitely many motions matter. -/

variable {L : Type*} [TopologicalSpace L] [ChartedSpace Plane L] [IsManifold (𝓡 2) ∞ L]
    {D : L → OpenPartialHomeomorph L Plane} {k : L ≃ₜ L}

namespace LocalSeries

variable (S : LocalSeries D k) (F : ∀ n, Motion n (S.g n) (S.g (n+1)) (S.patch n).area)

private def run (t : ℝ) : L ≃ₜ L :=
  if ht : t < 3/4 then (F (stage_exists t ht).choose).op t else k

private lemma run_stage {t : ℝ} {n : ℕ} (h : t < mark (n+1)) (h' : n = 0 ∨ mark n ≤ t) :
    S.run F t = (F n).op t := by
  have ht : t < 3/4 := h.trans (mark_lt _)
  rw [run, dif_pos ht]
  obtain ⟨ha, hb⟩ := (stage_exists t ht).choose_spec
  have he : (stage_exists t ht).choose = n := by
    apply le_antisymm
    · rcases hb with hb|hb
      · exact hb.le.trans (Nat.zero_le _)
      · exact Nat.le_of_lt_succ (mark_mono.lt_iff_lt.mp (hb.trans_lt h))
    · rcases h' with hl|hl
      · exact hl.le.trans (Nat.zero_le _)
      · exact Nat.le_of_lt_succ (mark_mono.lt_iff_lt.mp (hl.trans_lt ha))
  rw [he]

private lemma run_local {t : ℝ} (ht : t < 3/4) :
    ∃ n, ∀ᶠ s in 𝓝 t, S.run F s = (F n).op s := by
  obtain ⟨n, hn, hn'⟩ := stage_exists t ht
  refine ⟨n, ?_⟩
  rcases hn' with hn'|hn'
  · filter_upwards [gt_mem_nhds hn] with s hs
    exact S.run_stage F hs (.inl hn')
  rcases hn'.eq_or_lt with h|h
  · subst t
    cases n with
    | zero =>
      filter_upwards [gt_mem_nhds hn] with s hs
      exact S.run_stage F hs (.inl rfl)
    | succ n =>
      have ha : 3/4 < phase n (mark (n+1)) := lt_of_lt_of_le (by norm_num) (phase_late le_rfl)
      have hb : phase (n+1) (mark (n+1)) < 1/4 :=
        lt_of_le_of_lt (phase_early le_rfl) (by norm_num)
      filter_upwards [gt_mem_nhds hn, lt_mem_nhds (mark_mono (Nat.lt_succ_self n)),
        (phase_cont n).continuousAt.preimage_mem_nhds (lt_mem_nhds ha),
        (phase_cont (n+1)).continuousAt.preimage_mem_nhds (gt_mem_nhds hb)] with s hs hl hu hv
      rcases lt_or_ge s (mark (n+1)) with h'|h'
      · rw [S.run_stage F h' (.inr (le_of_lt hl)), (F n).finish s (le_of_lt hu),
          (F (n+1)).start s (le_of_lt hv)]
      · exact S.run_stage F hs (.inr h')
  · filter_upwards [gt_mem_nhds hn, lt_mem_nhds h] with s hs hl
    exact S.run_stage F hs (.inr (le_of_lt hl))

private lemma run_tail {a : ℝ × L} (ha : 3/4 ≤ a.1) :
    ∀ᶠ z in 𝓝 a, S.run F z.1 z.2 = k z.2 := by
  obtain ⟨V, hV, N, hN⟩ := S.tail a.2
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (lt_mem_nhds ((mark_lt N).trans_le ha)), continuous_snd.continuousAt.preimage_mem_nhds hV]
    with z hz hy
  by_cases h : z.1 < 3/4
  · obtain ⟨n, hn, hn'⟩ := stage_exists z.1 h
    have hle := Nat.le_of_lt_succ (mark_mono.lt_iff_lt.mp (lt_trans hz hn))
    obtain ⟨he, hf⟩ := hN n hle z.2 hy
    rw [S.run_stage F hn hn', (F n).fixed z.1 z.2 (he.symm ▸ hf), he]
  · rw [run, dif_neg h]

private lemma run_inverse_tail {a : ℝ × L} (ha : 3/4 ≤ a.1) :
    ∀ᶠ z in 𝓝 a, (S.run F z.1).symm z.2 = k.symm z.2 := by
  have hc : Continuous (fun z : ℝ × L => (z.1, k.symm z.2)) :=
    continuous_fst.prodMk (k.symm.continuous.comp continuous_snd)
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (S.run_tail F (a := (a.1, k.symm a.2)) ha)] with z hz
  apply (S.run F z.1).injective
  rw [Homeomorph.apply_symm_apply]
  exact ((show S.run F z.1 (k.symm z.2) = _ from hz).trans (k.apply_symm_apply _)).symm

private lemma run_cont : Continuous (fun z : ℝ × L => S.run F z.1 z.2) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  rcases lt_or_ge a.1 (3/4) with ha|ha
  · obtain ⟨n, hn⟩ := S.run_local F ha
    apply (F n).cont.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hn] with z hz
    exact congrArg (fun e : L ≃ₜ L => e z.2) hz
  · exact (k.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq (S.run_tail F ha)

private lemma run_back : Continuous (fun z : ℝ × L => (S.run F z.1).symm z.2) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  rcases lt_or_ge a.1 (3/4) with ha|ha
  · obtain ⟨n, hn⟩ := S.run_local F ha
    apply (F n).back.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hn] with z hz
    exact congrArg (fun e : L ≃ₜ L => e.symm z.2) hz
  · exact (k.symm.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq
      (S.run_inverse_tail F ha)

private lemma run_reg : TimeC1 (𝓡 2) (fun z : ℝ × L => S.run F z.1 z.2) := by
  apply timeC1_local
  intro a
  rcases lt_or_ge a.1 (3/4) with ha|ha
  · obtain ⟨n, hn⟩ := S.run_local F ha
    refine ⟨_, (F n).reg, ?_⟩
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hn] with z hz
    exact congrArg (fun e : L ≃ₜ L => e z.2) hz
  · exact ⟨_, time_const k, S.run_tail F ha⟩

private def collar : Collar 1 k where
  K := S.run F
  cont := S.run_cont F
  back := S.run_back F
  left := by
    intro t ht x
    have h0 : t ≤ mark 0 := ht.trans_eq mark_zero.symm
    rw [S.run_stage F (h0.trans_lt (mark_mono (Nat.lt_succ_self 0))) (.inl rfl),
      (F 0).start t ((phase_early h0).trans (by norm_num))]
    exact S.start x
  right := by
    intro t ht x
    rw [run, dif_neg (not_lt.mpr ht)]
    rfl

end LocalSeries

end

section

/-! Exhaustion of the surface by compact sets. At stage n the
residual map is isotopic to the identity while fixing a neighborhood
of the nth compact set. The next block can thus avoid this set. -/

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [Nonempty X] [LocallyCompactSpace X] {D : X → OpenPartialHomeomorph X Plane}
    {k : X ≃ₜ X}

private lemma fragment_isotopy (ex : DiskIsotopy) (hD : ∀ x, x ∈ (D x).source)
    (hk : FromId k) : Nonempty (LocalSeries D k) := by
  let K := (CompactExhaustion.choice X).shiftr.shiftr
  let State := fun n : ℕ => {g : X ≃ₜ X // Stationary (interior (K (n+1))) (g * k⁻¹)}
  have init : Stationary (interior (K 1)) (1 * k⁻¹) := by
    rw [one_mul, show K 1 = ∅ from rfl, interior_empty]
    obtain ⟨P, ha, hb⟩ := Family.of_isotopy hk
    exact Stationary.inv ⟨P, ha, hb, fun _ _ hx => hx.elim⟩
  have next (n : ℕ) (s : State n) :
      ∃ v : X ≃ₜ X, Word D (K n) v ∧
        Stationary (interior (K (n+2))) ((v*s.val) * k⁻¹) := by
    obtain ⟨v, hv, ht⟩ := relative_word ex hD (K.isCompact n).isClosed isOpen_interior
      (K.subset_interior_succ n) (K.isCompact (n+2)) s.property
    exact ⟨v, hv, by rw [mul_assoc]; exact ht.mono interior_subset⟩
  let seq := Nat.rec (motive := State) ⟨1, init⟩
    (fun n s => ⟨(next n s).choose * s.val, (next n s).choose_spec.2⟩)
  let g := fun n => (seq n).val
  let v := fun n => (next n (seq n)).choose
  have hfix (n : ℕ) (y : X) (hy : k y ∈ K n) : g n y = k y := by
    obtain ⟨P, _, hp, hf⟩ := (seq n).property
    have h := hf 1 (K.subset_interior_succ n hy)
    rw [hp] at h
    change g n (k.symm (k y)) = k y at h
    rwa [k.symm_apply_apply] at h
  exact flatten K g v rfl (fun _ => rfl) hfix
    (fun n => Classical.choice ((next n (seq n)).choose_spec.1.block hD))

universe u

private theorem regularize_from_disks (loc : DiskIsotopy) :
    SurfaceStep.{u} := by
  intro L _ _ _ _ _ _ h hh
  let := ChartedSpace.locallyCompactSpace Plane L
  obtain ⟨S⟩ := fragment_isotopy (D := chartAt Plane) loc (mem_chart_source Plane) hh
  let F := fun n => Classical.choice
    (patch_motion (Sketch.fine_of_extension loc) (S.patch n) _ _ (S.step n) n)
  exact ⟨S.collar F, S.run_reg F⟩

end

section

open Metric

private lemma to_circle {c x : Plane} {R d : ℝ} (hr : d < R) (hd : 0 < d)
    (h : |dist x c - R| ≤ d) : ∃ y ∈ sphere c R, dist x y ≤ d := by
  have ht : 0 < dist x c := by linarith [(abs_le.mp h).1]
  have hR : 0 < R := hd.trans hr
  let a := R / dist x c
  have ha : 0 < a := div_pos hR ht
  have ha' : a * dist x c = R := div_mul_cancel₀ _ ht.ne'
  refine ⟨c + a • (x - c), ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le,
      ← dist_eq_norm, ha']
  · rw [dist_eq_norm, show x - (c + a • (x - c)) = (1-a) • (x-c) by module,
      norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    calc
      _ = |(1-a)*dist x c| := by rw [abs_mul, abs_of_nonneg dist_nonneg]
      _ = |dist x c - R| := by rw [sub_mul, one_mul, ha']
      _ ≤ d := h

private lemma circle_cover {c : Plane} {r : ℝ} (hr : 0 < r) {F V : Set Plane}
    (hf : IsClosed F) (hv : IsOpen V) (hsub : F ⊆ V) :
    ∃ (d : ℝ) (S : Finset Plane), 0 < d ∧ d < r/32 ∧
      (∀ y ∈ S, y ∈ sphere c (5*r/8)) ∧
      (∀ y ∈ S, ball y (4*d) ⊆ ball c (3*r/4) ∩ V) ∧
      ∀ x ∈ F, |dist x c - 5*r/8| ≤ d → ∃ y ∈ S, x ∈ ball y (2*d) := by
  let K := closedBall c r ∩ F
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right hf
  obtain ⟨ε,hε,hc⟩ := hk.exists_thickening_subset_open hv (fun _ hx => hsub hx.2)
  let d := min (ε/6) (r/64)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hd1 : d ≤ ε/6 := min_le_left _ _
  have hd2 : d ≤ r/64 := min_le_right _ _
  let L := K ∩ {x | |dist x c - 5*r/8| ≤ d}
  have hl : IsCompact L := hk.inter_right (isClosed_le (by fun_prop) continuous_const)
  let T := sphere c (5*r/8) ∩ {y | ∃ x ∈ K, dist x y ≤ d}
  have hcov : L ⊆ ⋃ y ∈ T, ball y (2*d) := by
    rintro x ⟨hx,he⟩
    obtain ⟨y,hy,hxy⟩ := to_circle (by linarith : d < 5*r/8) hd he
    exact mem_iUnion₂.mpr ⟨y,⟨hy,x,hx,hxy⟩, mem_ball.mpr (by linarith)⟩
  obtain ⟨S,hs,hfin,hsu⟩ := hl.elim_finite_subcover_image
    (c := fun y => ball y (2*d)) (fun _ _ => isOpen_ball) hcov
  have ht (y) (hy : y ∈ hfin.toFinset) : y ∈ T := hs (hfin.mem_toFinset.mp hy)
  refine ⟨d,hfin.toFinset,hd,by linarith,fun y hy => (ht y hy).1,?_,?_⟩
  · intro y hy z hz
    obtain ⟨h1,x,hx,hxy⟩ := ht y hy
    have hzc := dist_triangle z y c
    have hzx := dist_triangle_right z x y
    constructor
    · exact mem_ball.mpr (by linarith [mem_ball.mp hz, mem_sphere.mp h1])
    · exact hc (mem_thickening_iff.mpr ⟨x,hx,by linarith [mem_ball.mp hz]⟩)
  · intro x hx h
    have hxc : x ∈ closedBall c r := mem_closedBall.mpr (by linarith [(abs_le.mp h).2])
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hsu ⟨⟨hxc,hx⟩,h⟩)
    exact ⟨y,hfin.mem_toFinset.mpr hy,hxy⟩

end

section

/-! A continuous map of the plane that is the identity off a bounded
disk is onto. A missed point would give a contraction of the circle.
Use the same covering lift that was used to normalize the flow. -/

open Metric
namespace RingFill

private lemma circle_obstruction (F : ℝ × Circle → Circle) (hc : Continuous F)
    (z : Circle) (h0 : ∀ x, F (0,x) = z) (h1 : ∀ x, F (1,x) = x) : False := by
  obtain ⟨u,cu,_,hu⟩ := angle_lift (fun a => F a / z) (by simp only [div_eq_mul_inv]; exact hc.mul continuous_const) (by
    intro x
    rw [h0, div_self'])
  let f := fun t : ℝ => u (1,Circle.exp t) - t
  have cf : Continuous f := (cu.comp (continuous_const.prodMk Circle.exp.continuous)).sub continuous_id
  have he (t) : Circle.exp (f t) = z⁻¹ := by
    unfold f
    rw [Circle.exp_sub, hu, h1]
    simp [div_eq_mul_inv, mul_comm]
  have hp : Circle.exp (2*π) = 1 := by
    have h := Period.exp_one (d := 2*π) (.inl rfl) 1
    simpa only [one_mul] using h.mpr ⟨1,by simp⟩
  have hh := Circle.isCoveringMap_exp.const_of_comp cf
    (by intro s t; exact (he _).trans (he _).symm) (2*π) 0
  simp only [f,hp,Circle.exp_zero,sub_zero] at hh
  linarith [Real.pi_pos]

private lemma plane_onto {f : Plane → Plane} (hc : Continuous f) {c : Plane} {r : ℝ}
    (ho : FixOff (ball c r) f) : Surjective f := by
  intro y
  by_contra! hn
  let e := Complex.orthonormalBasisOneI.repr
  let H := fun x => e.symm (f x - y)
  have ch : Continuous H := e.symm.continuous.comp (hc.sub continuous_const)
  have hne (x) : H x ≠ 0 := by
    intro h
    exact hn x (sub_eq_zero.mp (e.symm.injective (h.trans (map_zero e.symm).symm)))
  let v : Plane → Circle := fun x => ⟨‖H x‖⁻¹ • H x, by
    change ‖H x‖⁻¹ • H x ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))]⟩
  have cv : Continuous v :=
    (((ch.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hne x))).smul ch)).subtype_mk _
  let R := |r| + dist y c + 1
  have hp : 0 < R := by unfold R; positivity
  let q := fun a : ℝ × Circle => y + (R*a.1) • e a.2.val
  have cq : Continuous q := by unfold q; fun_prop
  refine circle_obstruction (v ∘ q) (cv.comp cq) (v y) (by intro x; simp [q]) ?_
  intro x
  have he : dist (y + R • e x.val) y = R := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, e.norm_map, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hp.le]
  have hx : y + R • e x.val ∉ ball c r := by
    intro h
    have hl := dist_triangle_right (y + R • e x.val) y c
    have hh := mem_ball.mp h
    linarith [show R = |r| + dist y c + 1 from rfl, le_abs_self r]
  have hh : H (q (1,x)) = R • x.val := by
    change e.symm (f (y + (R*1) • e x.val) - y) = _
    rw [mul_one, ho _ hx, add_sub_cancel_left, map_smul, e.symm_apply_apply]
  apply Subtype.ext
  change ‖H (q (1,x))‖⁻¹ • H (q (1,x)) = x.val
  rw [hh, norm_smul, Real.norm_of_nonneg hp.le, Circle.norm_coe, mul_one, inv_smul_smul₀ hp.ne']

end RingFill

end

section

/-! An injective interpolation on a closed annulus suffices.
Intermediate values on radial segments keep the middle piece from
crossing either of its prescribed boundary curves. -/

open Metric
namespace RingFill

private def band (c : Plane) (s u : ℝ) := {x | s ≤ dist x c ∧ dist x c ≤ u}

private lemma band_compact (c : Plane) (s u : ℝ) : IsCompact (band c s u) :=
  (isCompact_closedBall c u).inter_left (isClosed_le (continuous_const (y := s)) (continuous_id.dist (continuous_const (y := c))))

variable {c : Plane} {s u : ℝ} {x : Plane}

private lemma radial_path (hs : 0 < s) (hx : x ∈ band c s u) :
    ∃ p : ℝ → Plane, Continuous p ∧ p (dist x c) = x ∧
      ∀ t ∈ Icc s u, dist (p t) c = t := by
  have hd : 0 < dist x c := hs.trans_le hx.1
  refine ⟨fun t => c + (t / dist x c) • (x-c), by fun_prop, ?_, ?_⟩
  · simp [hd.ne']
  · intro t ht
    have ht' := hs.trans_le ht.1
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']

private lemma ring_order (hs : 0 < s) (hsu : s < u) {q : Plane → ℝ}
    (hq : ContinuousOn q (band c s u)) (hl : ∀ y ∈ sphere c s, q y < u)
    (he : ∀ y ∈ band c s u, q y = u → dist y c = u)
    (hx : x ∈ band c s u) (hx' : dist x c < u) : q x < u := by
  obtain ⟨p,hp,px,h⟩ := radial_path hs hx
  have hm : MapsTo p (Icc s u) (band c s u) := by
    intro t ht
    change s ≤ dist (p t) c ∧ dist (p t) c ≤ u
    rwa [h t ht]
  have sub : Icc s (dist x c) ⊆ Icc s u := Icc_subset_Icc le_rfl hx'.le
  have h0 : q (p s) < u := hl _ (mem_sphere.mpr (h s ⟨le_rfl, hsu.le⟩))
  by_contra! h1
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hx.1
    ((hq.comp hp.continuousOn hm).mono sub)
    (show u ∈ Icc (q (p s)) (q (p (dist x c))) from ⟨h0.le, by rwa [px]⟩)
  have e := (h t (sub ht)).symm.trans (he _ (hm (sub ht)) ht')
  exact (ht.2.trans_lt hx').ne e

private lemma ring_order' (hs : 0 < s) (hsu : s < u) {q : Plane → ℝ}
    (hq : ContinuousOn q (band c s u)) (hl : ∀ y ∈ sphere c u, s < q y)
    (he : ∀ y ∈ band c s u, q y = s → dist y c = s)
    (hx : x ∈ band c s u) (hx' : s < dist x c) : s < q x := by
  obtain ⟨p,hp,px,h⟩ := radial_path hs hx
  have hm : MapsTo p (Icc s u) (band c s u) := by
    intro t ht
    change s ≤ dist (p t) c ∧ dist (p t) c ≤ u
    rwa [h t ht]
  have sub : Icc (dist x c) u ⊆ Icc s u := Icc_subset_Icc hx'.le le_rfl
  have h0 : s < q (p u) := hl _ (mem_sphere.mpr (h u ⟨hsu.le,le_rfl⟩))
  by_contra! h1
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hx.2
    ((hq.comp hp.continuousOn hm).mono sub)
    (show s ∈ Icc (q (p (dist x c))) (q (p u)) from ⟨by rwa [px],h0.le⟩)
  have e := (h t (sub ht)).symm.trans (he _ (hm (sub ht)) ht')
  exact (hx'.trans_le ht.1).ne e.symm

end RingFill

end

section

open Metric
namespace RingFill

private def glue (c : Plane) (s u : ℝ) (p : OpenPartialHomeomorph Plane Plane)
    (q : Plane → Plane) (x : Plane) : Plane :=
  if dist x c ≤ s then p x else if dist x c ≤ u then q x else x

private structure Good (c : Plane) (s u : ℝ) (p : OpenPartialHomeomorph Plane Plane)
    (q : Plane → Plane) : Prop where
  hs : 0 < s
  hu : s < u
  src : closedBall c s ⊆ p.source
  core : MapsTo p (closedBall c s) (ball c u)
  trg : MapsTo q (band c s u) p.target
  cont : ContinuousOn q (band c s u)
  inj : InjOn q (band c s u)
  inner : EqOn q p (sphere c s)
  outer : EqOn q id (sphere c u)

variable {c : Plane} {s u : ℝ} {p : OpenPartialHomeomorph Plane Plane} {q : Plane → Plane}

private lemma core_apply {x : Plane} (hx : dist x c ≤ s) : glue c s u p q x = p x :=
  if_pos hx

private lemma Good.middle (h : Good c s u p q) {x : Plane} (hx : x ∈ band c s u) :
    glue c s u p q x = q x := by
  by_cases he : dist x c ≤ s
  · exact (core_apply he).trans (h.inner (mem_sphere.mpr (he.antisymm hx.1))).symm
  simp only [glue,if_neg he,if_pos hx.2]

private lemma Good.fixed (h : Good c s u p q) : FixOff (ball c u) (glue c s u p q) := by
  intro x hx
  have hu := le_of_not_gt (mt mem_ball.mpr hx)
  rcases hu.eq_or_lt with he|he
  · exact (h.middle ⟨h.hu.le.trans hu,he.ge⟩).trans (h.outer (mem_sphere.mpr he.symm))
  simp only [glue,if_neg (h.hu.trans he).not_ge,if_neg he.not_ge]

private lemma Good.outside (h : Good c s u p q) {x : Plane} (hx : x ∈ band c s u) (hx' : s < dist x c) :
    s < dist (p.symm (q x)) c := by
  refine ring_order' (q := fun y => dist (p.symm (q y)) c) h.hs h.hu
    ((continuous_id.dist continuous_const).comp_continuousOn (p.continuousOn_symm.comp h.cont h.trg)) ?_ ?_ hx hx'
  · intro y hy
    have hb : y ∈ band c s u := ⟨h.hu.le.trans (mem_sphere.mp hy).ge,(mem_sphere.mp hy).le⟩
    by_contra! he
    have hm := mem_ball.mp (h.core (mem_closedBall.mpr he))
    rw [p.right_inv (h.trg hb),h.outer hy,id_eq,mem_sphere.mp hy] at hm
    exact (lt_irrefl u) hm
  intro y hy he
  have hb : p.symm (q y) ∈ band c s u := ⟨he.ge,he.le.trans h.hu.le⟩
  have he' := h.inj hb hy ((h.inner (mem_sphere.mpr he)).trans (p.right_inv (h.trg hy)))
  rwa [he'] at he

private lemma Good.inside (h : Good c s u p q) {x : Plane} (hx : x ∈ band c s u) (hx' : dist x c < u) :
    dist (q x) c < u := by
  refine ring_order (q := fun y => dist (q y) c) h.hs h.hu
    ((continuous_id.dist continuous_const).comp_continuousOn h.cont) ?_ ?_ hx hx'
  · intro y hy
    rw [h.inner hy]
    exact mem_ball.mp (h.core (mem_closedBall.mpr (mem_sphere.mp hy).le))
  intro y hy he
  have hb : q y ∈ band c s u := ⟨h.hu.le.trans he.ge,he.le⟩
  have he' : q y = y := h.inj hb hy (h.outer (mem_sphere.mpr he))
  rw [← he',he]

private lemma Good.maps (h : Good c s u p q) : MapsTo (glue c s u p q) (ball c u) (ball c u) := by
  intro x hx
  by_cases hi : dist x c ≤ s
  · rw [core_apply hi]
    exact h.core (mem_closedBall.mpr hi)
  have hb : x ∈ band c s u := ⟨(lt_of_not_ge hi).le,(mem_ball.mp hx).le⟩
  rw [h.middle hb]
  exact mem_ball.mpr (h.inside hb (mem_ball.mp hx))

private lemma Good.one_to_one (h : Good c s u p q) : Injective (glue c s u p q) := by
  intro x y e
  wlog hxy : dist x c ≤ dist y c generalizing x y
  · exact (this e.symm (le_of_not_ge hxy)).symm
  by_cases hy : y ∈ ball c u
  · have hx := hxy.trans (mem_ball.mp hy).le
    by_cases hys : dist y c ≤ s
    · rw [core_apply (hxy.trans hys), core_apply hys] at e
      exact p.injOn (h.src (mem_closedBall.mpr (hxy.trans hys))) (h.src (mem_closedBall.mpr hys)) e
    have hb : y ∈ band c s u := ⟨(lt_of_not_ge hys).le,(mem_ball.mp hy).le⟩
    rw [h.middle hb] at e
    by_cases hxs : dist x c ≤ s
    · rw [core_apply hxs] at e
      have ho := h.outside hb (lt_of_not_ge hys)
      rw [← e,p.left_inv (h.src (mem_closedBall.mpr hxs))] at ho
      exact (ho.not_ge hxs).elim
    have ha : x ∈ band c s u := ⟨(lt_of_not_ge hxs).le,hx⟩
    rw [h.middle ha] at e
    exact h.inj ha hb e
  rw [h.fixed y hy] at e
  by_cases hx : x ∈ ball c u
  · exact (hy (e ▸ h.maps hx)).elim
  exact (h.fixed x hx).symm.trans e

end RingFill

end

section

open Metric
namespace RingFill

private lemma uniform_range {a : ℝ} {J : Set ℝ} (hj : J ∈ 𝓝 a)
    {F : ℝ × Plane → Plane} {K V : Set Plane} (hk : IsCompact K) (hv : IsOpen V)
    (hc : ContinuousOn F (J ×ˢ K)) (ha : MapsTo (fun x => F (a,x)) K V) :
    ∀ᶠ t in 𝓝 a, MapsTo (fun x => F (t,x)) K V := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hj
  have cc := hc.mono (prod_mono hsub (Subset.refl K))
  have hb := cc.preimage_isClosed_of_isClosed (isClosed_closedBall.prod hk.isClosed) hv.isClosed_compl
  have hh : {a} ×ˢ K ⊆ ((closedBall a ε ×ˢ K) ∩ F ⁻¹' Vᶜ)ᶜ := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩ he
    obtain rfl : t = a := ht
    exact he.2 (ha hx)
  obtain ⟨U,W,ho,_,hu,hw,he⟩ := generalized_tube_lemma isCompact_singleton hk hb.isOpen_compl hh
  filter_upwards [ho.mem_nhds (hu (mem_singleton a)), closedBall_mem_nhds a hε] with t ht ht'
  intro x hx
  by_contra hn
  exact @he (t,x) ⟨ht,hw hx⟩ ⟨⟨ht',hx⟩,hn⟩

private lemma clamp {a : ℝ} {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 a, P t) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ t, P (σ t)) ∧ ∀ᶠ t in 𝓝 a, σ t = t := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp h
  let σ := fun t => max (a-ε) (min (a+ε) t)
  refine ⟨σ,by unfold σ; fun_prop,fun t => hsub (mem_closedBall.mpr ?_),?_⟩
  · rw [Real.dist_eq,abs_le]
    have hu : σ t ≤ a+ε := max_le (by linarith) (min_le_left _ _)
    have hl : a-ε ≤ σ t := le_max_left _ _
    constructor <;> linarith
  · filter_upwards [closedBall_mem_nhds a hε] with t ht
    rw [mem_closedBall,Real.dist_eq,abs_le] at ht
    unfold σ
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma continuous_glue {c : Plane} {s u : ℝ} {p : ℝ → OpenPartialHomeomorph Plane Plane}
    {q : ℝ × Plane → Plane} (hp : ContinuousOn (fun z : ℝ × Plane => p z.1 z.2)
      (univ ×ˢ closedBall c s)) (hq : ContinuousOn q (univ ×ˢ band c s u))
    (hg : ∀ t, Good c s u (p t) (fun x => q (t,x))) :
    Continuous (fun z : ℝ × Plane => glue c s u (p z.1) (fun x => q (z.1,x)) z.2) := by
  let F := fun z : ℝ × Plane => glue c s u (p z.1) (fun x => q (z.1,x)) z.2
  have hd : Continuous (fun z : ℝ × Plane => dist z.2 c) := continuous_snd.dist continuous_const
  have ci : ContinuousOn F (univ ×ˢ closedBall c s) :=
    hp.congr (fun _ hx => core_apply (mem_closedBall.mp hx.2))
  have cm : ContinuousOn F (univ ×ˢ band c s u) :=
    hq.congr (fun z hz => (hg z.1).middle hz.2)
  have co : ContinuousOn F {z | u ≤ dist z.2 c} :=
    continuous_snd.continuousOn.congr (fun z hz => (hg z.1).fixed _ (mt mem_ball.mp (not_lt.mpr hz)))
  have hi : IsClosed ((univ : Set ℝ) ×ˢ closedBall c s) := isClosed_univ.prod isClosed_closedBall
  have hm : IsClosed ((univ : Set ℝ) ×ˢ band c s u) := isClosed_univ.prod (band_compact c s u).isClosed
  rw [← continuousOn_univ]
  refine ((ci.union_of_isClosed cm hi hm).union_of_isClosed co (hi.union hm)
    (isClosed_le continuous_const hd)).mono ?_
  intro z _
  rcases le_total (dist z.2 c) s with h|h
  · exact .inl (.inl ⟨mem_univ _, mem_closedBall.mpr h⟩)
  rcases le_total (dist z.2 c) u with k|k
  · exact .inl (.inr ⟨mem_univ _,h,k⟩)
  exact .inr k

end RingFill

end

section

open Metric
namespace RingFill

private lemma bridge {c : Plane} {s u r a : ℝ} {I J : Set ℝ}
    (hs : 0 < s) (hu : s < u) (hr : u < r) (hi : I ∈ 𝓝 a) (hj : J ∈ 𝓝 a)
    (p : ℝ → OpenPartialHomeomorph Plane Plane) (q : ℝ × Plane → Plane)
    (hp : ∀ t ∈ I, closedBall c r ⊆ (p t).source ∩ (p t).target)
    (cp : ContinuousOn (fun z : ℝ × Plane => p z.1 z.2) (I ×ˢ closedBall c r))
    (pa : ∀ x ∈ closedBall c r, p a x = x)
    (cq : ContinuousOn q (J ×ˢ band c s u))
    (qa : ∀ x ∈ band c s u, q (a,x) = x)
    (hq : ∀ t ∈ J, InjOn (fun x => q (t,x)) (band c s u) ∧
      EqOn (fun x => q (t,x)) (p t) (sphere c s) ∧ EqOn (fun x => q (t,x)) id (sphere c u)) :
    ∃ B : ℝ → Plane ≃ₜ Plane, Continuous (fun z : ℝ × Plane => B z.1 z.2) ∧ B a = 1 ∧
      (∀ t, FixOff (ball c u) (B t)) ∧ ∀ᶠ t in 𝓝 a, ∀ x, B t x = glue c s u (p t) (fun y => q (t,y)) x := by
  have sub : closedBall c s ⊆ closedBall c r := closedBall_subset_closedBall (hu.trans hr).le
  have pe := uniform_range hi (isCompact_closedBall c s) (show IsOpen (ball c u) from isOpen_ball)
    (cp.mono (prod_mono (Subset.refl I) sub)) (by
      intro x hx
      change p a x ∈ ball c u
      rw [pa x (sub hx)]
      exact closedBall_subset_ball hu hx)
  have qe := uniform_range hj (band_compact c s u) (show IsOpen (ball c r) from isOpen_ball) cq (by
    intro x hx
    change q (a,x) ∈ ball c r
    rw [qa x hx]
    exact mem_ball.mpr (hx.2.trans_lt hr))
  have ready : ∀ᶠ t in 𝓝 a, t ∈ I ∧ t ∈ J ∧ Good c s u (p t) (fun x => q (t,x)) := by
    filter_upwards [hi,hj,pe,qe] with t ti tj ht ht'
    exact ⟨ti,tj,hs,hu,fun _ hx => (hp t ti (sub hx)).1, ht,
      fun _ hx => (hp t ti (ball_subset_closedBall (ht' hx))).2,
      cq.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨tj,hx⟩),
      (hq t tj).1,(hq t tj).2.1,(hq t tj).2.2⟩
  obtain ⟨σ,cs,sg,se⟩ := clamp ready
  let F := fun z : ℝ × Plane => glue c s u (p (σ z.1)) (fun x => q (σ z.1,x)) z.2
  have cm : Continuous (fun z : ℝ × Plane => (σ z.1,z.2)) :=
    (cs.comp continuous_fst).prodMk continuous_snd
  have cf : Continuous F := continuous_glue (p := fun t => p (σ t))
    (q := fun z => q (σ z.1,z.2))
    (cp.comp cm.continuousOn (fun z hz => ⟨(sg z.1).1,sub hz.2⟩))
    (cq.comp cm.continuousOn (fun z hz => ⟨(sg z.1).2.1,hz.2⟩)) (fun t => (sg t).2.2)
  have fo (t) : FixOff (ball c u) (fun x => F (t,x)) := (sg t).2.2.fixed
  have fb (t) : Bijective (fun x => F (t,x)) :=
    ⟨(sg t).2.2.one_to_one, plane_onto (cf.comp (continuous_const.prodMk continuous_id)) (fo t)⟩
  obtain ⟨B,he,_⟩ := compact_inverse cf fb (isCompact_closedBall c u)
    (fun t => (fo t).mono ball_subset_closedBall)
  have hb : (fun z : ℝ × Plane => B z.1 z.2) = F := funext (fun z => he z.1 z.2)
  have be : ∀ᶠ t in 𝓝 a, ∀ x, B t x = glue c s u (p t) (fun y => q (t,y)) x := by
    filter_upwards [se] with t ht
    intro x
    rw [he]
    unfold F
    rw [ht]
  refine ⟨B, hb.symm ▸ cf, ?_, fun t x hx => (he t x).trans (fo t x hx),be⟩
  apply Homeomorph.ext
  intro x
  rw [be.self_of_nhds x]
  change glue c s u (p a) (fun y => q (a,y)) x = x
  unfold glue
  split_ifs with h k
  · exact pa x (sub (mem_closedBall.mpr h))
  · exact qa x ⟨(lt_of_not_ge h).le,k⟩
  rfl

end RingFill

end

end Turn41610

namespace OMA.R_mo_41610_c2_R1

open Metric

/-!
## The remaining planar topology

Both statements below follow informally from the deformation theorem
of Edwards and Kirby, Annals of Mathematics 93 (1971), Theorem 5.1.
See also Yagasaki, arXiv 1203.4028, Theorem 2.1. Here is the application,
so that the precise gap between the mathematical and formal arguments
is explicit.

Write s and u for the radii of the inner and outer circles. In the
notation of the deformation theorem, take the manifold to be the
plane, U the closed disk of radius r and C the circle of radius u.
Take K to be a closed annular neighborhood of C strictly between radii
s and r. Restrict the input maps to U. They are embeddings, and joint
continuity on the product with the compact disk gives continuity of
this path in the compact-open topology. The path passes through the
inclusion and hence lies in the deformation neighborhood for all
parameters sufficiently close to a.

The endpoint of the deformation gives embeddings equal to the identity
on C, unchanged off K, and still equal to the inclusion at parameter a.
Restrict them to the closed annulus of radii s and u to get Q. In the
second application choose the closed set D to be the finite union of
the protected closed disks of radius 2d and its closed neighborhood to
be the union with radii enlarged to 3d. The input fixes this neighborhood
near a, so the relative clause keeps D fixed. The construction above
proves that no control of the images or of the inverses of Q needs to
be included in either hypothesis.
-/

/-- Annular interpolation for a path of local homeomorphisms of the
plane. Only the two boundary values are prescribed. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  ∀ (c : E) (r : ℝ), 0 < r → ∀ (a : ℝ) (I : Set ℝ), IsOpen I → a ∈ I →
    ∀ P : ℝ → OpenPartialHomeomorph E E,
      (∀ t ∈ I, closedBall c r ⊆ (P t).source ∩ (P t).target) →
      ContinuousOn (fun z : ℝ × E => P z.1 z.2) (I ×ˢ closedBall c r) →
      ContinuousOn (fun z : ℝ × E => (P z.1).symm z.2) (I ×ˢ closedBall c r) →
      (∀ x ∈ closedBall c r, P a x = x) →
      let s := 3*r/4
      let u := 7*r/8
      let A := {x : E | s ≤ dist x c ∧ dist x c ≤ u}
      ∃ J ∈ 𝓝 a, ∃ Q : ℝ × E → E, ContinuousOn Q (J ×ˢ A) ∧
        (∀ x ∈ A, Q (a,x) = x) ∧
        ∀ t ∈ J, InjOn (fun x => Q (t,x)) A ∧
          EqOn (fun x => Q (t,x)) (P t) (sphere c s) ∧ EqOn (fun x => Q (t,x)) id (sphere c u)

/-- Interpolation on a thin annulus for a path of global homeomorphisms.
Keep finitely many round patches fixed along the middle circle. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  ∀ (c : E) (r d : ℝ), 0 < d → d < r/32 →
    ∀ S : Finset E, (∀ y ∈ S, y ∈ sphere c (5*r/8)) →
    ∀ (a : ℝ) (P : ℝ → E ≃ₜ E), Continuous (fun z : ℝ × E => P z.1 z.2) → P a = 1 →
      (∀ t, EqOn (P t) id (ball c r)ᶜ) →
      (∀ᶠ t in 𝓝 a, ∀ y ∈ S, EqOn (P t) id (ball y (4*d))) →
      let s := 5*r/8-d
      let u := 5*r/8+d
      let A := {x : E | s ≤ dist x c ∧ dist x c ≤ u}
      ∃ J ∈ 𝓝 a, ∃ Q : ℝ × E → E, ContinuousOn Q (J ×ˢ A) ∧
        (∀ x ∈ A, Q (a,x) = x) ∧
        ∀ t ∈ J, InjOn (fun x => Q (t,x)) A ∧
          EqOn (fun x => Q (t,x)) (P t) (sphere c s) ∧ EqOn (fun x => Q (t,x)) id (sphere c u) ∧
          ∀ y ∈ S, EqOn (fun x => Q (t,x)) id (A ∩ ball y (2*d))

section

open Turn41610 Turn41610.RingFill

private lemma extend_path (h : H1) :
  ∀ (c : Plane) (r : ℝ), 0 < r → ∀ (a : ℝ) (I : Set ℝ), IsOpen I → a ∈ I →
    ∀ P : ℝ → OpenPartialHomeomorph Plane Plane,
      (∀ t ∈ I, closedBall c r ⊆ (P t).source ∩ (P t).target) →
      ContinuousOn (fun z : ℝ × Plane => P z.1 z.2) (I ×ˢ closedBall c r) →
      ContinuousOn (fun z : ℝ × Plane => (P z.1).symm z.2) (I ×ˢ closedBall c r) →
      (∀ x ∈ closedBall c r, P a x = x) →
      ∃ B : ℝ → Plane ≃ₜ Plane, Continuous (fun z : ℝ × Plane => B z.1 z.2) ∧ B a = 1 ∧
        (∀ t, EqOn (B t) id (ball c r)ᶜ) ∧
        ∀ᶠ t in 𝓝 a, EqOn (B t) (P t) (ball c (3*r/4)) := by
  intro c r hr a I hi ha P hp cp ci pa
  obtain ⟨J,hj,Q,cq,qa,hq⟩ := h c r hr a I hi ha P hp cp ci pa
  obtain ⟨B,cb,ba,bo,be⟩ := bridge (c := c) (s := 3*r/4) (u := 7*r/8) (r := r)
    (by linarith) (by linarith) (by linarith) (hi.mem_nhds ha) hj P Q hp cp pa cq qa hq
  refine ⟨B,cb,ba,fun t x hx => bo t x (fun he => hx (ball_subset_ball (by linarith : 7*r/8 ≤ r) he)),?_⟩
  filter_upwards [be] with t ht
  intro x hx
  exact (ht x).trans (core_apply (mem_ball.mp hx).le)

private lemma cut_path (h : H2) :
  ∀ (c : Plane) (r d : ℝ), 0 < d → d < r/32 →
    ∀ S : Finset Plane, (∀ y ∈ S, y ∈ sphere c (5*r/8)) →
    ∀ (a : ℝ) (P : ℝ → Plane ≃ₜ Plane), Continuous (fun z : ℝ × Plane => P z.1 z.2) → P a = 1 →
      (∀ t, EqOn (P t) id (ball c r)ᶜ) →
      (∀ᶠ t in 𝓝 a, ∀ y ∈ S, EqOn (P t) id (ball y (4*d))) →
      ∃ B : ℝ → Plane ≃ₜ Plane, Continuous (fun z : ℝ × Plane => B z.1 z.2) ∧ B a = 1 ∧
        (∀ t, EqOn (B t) id (ball c (5*r/8+d))ᶜ) ∧
        ∀ᶠ t in 𝓝 a, EqOn (B t) (P t) (ball c (5*r/8-d)) ∧
          ∀ y ∈ S, EqOn (B t) id (ball y (2*d)) := by
  intro c r d hd hdr S hs a P cp pa po pe
  obtain ⟨J,hj,Q,cq,qa,hq⟩ := h c r d hd hdr S hs a P cp pa po pe
  obtain ⟨B,cb,ba,bo,be⟩ := bridge (c := c) (s := 5*r/8-d) (u := 5*r/8+d) (r := r)
    (by linarith) (by linarith) (by linarith) univ_mem hj
    (fun t => (P t).toOpenPartialHomeomorph) Q (fun _ _ _ _ => ⟨mem_univ _,mem_univ _⟩)
    cp.continuousOn (by intro x _; rw [pa]; rfl) cq qa
    (fun t ht => ⟨(hq t ht).1,(hq t ht).2.1,(hq t ht).2.2.1⟩)
  refine ⟨B,cb,ba,fun t _ hx => bo t _ hx,?_⟩
  filter_upwards [be,pe,hj] with t ht hfix tj
  constructor
  · intro x hx
    exact (ht x).trans (core_apply (mem_ball.mp hx).le)
  intro y hy x hx
  rw [ht x]
  unfold glue
  split_ifs with hi ho
  · exact hfix y hy (ball_subset_ball (by linarith : 2*d ≤ 4*d) hx)
  · exact (hq t tj).2.2.2 y hy ⟨⟨(lt_of_not_ge hi).le,ho⟩,hx⟩
  rfl

private lemma local_extension (h1 : H1) (h2 : H2) : Turn41610.DiskIsotopy := by
  intro c r hr F V hf hv hsub a I hi ha G gd cg ci g0 gf
  obtain ⟨P,cp,pa,po,pe⟩ := extend_path h1 c r hr a I hi ha G gd cg ci g0
  obtain ⟨d,S,hd,hdr,hs,ho,hcover⟩ := Turn41610.circle_cover (c := c) hr hf hv hsub
  have hp : ∀ᶠ t in 𝓝 a, EqOn (P t) id (ball c (3*r/4) ∩ V) := by
    filter_upwards [pe, hi.mem_nhds ha] with t he ht
    intro x hx
    exact (he hx.1).trans (gf t ht ⟨ball_subset_ball (by linarith : 3*r/4 ≤ r) hx.1, hx.2⟩)
  obtain ⟨B,cb,ba,bo,be⟩ := cut_path h2 c r d hd hdr S hs a P cp pa po
    (hp.mono (fun _ h y hy => h.mono (ho y hy)))
  refine ⟨B,cb,ba,fun t x hx => bo t (fun h => hx (ball_subset_ball
    (by linarith : 5*r/8+d ≤ r) h)),?_⟩
  filter_upwards [pe,be,hp] with t he ht hfix
  constructor
  · intro x hx
    exact (ht.1 (ball_subset_ball (by linarith : r/2 ≤ 5*r/8-d) hx)).trans
      (he (ball_subset_ball (by linarith : r/2 ≤ 3*r/4) hx))
  · intro x hx
    by_cases h : x ∈ ball c (5*r/8-d)
    · exact (ht.1 h).trans (hfix ⟨ball_subset_ball (by linarith : 5*r/8-d ≤ 3*r/4) h, hsub hx⟩)
    by_cases h' : x ∈ ball c (5*r/8+d)
    · obtain ⟨y,hy,hxy⟩ := hcover x hx (abs_le.mpr (by
        have hh := le_of_not_gt (mt mem_ball.mpr h)
        constructor <;> linarith [mem_ball.mp h']))
      exact ht.2 y hy hxy
    exact bo t h'

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_41610_c2.main := by
  intro h1 h2
  apply Turn41610.from_surface
  exact Turn41610.regularize_from_disks (local_extension h1 h2)

end OMA.R_mo_41610_c2_R1

end -- close implicit anonymous EOF section frame
end -- mo-41610-c2.R1.lean

section -- mo-41610-c2.R1.H1.lean (imports removed; solution renamed; no namespace wrapper)
-- Credit: @Qwert-ly

open Function Set Metric Filter
open scoped Topology Real
noncomputable section
namespace Strip41610

/-!
Use the exponential map to turn a small annular restriction of the
given path into a uniformly small perturbation of a strip in the plane.
We extend this perturbation with bounded displacement. For the right end
of the strip, conjugate a tapered translation by the perturbation, then
postcompose with a fixed shift that restores the full translation at
infinity. At the identity parameter these two shifts add up to exactly
one on the end. Iterate this operation on overlapping strips. Reflect
the construction for the left end.

Radially compactifying this bounded displacement gives an embedding
fixed on the unit circle. The compactification and its inverse are
unchanged on the half disk. Transport the result through an injective
exponential chart chosen to put the given inner disk inside this part.
-/

private def slab (b : ℝ) := {z : ℂ | |z.re| ≤ b}

private structure Chart (J : Set ℝ) (a : ℝ) (f g : ℝ × ℂ → ℂ) : Prop where
  mem : a ∈ J
  cf : ContinuousOn f (J ×ˢ slab 10)
  cg : ContinuousOn g (J ×ˢ slab 10)
  small : ∀ t ∈ J, ∀ z ∈ slab 10, ‖f (t,z) - z‖ ≤ 1/20
  back : ∀ t ∈ J, ∀ z ∈ slab 10, ‖g (t,z) - z‖ ≤ 1/20
  fg : ∀ t ∈ J, ∀ z ∈ slab 9, f (t,g (t,z)) = z
  gf : ∀ t ∈ J, ∀ z ∈ slab 9, g (t,f (t,z)) = z
  base : ∀ z ∈ slab 10, f (a,z) = z

private def w (x : ℝ) := max 0 (min 1 (min (x-1) ((7-x)/2)))
private def d (x : ℝ) := max 0 (min 1 (x-6))
private def shift (l : ℝ → ℝ) (z : ℂ) := z + (l z.re : ℂ)

private lemma wc (x : ℝ) : 0 ≤ w x ∧ w x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left ..)⟩

private lemma dc (x : ℝ) : 0 ≤ d x ∧ d x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left ..)⟩

private lemma full (x : ℝ) (h : 2 ≤ x) (k : x ≤ 5) : w x = 1 := by
  unfold w
  rw [min_eq_left (le_min (by linarith) (by linarith)),max_eq_right zero_le_one]

private lemma sw : StrictMono (fun x => x + w x) := by
  intro x y h
  have hh : w x ≤ w y + (y-x)/2 := by
    unfold w
    rw [add_comm (max ..) _, add_max, add_min, add_min]
    exact max_le_max (by linarith) (min_le_min (by linarith)
      (min_le_min (by linarith) (by linarith)))
  dsimp
  linarith

private lemma sd : StrictMono (fun x => x + d x) := by
  intro x y h
  exact add_lt_add_of_lt_of_le h (max_le_max le_rfl (min_le_min le_rfl
    (by linarith)))

private lemma shift_inj {l : ℝ → ℝ} (h : StrictMono (fun x => x + l x)) :
    Injective (shift l) := by
  intro x y e
  have he := congrArg Complex.re e
  simp only [shift, Complex.add_re, Complex.ofReal_re] at he
  unfold shift at e
  rw [h.injective he] at e
  exact add_right_cancel e

private lemma coord {x y : ℂ} (h : ‖x-y‖ ≤ 1/20) :
    y.re - 1/20 ≤ x.re ∧ x.re ≤ y.re + 1/20 := by
  have k := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.sub_re] at k
  constructor <;> linarith

private lemma sm {b : ℝ} {z : ℂ} (h : -b ≤ z.re) (k : z.re ≤ b) : z ∈ slab b :=
  abs_le.mpr ⟨h,k⟩

variable {J : Set ℝ} {a : ℝ} {f g : ℝ × ℂ → ℂ}

/- On the interval from 2 to 5, the first shift adds one. Between 5
and 7 it tapers to zero. The second shift begins at 6, so a collar
remains where the step is exactly conjugate to translation by one. -/
private def middle (f g : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ) :=
  if z.re ∈ Icc 0 8 then f (t,shift w (g (t,z))) else z

private def step (f g : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ) :=
  shift d (middle f g t z)

namespace Chart
variable (h : Chart J a f g) {t : ℝ} (ht : t ∈ J) {z : ℂ}
include h ht

private lemma prep (hz : z.re ∈ Icc 0 8) :
    g (t,z) ∈ slab 9 ∧ shift w (g (t,z)) ∈ slab 9 ∧
      ‖middle f g t z - z - (w (g (t,z)).re : ℂ)‖ ≤ 1/10 := by
  have ⟨l,u⟩ := hz
  have b := h.back t ht z (sm (by linarith) (by linarith))
  obtain ⟨p,q⟩ := coord b
  have k : shift w (g (t,z)) ∈ slab 9 := by
    have r := sw (show (g (t,z)).re < 9 by linarith)
    norm_num [w] at r
    rw [show slab 9 = {x : ℂ | |x.re| ≤ 9} from rfl]
    simp only [mem_ofPred_eq,shift,Complex.add_re,Complex.ofReal_re,abs_le]
    constructor
    · linarith [(wc (g (t,z)).re).1]
    · simpa [w] using r.le
  refine ⟨sm (by linarith) (by linarith), k, ?_⟩
  have hk : shift w (g (t,z)) ∈ slab 10 :=
    (show |(shift w (g (t,z))).re| ≤ 9 from k).trans (by norm_num)
  rw [middle,if_pos hz,show f (t,shift w (g (t,z))) - z - (w (g (t,z)).re : ℂ) =
    (f (t,shift w (g (t,z))) - shift w (g (t,z))) + (g (t,z) - z) by unfold shift; abel]
  exact (norm_add_le _ _).trans (by linarith [h.small t ht _ hk])

private lemma idle (hz : z.re ∈ Icc 0 8) (e : z.re ≤ 1/2 ∨ 15/2 ≤ z.re) :
    middle f g t z = z := by
  have ⟨l,u⟩ := hz
  obtain ⟨p,q⟩ := coord (h.back t ht z (sm (by linarith) (by linarith)))
  have hw : w (g (t,z)).re = 0 := by
    apply max_eq_left
    rcases e with e|e
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  simp only [middle,if_pos hz,shift,hw,Complex.ofReal_zero,add_zero]
  exact h.fg t ht z (sm (by linarith) (by linarith))

private lemma stays (hz : z.re ∈ Icc 0 8) : (middle f g t z).re ∈ Icc 0 8 := by
  by_cases e : z.re ≤ 1/2 ∨ 15/2 ≤ z.re
  · rwa [h.idle ht hz e]
  push Not at e
  have b := (h.prep ht hz).2.2
  have r := abs_le.mp ((Complex.abs_re_le_norm _).trans b)
  simp only [Complex.sub_re,Complex.ofReal_re] at r
  obtain ⟨p,q⟩ := coord (h.back t ht z (sm (by linarith) (by linarith)))
  have k := sw (show (g (t,z)).re < 38/5 by linarith)
  have hw : w (38/5) = 0 := by norm_num [w]
  dsimp only at k
  rw [hw] at k
  constructor <;> linarith [(wc (g (t,z)).re).1]

private lemma inject : Injective (step f g t) := by
  suffices hi : Injective (middle f g t) from (shift_inj sd).comp hi
  intro x y e
  by_cases hx : x.re ∈ Icc 0 8
  · have hy : y.re ∈ Icc 0 8 := by
      by_contra hn
      have he := h.stays ht hx
      rw [e,show middle f g t y = y from if_neg hn] at he
      exact hn he
    rw [middle,if_pos hx,middle,if_pos hy] at e
    have eq := congrArg (fun u => g (t,u)) e
    rw [h.gf t ht _ (h.prep ht hx).2.1,h.gf t ht _ (h.prep ht hy).2.1] at eq
    have e' := congrArg (fun u => f (t,u)) (shift_inj sw eq)
    rw [h.fg t ht _ (sm (by linarith [hx.1]) (by linarith [hx.2])),
      h.fg t ht _ (sm (by linarith [hy.1]) (by linarith [hy.2]))] at e'
    exact e'
  rw [middle,if_neg hx] at e
  by_cases hy : y.re ∈ Icc 0 8
  · exact (hx (e.symm ▸ h.stays ht hy)).elim
  exact e.trans (if_neg hy)

private lemma go (hz : 2 ≤ z.re) (hu : z.re ≤ 7/2) :
    step f g t (f (t,z)) = f (t,z+1) := by
  have hs : z ∈ slab 9 := sm (by linarith) (by linarith)
  have b := coord (h.small t ht z (sm (by linarith) (by linarith)))
  have b' := coord (h.small t ht (z+1) (sm (by simp; linarith) (by simp; linarith)))
  simp only [Complex.add_re,Complex.one_re] at b'
  have hd : d (f (t,z+1)).re = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [step,middle,if_pos (show (f (t,z)).re ∈ Icc 0 8 from ⟨by linarith,by linarith⟩),
    h.gf t ht z hs,shift,shift,full _ hz (by linarith),Complex.ofReal_one,hd,
    Complex.ofReal_zero,add_zero]

omit ht in
private lemma cont : ContinuousOn (fun p : ℝ × ℂ => step f g p.1 p.2) (J ×ˢ univ) := by
  have cd : Continuous (shift d) := by unfold shift d; fun_prop
  have cw : Continuous (shift w) := by unfold shift w; fun_prop
  apply cd.comp_continuousOn (f := fun p : ℝ × ℂ => middle f g p.1 p.2)
  let S := {p : ℝ × ℂ | p.2.re ∈ Icc 0 8}
  have cl : IsClosed S := isClosed_Icc.preimage (by fun_prop : Continuous (fun p : ℝ × ℂ => p.2.re))
  have aux (p : ℝ × ℂ) (_hp : p ∈ S) (hn : p ∈ closure Sᶜ) :
      p.2.re ≤ 1/2 ∨ 15/2 ≤ p.2.re := by
    by_contra! he
    have hh : p ∈ interior S := mem_interior_iff_mem_nhds.mpr
      ((show Continuous (fun p : ℝ × ℂ => p.2.re) by fun_prop).continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (by linarith : 0 < p.2.re) (by linarith : p.2.re < 8)))
    exact (show p ∉ interior S by rwa [closure_compl] at hn) hh
  apply ContinuousOn.if
  · intro p hp
    have hs : p ∈ S := cl.closure_eq ▸ hp.2.1
    have hh := h.idle hp.1.1 hs (aux p hs (by rw [closure_compl]; exact hp.2.2))
    change p.2.re ∈ Icc 0 8 at hs
    rwa [middle,if_pos hs] at hh
  · change ContinuousOn _ ((J ×ˢ univ) ∩ closure S)
    rw [cl.closure_eq]
    have cg := h.cg.mono (show (J ×ˢ univ) ∩ S ⊆ J ×ˢ slab 10 by
      rintro p ⟨hp,hq⟩
      change p.2.re ∈ Icc 0 8 at hq
      exact ⟨hp.1,sm (by linarith [hq.1]) (by linarith [hq.2])⟩)
    refine h.cf.comp (continuousOn_fst.prodMk (cw.comp_continuousOn cg)) ?_
    intro p hp
    exact ⟨hp.1.1,(show |(shift w (g p)).re| ≤ 9 from
      (h.prep hp.1.1 hp.2).2.1).trans (by norm_num)⟩
  · exact continuousOn_snd

omit h ht in
private lemma straight (x : ℝ) (hx : 2 ≤ x) : w x + d (x + w x) = 1 := by
  rcases le_or_gt x 5 with b|b
  · rw [full x hx b]
    unfold d
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
    ring
  rcases le_or_gt x 7 with c|c
  · have hw : w x = (7-x)/2 := by
      unfold w
      rw [min_eq_right (by linarith : (7-x)/2 ≤ x-1),
        min_eq_right (by linarith),max_eq_right (by linarith)]
    rw [hw]
    unfold d
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · have hw : w x = 0 := max_eq_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
    rw [hw]
    unfold d
    rw [min_eq_left (by linarith),max_eq_right zero_le_one,zero_add]

omit ht in
private lemma initial (hz : 2 ≤ z.re) : step f g a z = z+1 := by
  have e : middle f g a z = shift w z := by
    by_cases k : z.re ∈ Icc 0 8
    · have hg : g (a,z) = z := by
        have hh := h.gf a h.mem z (sm (by linarith) (by linarith [k.2]))
        rwa [h.base z (sm (by linarith) (by linarith [k.2]))] at hh
      have hs := (h.prep h.mem k).2.1
      rw [hg] at hs
      rw [middle,if_pos k,hg,h.base _ ((show |(shift w z).re| ≤ 9 from hs).trans (by norm_num))]
    have b : 8 < z.re := lt_of_not_ge fun u => k ⟨by linarith,u⟩
    have hw : w z.re = 0 := max_eq_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
    simp [middle,k,shift,hw]
  rw [step,e,shift,shift,Complex.add_re,Complex.ofReal_re,add_assoc,← Complex.ofReal_add,
    straight _ hz,Complex.ofReal_one]

omit h ht in
private lemma far (hz : 8 < z.re) : step f g t z = z+1 := by
  have hn : z.re ∉ Icc 0 8 := fun e => hz.not_ge e.2
  have hd : d z.re = 1 := by
    unfold d
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  simp [step,middle,hn,shift,hd]

private lemma advance (hz : 21/10 ≤ z.re) :
    z.re + 1/2 ≤ (step f g t z).re ∧ ‖step f g t z - (z+1)‖ ≤ 4 := by
  by_cases b : 8 < z.re
  · rw [far b]
    norm_num
  have k : z.re ∈ Icc 0 8 := ⟨by linarith,le_of_not_gt b⟩
  have hh := (h.prep ht k).2.2
  have p := abs_le.mp ((Complex.abs_re_le_norm _).trans hh)
  simp only [Complex.sub_re,Complex.ofReal_re] at p
  obtain ⟨q,r⟩ := coord (h.back t ht z (sm (by linarith) (by linarith)))
  let x := (g (t,z)).re
  let y := (middle f g t z).re
  have hy : x + w x ≤ y + 3/20 := by unfold x y; linarith
  have hd : d (x+w x) ≤ d y + 3/20 := by
    unfold d
    rw [add_comm (max ..) _, add_max, add_min]
    exact max_le_max (by norm_num) (min_le_min (by norm_num) (by linarith))
  constructor
  · rw [step,shift,Complex.add_re,Complex.ofReal_re]
    have hs := straight x (by unfold x; linarith)
    unfold x at hs hd
    unfold y at hd
    linarith
  · have h1 : ‖(w x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_of_nonneg (wc x).1]
      exact (wc x).2
    have h2 : ‖(d y : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_of_nonneg (dc y).1]
      exact (dc y).2
    rw [show step f g t z - (z+1) =
        (middle f g t z - z - (w x : ℂ)) + (w x : ℂ) + (d y : ℂ) - 1 by
      unfold step shift y; abel]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have he := norm_add_le (middle f g t z - z - (w x : ℂ)) (w x : ℂ)
    have he' := norm_add_le (middle f g t z - z - (w x : ℂ) + (w x : ℂ)) (d y : ℂ)
    unfold x at he he' h1 ⊢
    linarith

private lemma travel (hz : 21/10 ≤ z.re) (n : ℕ) :
    z.re + n/2 ≤ ((step f g t)^[n] z).re ∧
    ‖(step f g t)^[n] z - (z+n)‖ ≤ 4 * min (n : ℝ) 12 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [iterate_succ_apply']
    let y := (step f g t)^[n] z
    have hy : z.re + n/2 ≤ y.re := ih.1
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hh := h.advance ht (show 21/10 ≤ y.re by linarith)
    push_cast
    refine ⟨by change z.re + ((n:ℝ)+1)/2 ≤ (step f g t y).re; linarith [hh.1],?_⟩
    rcases le_or_gt 12 (n : ℝ) with b|b
    · rw [far (z := y) (show 8 < y.re by linarith), ← add_assoc,add_sub_add_right_eq_sub,
        min_eq_right (by linarith)]
      exact ih.2.trans (by gcongr; exact min_le_right _ _)
    · rw [show step f g t y - (z + (↑n + 1)) =
        (step f g t y - (y+1)) + (y - (z+n)) by abel]
      have kn : n + 1 ≤ 12 := by exact Nat.succ_le_of_lt (by exact_mod_cast b)
      rw [min_eq_left (by exact_mod_cast kn)]
      have ih' : ‖y - (z+n)‖ ≤ 4 * (n:ℝ) := ih.2.trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      exact (norm_add_le _ _).trans (by linarith [hh.2])

end Chart

/- Index zero covers the core. Index n > 0 uses the translate by n
of the open interval from 9/4 to 7/2. The extra overlap allows the
same formula to be used on a neighborhood of each point. -/
private def ok (z : ℂ) (n : ℕ) : Prop :=
  0 ≤ z.re ∧ z.re - n < 7/2 ∧ (n = 0 ∨ 9/4 < z.re - n)

private lemma exists_ok (z : ℂ) (hz : 0 ≤ z.re) : ∃ n, ok z n := by
  by_cases e : z.re < 7/2
  · exact ⟨0,hz,by simpa using e,.inl rfl⟩
  let n := ⌊z.re - 7/3⌋₊
  have h : (n:ℝ) ≤ z.re - 7/3 := Nat.floor_le (by linarith)
  have h' : z.re - 7/3 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨n,hz,by linarith,.inr (by linarith)⟩

private def valAt (f g : ℝ × ℂ → ℂ) (t : ℝ) (z : ℂ) (n : ℕ) :=
  (step f g t)^[n] (f (t,z-n))

private def half (f g : ℝ × ℂ → ℂ) (p : ℝ × ℂ) :=
  if e : 0 ≤ p.2.re then valAt f g p.1 p.2 (exists_ok _ e).choose else 0

private lemma ok.low {z : ℂ} {n : ℕ} (e : ok z n) : 0 ≤ (z-n).re := by
  simp only [Complex.sub_re,Complex.natCast_re]
  rcases e.2.2 with b|b
  · simpa [b] using e.1
  · linarith

private lemma ok.high {z : ℂ} {n : ℕ} (e : ok z n) : (z-n).re < 7/2 := by
  simpa using e.2.1

namespace Chart
variable (h : Chart J a f g) {t : ℝ} (ht : t ∈ J) {z : ℂ}
include h ht

private lemma value {n : ℕ} (e : ok z n) : half f g (t,z) = valAt f g t z n := by
  suffices hh : ∀ i j, ok z i → ok z j → i ≤ j → valAt f g t z i = valAt f g t z j by
    simp only [half,dif_pos e.1]
    have q := (exists_ok _ e.1).choose_spec
    exact (le_total _ _).elim (hh _ _ q e) (fun b => (hh _ _ e q b).symm)
  intro i j p q hij
  rcases hij.eq_or_lt with rfl|b
  · rfl
  have hv := q.2.2.resolve_left (by omega)
  have hji : j = i+1 := by
    have hh : (j:ℝ) < i + 2 := by linarith [p.2.1]
    have : j < i + 2 := by exact_mod_cast hh
    omega
  subst j
  have hl : 2 ≤ (z-↑(i+1 : ℕ)).re := by
    simp only [Complex.sub_re,Complex.natCast_re]; linarith
  unfold valAt
  rw [iterate_succ_apply,h.go ht hl q.high.le,Nat.cast_add,Nat.cast_one,
    show z - ((i:ℂ)+1) + 1 = z-i by abel]

private lemma core (hz : 0 ≤ z.re) (hu : z.re < 7/2) : half f g (t,z) = f (t,z) := by
  simpa [valAt] using h.value ht (show ok z 0 from ⟨hz,by simpa using hu,.inl rfl⟩)

private lemma tail {n : ℕ} (e : ok z (n+1)) :
    3 < (valAt f g t z (n+1)).re ∧
      ‖valAt f g t z (n+1) - z‖ ≤ 50 := by
  let x := z - ((n+1 : ℕ) : ℂ)
  have hx : 9/4 < x.re := by
    simpa [x] using e.2.2.resolve_left (by omega)
  have hu : x.re < 7/2 := e.high
  have hk := h.small t ht x (sm (by linarith) (by linarith))
  have hp : 21/10 ≤ (f (t,x)).re := by linarith [coord hk]
  have b := h.travel ht hp (n+1)
  have he := h.go ht (show 2 ≤ x.re by linarith) hu.le
  have q := coord (h.small t ht (x+1) (sm (by simp; linarith) (by simp; linarith)))
  simp only [Complex.add_re,Complex.one_re] at q
  have hr : 16/5 ≤ (f (t,x+1)).re := by linarith
  constructor
  · unfold valAt
    rw [iterate_succ_apply,he]
    have r := (h.travel ht (show 21/10 ≤ (f (t,x+1)).re by linarith) n).1
    linarith [(show (0:ℝ) ≤ n by positivity)]
  · change ‖(step f g t)^[n+1] (f (t,x)) - z‖ ≤ 50
    have heq : f (t,x) + ↑(n+1 : ℕ) - z = f (t,x) - x := by unfold x; abel
    have hh := dist_triangle ((step f g t)^[n+1] (f (t,x))) (f (t,x) + ↑(n+1 : ℕ)) z
    simp only [dist_eq_norm,heq] at hh
    linarith [b.2, min_le_right ((↑(n+1 : ℕ)) : ℝ) 12]

private lemma sep {x y : ℂ} (hx : 0 ≤ x.re) (hx' : x.re < 7/2)
    (hy : 9/4 < y.re) (hy' : y.re < 7/2) (n : ℕ)
    (e : f (t,x) = (step f g t)^[n+1] (f (t,y))) : x = y + ↑(n+1 : ℕ) := by
  rw [iterate_succ_apply,h.go ht (by linarith) hy'.le] at e
  cases n with
  | zero =>
    have q := congrArg (fun u => g (t,u)) e
    change g (t,f (t,x)) = g (t,f (t,y+1)) at q
    rw [h.gf t ht _ (sm (by linarith) (by linarith)),
      h.gf t ht _ (sm (by simp; linarith) (by simp; linarith))] at q
    simpa using q
  | succ n =>
    have q := coord (h.small t ht (y+1) (sm (by simp; linarith) (by simp; linarith)))
    simp only [Complex.add_re,Complex.one_re] at q
    have r := (h.travel ht (show 21/10 ≤ (f (t,y+1)).re by linarith) (n+1)).1
    rw [← e] at r
    push_cast at r
    exfalso
    linarith [coord (h.small t ht x (sm (by linarith) (by linarith))),
      (show 0 ≤ (n:ℝ) by positivity)]

private lemma hi : InjOn (fun z => half f g (t,z)) {z : ℂ | 0 ≤ z.re} := by
  suffices hh : ∀ x y i j, ok x i → ok y j → i ≤ j →
      valAt f g t x i = valAt f g t y j → x = y by
    intro x hx y hy e
    obtain ⟨i,pi⟩ := exists_ok x hx
    obtain ⟨j,pj⟩ := exists_ok y hy
    dsimp only at e
    rw [h.value ht pi,h.value ht pj] at e
    rcases le_total i j with b|b
    · exact hh _ _ _ _ pi pj b e
    · exact (hh _ _ _ _ pj pi b e.symm).symm
  intro x y i j p q b e
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le b
  unfold valAt at e
  rw [iterate_add_apply] at e
  have k := (h.inject ht).iterate i e
  cases n with
  | zero =>
    simp only [Nat.add_zero,iterate_zero_apply] at k
    rw [Nat.add_zero] at q
    have eq := congrArg (fun u => g (t,u)) k
    rw [h.gf t ht _ (sm (by linarith [p.low]) (by linarith [p.high])),
      h.gf t ht _ (sm (by linarith [q.low]) (by linarith [q.high]))] at eq
    exact sub_left_inj.mp eq
  | succ n =>
    have l : 9/4 < (y - ↑(i+n.succ)).re := by
      simpa using q.2.2.resolve_left (by omega)
    have eq := h.sep ht p.low p.high l q.high n k
    push_cast at eq
    rw [show y - (↑i + (↑n + 1)) + (↑n + 1) = y - ↑i by abel] at eq
    exact sub_left_inj.mp eq

private lemma est (hz : 0 ≤ z.re) :
    ‖half f g (t,z) - z‖ ≤ 50 ∧
    (half f g (t,z)).re ≥ -1/20 ∧ (1 ≤ z.re → (half f g (t,z)).re > 1/2) := by
  obtain ⟨n,e⟩ := exists_ok z hz
  cases n with
  | zero =>
    have hu : z.re < 7/2 := by simpa using e.2.1
    rw [h.core ht hz hu]
    have b := h.small t ht z (sm (by linarith) (by linarith))
    exact ⟨by linarith,by linarith [coord b],fun _ => by linarith [coord b]⟩
  | succ n =>
    rw [h.value ht e]
    obtain ⟨b,c⟩ := h.tail ht e
    exact ⟨c,by linarith,fun _ => by linarith⟩

omit ht in
private lemma identity (hz : 0 ≤ z.re) : half f g (a,z) = z := by
  have aux (y : ℂ) (hy : 2 ≤ y.re) (n : ℕ) :
      (step f g a)^[n] y = y+n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',ih,h.initial (by simp; exact le_add_of_le_of_nonneg hy (by positivity))]
      push_cast
      abel
  obtain ⟨n,e⟩ := exists_ok z hz
  rw [h.value h.mem e,valAt,h.base _ (sm (by linarith [e.low]) (by linarith [e.high]))]
  rcases e.2.2 with rfl|k
  · simp
  · rw [aux _ (by simp only [Complex.sub_re,Complex.natCast_re]; linarith), sub_add_cancel]

omit ht in
private lemma hc : ContinuousOn (half f g) (J ×ˢ {z : ℂ | 0 ≤ z.re}) := by
  apply continuousOn_of_locally_continuousOn
  rintro ⟨t,z⟩ ⟨_,hz⟩
  obtain ⟨n,p⟩ := exists_ok z hz
  let U := {q : ℝ × ℂ | q.2.re - (n:ℝ) < 7/2 ∧ (n = 0 ∨ 9/4 < q.2.re - n)}
  have co : Continuous (fun q : ℝ × ℂ => q.2.re - (n:ℝ)) := by fun_prop
  have ho : IsOpen U := (isOpen_lt co continuous_const).inter
    ((isOpen_const).union (isOpen_lt continuous_const co))
  let S := (J ×ˢ {z : ℂ | 0 ≤ z.re}) ∩ U
  have he (q : ℝ × ℂ) (hq : q ∈ S) : ok q.2 n := ⟨hq.1.2,hq.2⟩
  have c (m : ℕ) : ContinuousOn (fun q : ℝ × ℂ =>
      (step f g q.1)^[m] (f (q.1,q.2-n))) S := by
    induction m with
    | zero =>
      apply h.cf.comp (f := fun q : ℝ × ℂ => (q.1,q.2-n)) (by fun_prop)
      intro q hq
      exact ⟨hq.1.1,sm (by linarith [(he q hq).low]) (by linarith [(he q hq).high])⟩
    | succ m ih =>
      simp only [iterate_succ_apply']
      exact h.cont.comp (continuousOn_fst.prodMk ih) (fun _ hq => ⟨hq.1.1,mem_univ _⟩)
  exact ⟨U,ho,p.2,(c n).congr fun q hq => h.value hq.1.1 (he q hq)⟩

end Chart

private def flipMap (f : ℝ × ℂ → ℂ) (q : ℝ × ℂ) := -f (q.1,-q.2)

private lemma Chart.flip (h : Chart J a f g) : Chart J a (flipMap f) (flipMap g) := by
  have m {b : ℝ} {z : ℂ} (hz : z ∈ slab b) : -z ∈ slab b := by simpa [slab] using hz
  have mm : MapsTo (fun p : ℝ × ℂ => (p.1,-p.2)) (J ×ˢ slab 10) (J ×ˢ slab 10) :=
    fun _ hp => ⟨hp.1,m hp.2⟩
  refine ⟨h.mem,(h.cf.comp (by fun_prop) mm).neg,(h.cg.comp (by fun_prop) mm).neg,
    ?_,?_,?_,?_,?_⟩
  · intro t ht z hz
    rw [flipMap,show -f (t,-z) - z = -(f (t,-z) - -z) by abel,norm_neg]
    exact h.small _ ht _ (m hz)
  · intro t ht z hz
    rw [flipMap,show -g (t,-z) - z = -(g (t,-z) - -z) by abel,norm_neg]
    exact h.back _ ht _ (m hz)
  · intro t ht z hz
    simp only [flipMap,neg_neg,h.fg t ht _ (m hz)]
  · intro t ht z hz
    simp only [flipMap,neg_neg,h.gf t ht _ (m hz)]
  · intro z hz
    simp only [flipMap,h.base _ (m hz),neg_neg]

private lemma Chart.extend (h : Chart J a f g) (hj : IsClosed J) :
    ∃ F : ℝ × ℂ → ℂ, ContinuousOn F (J ×ˢ univ) ∧ (∀ z, F (a,z) = z) ∧
    ∀ t ∈ J, Injective (fun z => F (t,z)) ∧ (∀ z, ‖F (t,z) - z‖ ≤ 50) ∧
      ∀ z ∈ slab 1, F (t,z) = f (t,z) := by
  let F := fun p : ℝ × ℂ => if 0 ≤ p.2.re then half f g p
    else flipMap (half (flipMap f) (flipMap g)) p
  have pos (t) (z : ℂ) (hz : 0 ≤ z.re) : F (t,z) = half f g (t,z) := if_pos hz
  have neg (t) (ht : t ∈ J) (z : ℂ) (hz : z.re ≤ 0) :
      F (t,z) = -half (flipMap f) (flipMap g) (t,-z) := by
    rcases hz.eq_or_lt with e|e
    · rw [pos _ _ e.ge,h.core ht e.ge (by linarith),
        h.flip.core ht (by simp [e]) (by simp [e])]
      simp [flipMap]
    exact if_neg e.not_ge
  have center (t) (ht : t ∈ J) (z : ℂ) (hz : z ∈ slab 1) : F (t,z) = f (t,z) := by
    have b := abs_le.mp (show |z.re| ≤ 1 from hz)
    rcases le_total 0 z.re with e|e
    · rw [pos _ _ e,h.core ht e (by linarith)]
    rw [neg _ ht _ e,h.flip.core ht (by simpa using e) (by rw [Complex.neg_re]; linarith)]
    simp [flipMap]
  have cross (t) (ht : t ∈ J) (x y : ℂ) (hx : 0 ≤ x.re) (hy : y.re ≤ 0)
      (e : F (t,x) = F (t,y)) : x = y := by
    have l := h.est ht hx
    have k := h.flip.est ht (show 0 ≤ (-y).re by simpa using hy)
    have r := congrArg Complex.re e
    rw [pos t x hx,neg t ht y hy,Complex.neg_re] at r
    have x1 : x.re < 1 := lt_of_not_ge fun u => by linarith [l.2.2 u,k.2.1]
    have y1 : -1 < y.re := lt_of_not_ge fun u => by
      linarith [k.2.2 (by rw [Complex.neg_re]; linarith),l.2.1]
    rw [center t ht _ (sm (by linarith) x1.le),center t ht _ (sm y1.le (by linarith))] at e
    have eq := congrArg (fun u => g (t,u)) e
    rwa [h.gf _ ht _ (sm (by linarith) (by linarith)),
      h.gf _ ht _ (sm (by linarith) (by linarith))] at eq
  refine ⟨F,?_,?_,fun t ht => ⟨?_,?_,center t ht⟩⟩
  · let K := J ×ˢ (univ : Set ℂ)
    let U := {p : ℝ × ℂ | 0 ≤ p.2.re}
    let V := {p : ℝ × ℂ | p.2.re ≤ 0}
    have c1 : ContinuousOn F (K ∩ U) := (h.hc.mono
      (fun _ hp => ⟨hp.1.1,hp.2⟩)).congr (fun _ hp => if_pos hp.2)
    have c2 : ContinuousOn F (K ∩ V) :=
      (h.flip.hc.comp (f := fun p : ℝ × ℂ => (p.1,-p.2)) (by fun_prop)
        (show MapsTo _ (K ∩ V) _ from fun p hp =>
          ⟨hp.1.1,show 0 ≤ (-p.2).re by rw [Complex.neg_re]; exact neg_nonneg.mpr hp.2⟩)).neg.congr
        (fun _ hp => neg _ hp.1.1 _ hp.2)
    have ck : IsClosed K := hj.prod isClosed_univ
    have cu : IsClosed U := isClosed_le continuous_const (by fun_prop)
    have cv : IsClosed V := isClosed_le (by fun_prop) continuous_const
    exact (c1.union_of_isClosed c2 (ck.inter cu) (ck.inter cv)).mono fun p hp =>
      (le_total 0 p.2.re).imp (fun e => ⟨hp,e⟩) (fun e => ⟨hp,e⟩)
  · intro z
    rcases le_total 0 z.re with l|l
    · rw [pos _ _ l,h.identity l]
    rw [neg _ h.mem _ l,h.flip.identity (by simpa using l),neg_neg]
  · intro x y e
    change F (t,x) = F (t,y) at e
    rcases le_total 0 x.re with hx|hx <;> rcases le_total 0 y.re with hy|hy
    · rw [pos _ _ hx,pos _ _ hy] at e
      exact h.hi ht hx hy e
    · exact cross t ht x y hx hy e
    · exact (cross t ht y x hy hx e.symm).symm
    · rw [neg _ ht _ hx,neg _ ht _ hy,neg_inj] at e
      exact neg_injective (h.flip.hi ht (show 0 ≤ (-x).re by simpa using hx)
        (show 0 ≤ (-y).re by simpa using hy) e)
  · intro z
    rcases le_total 0 z.re with l|l
    · rw [pos _ _ l]
      exact (h.est ht l).1
    rw [neg _ ht _ l,← norm_neg,neg_sub,sub_neg_eq_add,add_comm]
    simpa only [sub_neg_eq_add] using (h.flip.est ht (show 0 ≤ (-z).re by simpa using l)).1

/- The gap factor tends to zero at the boundary. Multiplying the
displacement estimate by this factor controls joint continuity there. -/
private def scale (z : ℂ) := max 1 (1/2 + ‖z‖)
private def gap (z : ℂ) := min 1 (2*(1 - ‖z‖))
private def down (z : ℂ) := (scale z)⁻¹ • z
private def up (z : ℂ) := (gap z)⁻¹ • z

private lemma sp (z : ℂ) : 0 < scale z := lt_of_lt_of_le one_pos (le_max_left ..)
private lemma gp {z : ℂ} (hz : ‖z‖ < 1) : 0 < gap z :=
  lt_min one_pos (by linarith)

private lemma down_ball (z : ℂ) : ‖down z‖ < 1 := by
  rw [down,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (sp z)).le,inv_mul_lt_iff₀ (sp z),mul_one]
  exact lt_of_lt_of_le (by linarith : ‖z‖ < 1/2 + ‖z‖) (le_max_right ..)

private lemma up_half {z : ℂ} (hz : ‖z‖ ≤ 1/2) : up z = z := by
  simp [up,gap,min_eq_left (by linarith : 1 ≤ 2*(1-‖z‖))]

private lemma down_half {z : ℂ} (hz : ‖z‖ ≤ 1/2) : down z = z := by
  rw [down,scale,max_eq_left (by linarith),inv_one,one_smul]

private lemma up_scale {z : ℂ} (hz : ‖z‖ < 1) : scale (up z) = (gap z)⁻¹ := by
  rcases le_or_gt ‖z‖ (1/2) with h|h
  · rw [up_half h,scale,max_eq_left (by linarith),gap,min_eq_left (by linarith),inv_one]
  have p := gp hz
  have e : gap z = 2*(1-‖z‖) := min_eq_right (by linarith)
  rw [scale,up,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le]
  have eq : 1/2 + (gap z)⁻¹ * ‖z‖ = (gap z)⁻¹ := by
    field_simp
    linarith
  rw [eq,max_eq_right ((one_le_inv₀ p).mpr (min_le_left ..))]

private lemma restore {z : ℂ} (hz : ‖z‖ < 1) : down (up z) = z := by
  rw [down,up_scale hz,inv_inv,up,smul_inv_smul₀ (gp hz).ne']

private lemma down_inj : Injective down := by
  suffices e : LeftInverse up down from e.injective
  intro z
  rcases le_or_gt ‖z‖ (1/2) with h|h
  · rw [down_half h,up_half h]
  have p := sp z
  have he : scale z = 1/2 + ‖z‖ := max_eq_right (by linarith)
  have eq : 2*(1 - ‖down z‖) = (scale z)⁻¹ := by
    rw [down,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le]
    field_simp
    linarith
  rw [up,gap,eq,min_eq_right ((inv_le_one₀ p).mpr (le_max_left ..)),inv_inv,down,
    smul_inv_smul₀ p.ne']

private lemma down_est (x y : ℂ) (h : ‖y-x‖ ≤ 50) :
    ‖down y - down x‖ ≤ (scale x)⁻¹ * 100 := by
  have h1 : |scale x - scale y| ≤ 50 := by
    have b := abs_le.mp ((abs_norm_sub_norm_le y x).trans h)
    unfold scale
    rw [abs_le]
    constructor <;> rw [max_def,max_def] <;> split_ifs <;> linarith
  have h2 : ‖(scale x - scale y) • down y‖ ≤ 50 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (down_ball y).le).trans h1
  have e : scale x • (down y - down x) = (scale x - scale y) • down y + (y-x) := by
    rw [smul_sub,sub_smul,show scale x • down x = x from smul_inv_smul₀ (sp x).ne' x,
      show scale y • down y = y from smul_inv_smul₀ (sp y).ne' y]
    abel
  rw [le_inv_mul_iff₀ (sp x),← Real.norm_of_nonneg (sp x).le,← norm_smul,e]
  exact (norm_add_le _ _).trans (by linarith)

private lemma compress {F : ℝ × ℂ → ℂ} (cf : ContinuousOn F (J ×ˢ univ))
    (fa : ∀ z, F (a,z) = z)
    (h : ∀ t ∈ J, Injective (fun z => F (t,z)) ∧ ∀ z, ‖F (t,z) - z‖ ≤ 50) :
    ∃ G : ℝ × ℂ → ℂ, ContinuousOn G (J ×ˢ univ) ∧ (∀ z, G (a,z) = z) ∧
    ∀ t ∈ J, Injective (fun z => G (t,z)) ∧ (∀ z, 1 ≤ ‖z‖ → G (t,z) = z) ∧
      ∀ z, ‖z‖ ≤ 1/2 → ‖F (t,z)‖ ≤ 1/2 → G (t,z) = F (t,z) := by
  let G := fun p : ℝ × ℂ => if ‖p.2‖ < 1 then down (F (p.1,up p.2)) else p.2
  have out (t : ℝ) (z : ℂ) (hz : 1 ≤ ‖z‖) : G (t,z) = z := if_neg hz.not_gt
  have inn (t : ℝ) (z : ℂ) (hz : ‖z‖ < 1) : G (t,z) = down (F (t,up z)) := if_pos hz
  have bound (p : ℝ × ℂ) (hp : p ∈ J ×ˢ (univ : Set ℂ)) :
      ‖G p - p.2‖ ≤ max 0 (2*(1-‖p.2‖)) * 100 := by
    rcases lt_or_ge ‖p.2‖ 1 with k|k
    · have b := down_est (up p.2) (F (p.1,up p.2)) ((h p.1 hp.1).2 _)
      rw [restore k,up_scale k,inv_inv] at b
      rw [show G p = _ from inn p.1 p.2 k]
      exact b.trans (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (le_max_right ..))
        (by norm_num))
    · rw [show G p = _ from out p.1 p.2 k,sub_self,norm_zero]
      positivity
  refine ⟨G,?_,?_,fun t ht => ⟨?_,out t,?_⟩⟩
  · intro p hp
    rcases lt_or_ge ‖p.2‖ 1 with k|k
    · have cd : Continuous down :=
        ((show Continuous scale by unfold scale; fun_prop).inv₀ (fun z => (sp z).ne')).smul continuous_id
      have c := cd.comp_continuousOn (cf.comp
        (f := fun q : ℝ × ℂ => (q.1,up q.2))
        (s := (J ×ˢ univ) ∩ {q : ℝ × ℂ | ‖q.2‖ < 1})
        (fun q hq => (continuousAt_fst.prodMk
          ((((show Continuous gap by unfold gap; fun_prop).continuousAt.inv₀
            (gp hq.2).ne').smul continuousAt_id).comp continuousAt_snd)).continuousWithinAt)
        (fun _ hq => ⟨hq.1.1,mem_univ _⟩))
      have hc := c.congr (g := G) (fun q hq => inn q.1 q.2 hq.2)
      exact (hc p ⟨hp,k⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds k)))
    · have cb : Continuous (fun q : ℝ × ℂ => max 0 (2*(1-‖q.2‖)) * 100) := by fun_prop
      have hb := cb.tendsto p
      rw [max_eq_left (by linarith : 2*(1-‖p.2‖) ≤ 0),zero_mul] at hb
      have hc : Tendsto (fun q => G q - q.2) (𝓝[J ×ˢ univ] p) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds (hb.mono_left nhdsWithin_le_nhds)
          (Eventually.of_forall fun _ => norm_nonneg _)
          (eventually_mem_nhdsWithin.mono bound))
      have hh := hc.add (continuous_snd.continuousWithinAt (x := p) (s := J ×ˢ univ)).tendsto
      rw [ContinuousWithinAt,show G p = p.2 from out _ _ k]
      simpa only [sub_add_cancel,zero_add] using hh
  · intro z
    rcases lt_or_ge ‖z‖ 1 with k|k
    · rw [inn a z k,fa,restore k]
    exact out _ _ k
  · intro x y e
    change G (t,x) = G (t,y) at e
    rcases lt_or_ge ‖x‖ 1 with hx|hx <;> rcases lt_or_ge ‖y‖ 1 with hy|hy
    · rw [inn _ _ hx,inn _ _ hy] at e
      have eq := congrArg down ((h t ht).1 (down_inj e))
      rwa [restore hx,restore hy] at eq
    · rw [inn _ _ hx,out _ _ hy] at e
      exact (hy.not_gt (e ▸ down_ball _)).elim
    · rw [out _ _ hx,inn _ _ hy] at e
      exact (hx.not_gt (e.symm ▸ down_ball _)).elim
    · rwa [out _ _ hx,out _ _ hy] at e
  · intro z hz hb
    rw [inn _ _ (by linarith),up_half hz,down_half hb]

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Adapted from the compactness argument in the parent reduction.
private lemma uniform_range {Y : Type} [TopologicalSpace Y] {a : ℝ} {J : Set ℝ} (hj : J ∈ 𝓝 a)
    {F : ℝ × ℂ → Y} {K : Set ℂ} {V : Set Y} (hk : IsCompact K) (hv : IsOpen V)
    (hc : ContinuousOn F (J ×ˢ K)) (ha : MapsTo (fun x => F (a,x)) K V) :
    ∀ᶠ t in 𝓝 a, MapsTo (fun x => F (t,x)) K V := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hj
  have cc := hc.mono (prod_mono hsub (Subset.refl K))
  have hb := cc.preimage_isClosed_of_isClosed (isClosed_closedBall.prod hk.isClosed) hv.isClosed_compl
  have hh : {a} ×ˢ K ⊆ ((closedBall a ε ×ˢ K) ∩ F ⁻¹' Vᶜ)ᶜ := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩ he
    obtain rfl : t = a := ht
    exact he.2 (ha hx)
  obtain ⟨U,W,ho,_,hu,hw,he⟩ := generalized_tube_lemma isCompact_singleton hk hb.isOpen_compl hh
  filter_upwards [ho.mem_nhds (hu (mem_singleton a)), closedBall_mem_nhds a hε] with t ht ht'
  intro x hx
  by_contra hn
  exact @he (t,x) ⟨ht,hw hx⟩ ⟨⟨ht',hx⟩,hn⟩


private def region := {z : ℂ | Real.exp (-10) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 10}

private lemma compact_region : IsCompact region := by
  apply (isCompact_closedBall (0 : ℂ) (Real.exp 10)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  exact fun _ hz => mem_closedBall_zero_iff.mpr hz.2

private lemma in_region {z : ℂ} (hz : z ∈ slab 10) : Complex.exp z ∈ region := by
  obtain ⟨l,u⟩ := abs_le.mp (show |z.re| ≤ 10 from hz)
  exact ⟨by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr l,
    by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr u⟩

private lemma nz {z : ℂ} (hz : z ∈ region) : z ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le hz.1)

private def lifted (e : OpenPartialHomeomorph ℂ Plane) (P : ℝ × Plane → Plane)
    (q : ℝ × ℂ) :=
  q.2 + Complex.log (e.symm (P (q.1,e (Complex.exp q.2))) / Complex.exp q.2)

private structure LiftData (J : Set ℝ) (a : ℝ) (e : OpenPartialHomeomorph ℂ Plane)
    (P : ℝ × Plane → Plane) : Prop where
  cont : ContinuousOn (lifted e P) (J ×ˢ slab 10)
  small : ∀ t ∈ J, ∀ z ∈ slab 10, ‖lifted e P (t,z) - z‖ ≤ 1/20
  eq : ∀ t ∈ J, ∀ z ∈ slab 10,
    e (Complex.exp (lifted e P (t,z))) = P (t,e (Complex.exp z))
  init : ∀ z ∈ slab 10, lifted e P (a,z) = z

variable {e : OpenPartialHomeomorph ℂ Plane} {P R : ℝ × Plane → Plane}

private lemma lift_near {I : Set ℝ} (hi : I ∈ 𝓝 a)
    (hs : ∀ z, z ∈ e.source) (cp : ContinuousOn P (I ×ˢ e.target))
    (pa : ∀ x ∈ e.target, P (a,x) = x) :
    ∃ U ∈ 𝓝 a, ∀ J ⊆ U, LiftData J a e P := by
  let H := fun q : ℝ × ℂ => P (q.1,e q.2)
  have ce : Continuous e := continuous_iff_continuousAt.mpr (fun z => e.continuousAt (hs z))
  have ch : ContinuousOn H (I ×ˢ region) :=
    cp.comp (continuous_fst.prodMk (ce.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,e.map_source (hs p.2)⟩)
  have ha (z : ℂ) : H (a,z) = e z := pa _ (e.map_source (hs z))
  let B := {t | t ∈ I ∧ MapsTo (fun z => H (t,z)) region e.target}
  have hb : B ∈ 𝓝 a := inter_mem hi (uniform_range hi compact_region e.open_target ch
    (fun z _ => by dsimp only; rw [ha]; exact e.map_source (hs z)))
  let L := fun q : ℝ × ℂ => e.symm (H q) / q.2
  have cl : ContinuousOn L (B ×ˢ region) :=
    (e.continuousOn_symm.comp (ch.mono (fun _ h => ⟨h.1.1,h.2⟩))
      (fun _ h => h.1.2 h.2)).div continuousOn_snd (fun _ h => nz h.2)
  have la (z : ℂ) (hz : z ∈ region) : L (a,z) = 1 := by
    unfold L
    rw [ha,e.left_inv (hs z),div_self (nz hz)]
  have nh : {w : ℂ | w ∈ Complex.slitPlane ∧ ‖Complex.log w‖ < 1/20} ∈ 𝓝 (1 : ℂ) :=
    inter_mem (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
      ((continuousAt_clog Complex.one_mem_slitPlane).norm.preimage_mem_nhds
        (gt_mem_nhds (by norm_num : ‖Complex.log 1‖ < 1/20)))
  obtain ⟨V,hv,ho,hv1⟩ := _root_.mem_nhds_iff.mp nh
  have hu := uniform_range hb compact_region ho cl (fun z hz => by dsimp only; rw [la z hz]; exact hv1)
  refine ⟨_,inter_mem hb hu,fun J hj => ?_⟩
  have m : MapsTo (fun p : ℝ × ℂ => (p.1,Complex.exp p.2)) (J ×ˢ slab 10) (B ×ˢ region) :=
    fun _ hp => ⟨(hj hp.1).1,in_region hp.2⟩
  have near (t) (ht : t ∈ J) (z) (hz : z ∈ slab 10) :
      L (t,Complex.exp z) ∈ Complex.slitPlane ∧ ‖Complex.log (L (t,Complex.exp z))‖ < 1/20 :=
    hv ((hj ht).2 (in_region hz))
  refine ⟨continuousOn_snd.add ((cl.comp (by fun_prop) m).clog
    (fun p hp => (near _ hp.1 _ hp.2).1)),?_,?_,?_⟩
  · intro t ht z hz
    change ‖z + Complex.log (L (t,Complex.exp z)) - z‖ ≤ 1/20
    rw [add_sub_cancel_left]
    exact (near _ ht _ hz).2.le
  · intro t ht z hz
    change e (Complex.exp (z + Complex.log (L (t,Complex.exp z)))) = H (t,Complex.exp z)
    rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero (near _ ht _ hz).1),
      show L (t,Complex.exp z) = e.symm (H (t,Complex.exp z)) / Complex.exp z from rfl,
      mul_div_cancel₀ _ (Complex.exp_ne_zero _),e.right_inv ((hj ht).1.2 (in_region hz))]
  · intro z hz
    change z + Complex.log (L (a,Complex.exp z)) = z
    rw [la _ (in_region hz),Complex.log_one,add_zero]

private lemma LiftData.cancel (p : LiftData J a e P) (q : LiftData J a e R)
    (hs : ∀ z, z ∈ e.source)
    (t : ℝ) (ht : t ∈ J) (inv : ∀ x ∈ e.target, R (t,P (t,x)) = x)
    (z : ℂ) (hz : z ∈ slab 9) : lifted e R (t,lifted e P (t,z)) = z := by
  have hz' : z ∈ slab 10 := (show |z.re| ≤ 9 from hz).trans (by norm_num)
  let x := lifted e P (t,z)
  let y := lifted e R (t,x)
  have hx : ‖x-z‖ ≤ 1/20 := p.small t ht z hz'
  have hx' : x ∈ slab 10 := by
    have l := abs_le.mp (show |z.re| ≤ 9 from hz)
    exact sm (by linarith [coord hx]) (by linarith [coord hx])
  have hy : ‖y-x‖ ≤ 1/20 := q.small t ht x hx'
  have eq : Complex.exp y = Complex.exp z := by
    apply e.injOn (hs _) (hs _)
    exact (q.eq t ht x hx').trans ((congrArg (fun v => R (t,v)) (p.eq t ht z hz')).trans
      (inv _ (e.map_source (hs _))))
  have hh : Complex.exp (y-z) = 1 := by
    rw [Complex.exp_sub,eq,div_self (Complex.exp_ne_zero _)]
  have b : ‖y-z‖ ≤ 1/10 := by
    rw [← dist_eq_norm]
    exact (dist_triangle y x z).trans (by rw [dist_eq_norm,dist_eq_norm]; linarith)
  have i := abs_le.mp ((Complex.abs_im_le_norm _).trans b)
  have k := Complex.log_exp (x := y-z) (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three])
  rw [hh,Complex.log_one] at k
  exact sub_eq_zero.mp k.symm

/- The exponential chart only has to contain the inner disk in a small
neighborhood of its origin. Its entire image lies inside the outer disk. -/
private lemma place (c : Plane) {s u : ℝ} (hu : 0 < u) (hs : s < u) :
    ∃ e : OpenPartialHomeomorph ℂ Plane, (∀ z, z ∈ e.source) ∧ e.target = ball c u ∧
      ∀ x ∈ closedBall c s, e.symm x ∈ Complex.slitPlane ∧
        ‖Complex.log (e.symm x)‖ ≤ 1/4 := by
  let L : ℂ ≃ₜ Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let b : OpenPartialHomeomorph Plane Plane := .univBall c u
  have bt : b.target = ball c u := OpenPartialHomeomorph.univBall_target c hu
  have hsub : closedBall c s ⊆ b.target := by rw [bt]; exact closedBall_subset_ball hs
  have hc : ContinuousOn (fun x => L.symm (b.symm x)) (closedBall c s) :=
    L.symm.continuous.comp_continuousOn (b.continuousOn_symm.mono hsub)
  obtain ⟨M,hM⟩ := (isCompact_closedBall c s).bddAbove_image hc.norm
  have nh : {w : ℂ | w ∈ Complex.slitPlane ∧ ‖Complex.log w‖ < 1/4} ∈ 𝓝 (1 : ℂ) :=
    inter_mem (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
      ((continuousAt_clog Complex.one_mem_slitPlane).norm.preimage_mem_nhds
        (gt_mem_nhds (by norm_num : ‖Complex.log 1‖ < 1/4)))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp nh
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt hε M
  let k : ℂ ≃ₜ ℂ := (Homeomorph.mulRight₀ (δ : ℂ) (by exact_mod_cast hδ.ne')).trans
    (Homeomorph.addRight 1)
  let e := (k.symm.trans L).toOpenPartialHomeomorph.trans b
  refine ⟨e,fun z => ⟨mem_univ _,?_⟩,?_,?_⟩
  · change L (k.symm z) ∈ b.source
    simp [b]
  · change b.target ∩ b.symm ⁻¹' univ = ball c u
    simp [bt]
  · intro x hx
    have hle : ‖L.symm (b.symm x)‖ ≤ M := hM (mem_image_of_mem _ hx)
    have h : e.symm x ∈ ball (1 : ℂ) ε := by
      change L.symm (b.symm x) * (δ : ℂ) + 1 ∈ ball (1 : ℂ) ε
      rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hδ.le]
      exact (mul_le_mul_of_nonneg_right hle hδ.le).trans_lt hsmall
    exact ⟨(hball h).1,(hball h).2.le⟩

/- Transport an injective map supported in the unit disk. -/
open scoped Classical in
private def plug (b : OpenPartialHomeomorph ℂ Plane) (G : ℝ × ℂ → ℂ) (p : ℝ × Plane) :=
  if p.2 ∈ b.target then b (G (p.1,b.symm p.2)) else p.2

private lemma plug_in {b : OpenPartialHomeomorph ℂ Plane} {G : ℝ × ℂ → ℂ}
    {t : ℝ} {x : Plane} (hx : x ∈ b.target) : plug b G (t,x) = b (G (t,b.symm x)) :=
  if_pos hx

private lemma plug_out {b : OpenPartialHomeomorph ℂ Plane} {G : ℝ × ℂ → ℂ}
    {t : ℝ} {x : Plane} (hx : x ∉ b.target) : plug b G (t,x) = x :=
  if_neg hx

private lemma plug_ok (b : OpenPartialHomeomorph ℂ Plane)
    (hs : closedBall (0 : ℂ) 1 ⊆ b.source) {G : ℝ × ℂ → ℂ}
    (cg : ContinuousOn G (J ×ˢ univ)) (ga : ∀ z, G (a,z) = z)
    (h : ∀ t ∈ J, Injective (fun z => G (t,z)) ∧ ∀ z, 1 ≤ ‖z‖ → G (t,z) = z) :
    ContinuousOn (plug b G) (J ×ˢ univ) ∧ (∀ x, plug b G (a,x) = x) ∧
      ∀ t ∈ J, Injective (fun x => plug b G (t,x)) := by
  have hm (t) (ht : t ∈ J) {z} (hz : z ∈ b.source) : G (t,z) ∈ b.source := by
    by_contra hn
    have hh : 1 ≤ ‖G (t,z)‖ := le_of_not_gt fun e => hn (hs (mem_closedBall_zero_iff.mpr e.le))
    exact hn ((show G (t,z) = z from (h t ht).1 ((h t ht).2 _ hh)).symm ▸ hz)
  have inj (t) (ht : t ∈ J) (x y : Plane) (hx : x ∈ b.target)
      (e : plug b G (t,x) = plug b G (t,y)) : x = y := by
    rw [plug_in hx] at e
    have he := hm t ht (b.map_target hx)
    by_cases hy : y ∈ b.target
    · rw [plug_in hy] at e
      exact b.symm.injOn hx hy ((h t ht).1 (b.injOn he (hm t ht (b.map_target hy)) e))
    · rw [plug_out hy] at e
      exact (hy (e ▸ b.map_source he)).elim
  refine ⟨?_,?_,?_⟩
  · intro p hp
    by_cases hx : p.2 ∈ b.target
    · have c : ContinuousOn (fun q : ℝ × Plane => b (G (q.1,b.symm q.2))) (J ×ˢ b.target) :=
        b.continuousOn.comp (cg.comp (continuousOn_fst.prodMk
          (b.continuousOn_symm.comp continuousOn_snd (fun _ hq => hq.2))) (fun _ hq =>
            ⟨hq.1,mem_univ _⟩)) (fun _ hq => hm _ hq.1 (b.map_target hq.2))
      have d := c.congr (g := plug b G) (fun _ hq => plug_in hq.2)
      apply (d p ⟨hp.1,hx⟩).mono_of_mem_nhdsWithin
      exact inter_mem (mem_of_superset self_mem_nhdsWithin (fun _ hq => hq.1))
        (mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
          (b.open_target.mem_nhds hx)))
    let K := b '' closedBall (0 : ℂ) 1
    have hk : IsCompact K :=
      (isCompact_closedBall _ _).image_of_continuousOn (b.continuousOn.mono hs)
    have hn : p.2 ∉ K := by
      rintro ⟨z,hz,e⟩
      exact hx (e ▸ b.map_source (hs hz))
    apply continuousWithinAt_snd.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds hn))]
        with q hq he
      by_cases hq' : q.2 ∈ b.target
      · have hu : 1 ≤ ‖b.symm q.2‖ := le_of_not_gt fun e =>
          he ⟨_,mem_closedBall_zero_iff.mpr e.le,b.right_inv hq'⟩
        rw [show plug b G q = _ from plug_in (t := q.1) hq',(h _ hq.1).2 _ hu,b.right_inv hq']
      exact plug_out hq'
    exact plug_out hx
  · intro x
    by_cases hx : x ∈ b.target
    · rw [plug_in hx,ga,b.right_inv hx]
    exact plug_out hx
  · intro t ht x y he
    by_cases hx : x ∈ b.target
    · exact inj t ht x y hx he
    by_cases hy : y ∈ b.target
    · exact (inj t ht y x hy he.symm).symm
    exact (plug_out hx).symm.trans (he.trans (plug_out hy))

private lemma localized (p : LiftData J a e P) (ch : Chart J a (lifted e P) (lifted e R))
    (hs : ∀ z, z ∈ e.source) (hj : IsClosed J) :
    ∃ Q : ℝ × Plane → Plane, ContinuousOn Q (J ×ˢ univ) ∧ (∀ x, Q (a,x) = x) ∧
      ∀ t ∈ J, Injective (fun x => Q (t,x)) ∧
        (∀ x ∈ e.target, e.symm x ∈ Complex.slitPlane → ‖Complex.log (e.symm x)‖ ≤ 1/4 →
          Q (t,x) = P (t,x)) ∧ (∀ x ∉ e.target, Q (t,x) = x) := by
  obtain ⟨F,cf,fa,hf⟩ := ch.extend hj
  obtain ⟨G,cg,ga,hg⟩ := compress cf fa (fun t ht => ⟨(hf t ht).1,(hf t ht).2.1⟩)
  let b := Complex.expOpenPartialHomeomorph.trans e
  have bs : closedBall (0 : ℂ) 1 ⊆ b.source := by
    intro z hz
    have hh := abs_le.mp ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.mp hz))
    exact ⟨show z.im ∈ Ioo (-π) π from ⟨by linarith [Real.pi_gt_three],
      by linarith [Real.pi_gt_three]⟩,hs _⟩
  obtain ⟨cq,qa,hq⟩ := plug_ok b bs cg ga (fun t ht => ⟨(hg t ht).1,(hg t ht).2.1⟩)
  refine ⟨_,cq,qa,fun t ht => ⟨hq t ht,?_,?_⟩⟩
  · intro x hx hy hz
    let z := Complex.log (e.symm x)
    have zn : ‖z‖ ≤ 1/4 := hz
    have he : x ∈ b.target := ⟨hx,hy⟩
    have z1 : z ∈ slab 1 := (Complex.abs_re_le_norm _).trans (by linarith)
    have z10 : z ∈ slab 10 := (Complex.abs_re_le_norm _).trans (by linarith)
    have eq : F (t,z) = lifted e P (t,z) := (hf t ht).2.2 z z1
    have hle : ‖F (t,z)‖ ≤ 1/2 := by
      rw [eq]
      linarith [norm_sub_norm_le (lifted e P (t,z)) z,p.small t ht z z10]
    rw [plug_in he]
    change e (Complex.exp (G (t,z))) = _
    rw [(hg t ht).2.2 z (by linarith) hle,eq,p.eq t ht z z10,
      show Complex.exp z = e.symm x from Complex.exp_log (Complex.slitPlane_ne_zero hy),e.right_inv hx]
  · intro x hx
    exact plug_out (b := b) fun he => hx he.1

end Strip41610
end

open Strip41610

theorem mo_41610_c2_r1_h1 : OMA.R_mo_41610_c2_R1.H1 := by
  intro c r hr a I hi ha P hp cp ci pa
  let s := 3*r/4
  let u := 7*r/8
  have hu : 0 < u := by unfold u; linarith
  have hus : s < u := by unfold s u; linarith
  have hur : u < r := by unfold u; linarith
  obtain ⟨e,hs,he,hx⟩ := place c hu hus
  have hsub : e.target ⊆ closedBall c r := by
    rw [he]
    exact (ball_subset_ball hur.le).trans ball_subset_closedBall
  let F : ℝ × Plane → Plane := fun p => P p.1 p.2
  let G : ℝ × Plane → Plane := fun p => (P p.1).symm p.2
  have ga (x) (h : x ∈ e.target) : G (a,x) = x := by
    have k := (P a).left_inv (hp a ha (hsub h)).1
    rwa [pa x (hsub h)] at k
  obtain ⟨U,hU,p⟩ := lift_near (P := F) (hi.mem_nhds ha) hs
    (cp.mono (prod_mono (Subset.refl I) hsub)) (fun x h => pa x (hsub h))
  obtain ⟨V,hV,q⟩ := lift_near (P := G) (hi.mem_nhds ha) hs
    (ci.mono (prod_mono (Subset.refl I) hsub)) ga
  obtain ⟨ε,hε,hj⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hi.mem_nhds ha) (inter_mem hU hV))
  let J := closedBall a ε
  have hJ : J ∈ 𝓝 a := closedBall_mem_nhds _ hε
  have pf := p J (fun _ h => (hj h).2.1)
  have pg := q J (fun _ h => (hj h).2.2)
  have ch : Chart J a (lifted e F) (lifted e G) :=
    ⟨mem_of_mem_nhds hJ,pf.cont,pg.cont,pf.small,pg.small,
      fun t ht => pg.cancel pf hs t ht (fun _ h => (P t).right_inv (hp t (hj ht).1 (hsub h)).2),
      fun t ht => pf.cancel pg hs t ht (fun _ h => (P t).left_inv (hp t (hj ht).1 (hsub h)).1),
      pf.init⟩
  obtain ⟨Q,cq,qa,hq⟩ := localized pf ch hs isClosed_closedBall
  refine ⟨J,hJ,Q,cq.mono (prod_mono (Subset.refl J) (subset_univ _)),
    fun x _ => qa x,fun t ht => ⟨(hq t ht).1.injOn,?_,?_⟩⟩
  · intro x h
    have k : x ∈ closedBall c s := mem_closedBall.mpr (mem_sphere.mp h).le
    exact (hq t ht).2.1 x (by rw [he]; exact closedBall_subset_ball hus k) (hx x k).1 (hx x k).2
  · intro x h
    apply (hq t ht).2.2 x
    rw [he,mem_ball,mem_sphere.mp h]
    exact lt_irrefl _
end -- mo-41610-c2.R1.H1.lean

section -- mo-41610-c2.R1.H2.lean (imports removed; solution renamed; no namespace wrapper)
-- Credit: @Qwert-ly

open Set Filter Metric Complex
open scoped Topology Real
noncomputable section
namespace BandCut

/-
For an arc with stationary endpoints use a fractional linear map taking
those endpoints to zero and infinity, and the arc to the positive ray.
Lift the motion by the complex exponential. In logarithmic coordinates
it is stationary outside a vertical strip and has bounded displacement.
Compress the entire plane into a horizontal strip, leaving its middle
unchanged. The moving part tapers to a point at each end, so the
conjugate extends by the identity. A single branch of log now suffices
to transport it back into an arbitrarily small neighborhood of the arc.
-/

private def scale (d : ℝ) (z : ℂ) := max 1 ((|z.im| + d) / (2*d))
private def shrink (d : ℝ) (z : ℂ) := (scale d z)⁻¹ • z
private def weight (d : ℝ) (z : ℂ) := min 1 (2 - |z.im| / d)
private def expand (d : ℝ) (z : ℂ) := (weight d z)⁻¹ • z

variable {d M : ℝ}

private lemma scpos (d : ℝ) (z : ℂ) : 0 < scale d z :=
  zero_lt_one.trans_le (le_max_left _ _)

private lemma csh (d : ℝ) : Continuous (shrink d) :=
  ((show Continuous (scale d) by unfold scale; fun_prop).inv₀
    fun z => (scpos d z).ne').smul continuous_id

private lemma flat (hd : 0 < d) {z : ℂ} (h : |z.im| ≤ d) : shrink d z = z := by
  simp [shrink, scale, max_eq_left (show (|z.im| + d) / (2*d) ≤ 1 from
    (div_le_iff₀ (by positivity)).mpr (by linarith))]

private lemma wt (hd : 0 < d) (z : ℂ) :
    weight d (shrink d z) = (scale d z)⁻¹ := by
  have h := scpos d z
  unfold weight shrink
  rw [smul_im, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h)]
  rcases le_total (|z.im|) d with ha|ha
  · rw [show scale d z = 1 from max_eq_left ((div_le_iff₀ (by positivity)).mpr (by linarith)),
      inv_one, one_mul, min_eq_left (by linarith [(div_le_iff₀ hd).mpr (show |z.im| ≤ 1*d by linarith)])]
  · have he : scale d z = (|z.im|+d)/(2*d) :=
      max_eq_right ((le_div_iff₀ (by positivity)).mpr (by linarith))
    have hh : (scale d z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
    rw [show 2 - (scale d z)⁻¹ * |z.im| / d = (scale d z)⁻¹ by
      field_simp
      rw [he]
      field_simp
      ring, min_eq_right hh]

private lemma sh_in (hd : 0 < d) (z : ℂ) : |(shrink d z).im| < 2*d := by
  have h : 0 < weight d (shrink d z) := (wt hd z).symm ▸ inv_pos.mpr (scpos d z)
  exact (div_lt_iff₀ hd).mp (by linarith [(lt_min_iff.mp h).2])

private lemma undo (hd : 0 < d) (z : ℂ) : expand d (shrink d z) = z := by
  rw [expand, wt hd, inv_inv, shrink, smul_inv_smul₀ (scpos _ _).ne']

private lemma redo (hd : 0 < d) {z : ℂ} (hz : |z.im| < 2*d) :
    shrink d (expand d z) = z := by
  have hw : 0 < weight d z := lt_min one_pos (sub_pos.mpr ((div_lt_iff₀ hd).mpr hz))
  have he : scale d (expand d z) = (weight d z)⁻¹ := by
    unfold scale expand
    rw [smul_im, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hw)]
    rcases le_total (|z.im|) d with ha|ha
    · rw [show weight d z = 1 from min_eq_left (by linarith [(div_le_iff₀ hd).mpr (show |z.im| ≤ 1*d by linarith)]), inv_one, one_mul,
        max_eq_left ((div_le_iff₀ (by positivity)).mpr (by linarith))]
    · have e : weight d z = 2 - |z.im| / d := min_eq_right (by
        linarith [(le_div_iff₀ hd).mpr (show 1*d ≤ |z.im| by linarith)])
      rw [show ((weight d z)⁻¹ * |z.im| + d) / (2*d) = (weight d z)⁻¹ by
        field_simp
        rw [e]
        field_simp
        ring, max_eq_right ((one_le_inv₀ hw).mpr (min_le_left _ _))]
  rw [shrink, he, inv_inv, expand, smul_inv_smul₀ hw.ne']

private lemma scdiff (hd : 0 < d) {z w : ℂ} (h : ‖w-z‖ ≤ 1) :
    |scale d w - scale d z| ≤ 1/(2*d) := by
  have hi := (abs_im_le_norm (w-z)).trans h
  rw [sub_im] at hi
  have hh := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans hi)
  have h1 : (|w.im|+d)/(2*d) ≤ (|z.im|+d)/(2*d)+1/(2*d) := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have h2 : (|z.im|+d)/(2*d) ≤ (|w.im|+d)/(2*d)+1/(2*d) := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have : 0 < 1/(2*d) := by positivity
  unfold scale
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact max_le (by linarith [le_max_left (1:ℝ) ((|w.im|+d)/(2*d))])
      (by linarith [le_max_right (1:ℝ) ((|w.im|+d)/(2*d))])
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (1:ℝ) ((|z.im|+d)/(2*d))])
      (by linarith [le_max_right (1:ℝ) ((|z.im|+d)/(2*d))])

/-- Displacement after compression vanishes with the reciprocal scale. -/
private lemma sh_bound (hd : 0 < d) {z w : ℂ} (h : ‖w-z‖ ≤ 1) (hz : |w.re| ≤ M) :
    ‖shrink d w - shrink d z‖ ≤ (scale d z)⁻¹ * (1 + 1/(2*d)*(M+2*d)) := by
  have hr : |(shrink d w).re| ≤ M := by
    rw [shrink, smul_re, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (scpos _ _))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀
      (show 1 ≤ scale d w from le_max_left _ _))).trans hz
  have hn : ‖shrink d w‖ ≤ M+2*d :=
    (norm_le_abs_re_add_abs_im _).trans (add_le_add hr (sh_in hd w).le)
  have e : shrink d w - shrink d z = (scale d z)⁻¹ •
      ((w-z) + (scale d z - scale d w) • shrink d w) := by
    rw [sub_smul, show scale d w • shrink d w = w from smul_inv_smul₀ (scpos _ _).ne' _,
      show w - z + (scale d z • shrink d w - w) = scale d z • shrink d w - z by abel,
      smul_sub, inv_smul_smul₀ (scpos _ _).ne']
    rfl
  rw [e, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (scpos _ _)).le]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (scpos _ _)).le
  refine (norm_add_le _ _).trans (add_le_add h ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul (scdiff hd h) hn (norm_nonneg _) (by positivity)

private structure Motion (a : ℝ) where
  F : ℝ × ℂ → ℂ
  cont : Continuous F
  inj : ∀ t, Function.Injective (fun z => F (t,z))
  init : ∀ z, F (a,z) = z

variable {a : ℝ}

private lemma stable {f : ℂ → ℂ} (hi : Function.Injective f) {U : Set ℂ}
    (hf : ∀ z, z ∉ U → f z = z) : MapsTo f U U := by
  intro z hz
  by_contra hn
  exact hn ((hi (hf _ hn)).symm ▸ hz)

private def compactify (d : ℝ) (P : Motion a) (p : ℝ × ℂ) :=
  if |p.2.im| < 2*d then shrink d (P.F (p.1, expand d p.2)) else p.2

private lemma cf_inj (hd : 0 < d) (P : Motion a) (t : ℝ) :
    Function.Injective (fun z => compactify d P (t,z)) := by
  intro z w h
  dsimp only [compactify] at h
  split_ifs at h with hz hw hw
  · have h' := congrArg (expand d) h
    rw [undo hd, undo hd] at h'
    exact (redo hd hz).symm.trans ((congrArg (shrink d) (P.inj t h')).trans (redo hd hw))
  · exact (hw (h ▸ sh_in hd _)).elim
  · exact (hz (h.symm ▸ sh_in hd _)).elim
  · exact h

private lemma cf_bound (hd : 0 < d) (P : Motion a)
    (hs : ∀ t z, M ≤ |z.re| → P.F (t,z) = z)
    (hb : ∀ t z, ‖P.F (t,z) - z‖ ≤ 1) (hm : 0 < M) (p : ℝ × ℂ) :
    ‖compactify d P p - p.2‖ ≤ max 0 (weight d p.2) * (1 + 1/(2*d)*(M+2*d)) := by
  have hn : 0 ≤ max 0 (weight d p.2) * (1 + 1/(2*d)*(M+2*d)) := by positivity
  unfold compactify
  split_ifs with h
  · let z := expand d p.2
    have he : shrink d z = p.2 := redo hd h
    by_cases hz : M ≤ |z.re|
    · rw [hs _ _ hz, he, sub_self, norm_zero]; exact hn
    have hw : |(P.F (p.1,z)).re| < M :=
      stable (P.inj p.1) (U := {x | |x.re| < M})
        (fun x hx => hs p.1 x (not_lt.mp hx)) (show z ∈ _ from lt_of_not_ge hz)
    have e := sh_bound hd (hb p.1 z) hw.le
    rw [← wt hd, he] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · rw [sub_self, norm_zero]; exact hn

private lemma cf_cont (hd : 0 < d) (P : Motion a)
    (hs : ∀ t z, M ≤ |z.re| → P.F (t,z) = z)
    (hb : ∀ t z, ‖P.F (t,z) - z‖ ≤ 1) (hm : 0 < M) :
    Continuous (compactify d P) := by
  have cw : Continuous (fun p : ℝ × ℂ => weight d p.2) := by unfold weight; fun_prop
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : |p.2.im| < 2*d
  · have hw : 0 < weight d p.2 := lt_min one_pos (sub_pos.mpr ((div_lt_iff₀ hd).mpr h))
    have ce : ContinuousAt (fun q : ℝ × ℂ => expand d q.2) p :=
      (cw.continuousAt.inv₀ hw.ne').smul continuousAt_snd
    apply ((csh d).continuousAt.comp (P.cont.continuousAt.comp
      (continuousAt_fst.prodMk ce))).congr_of_eventuallyEq
    filter_upwards [(show Continuous (fun q : ℝ × ℂ => |q.2.im|) by fun_prop).continuousAt
      (gt_mem_nhds h)] with q hq
    exact if_pos hq
  have hw : max 0 (weight d p.2) = 0 := max_eq_left ((min_le_right _ _).trans
    (sub_nonpos.mpr ((le_div_iff₀ hd).mpr (le_of_not_gt h))))
  have ct := (((continuous_const (y := (0:ℝ))).max cw).mul (continuous_const
    (y := 1 + 1/(2*d)*(M+2*d)))).tendsto p
  have ct' : Tendsto (fun q : ℝ × ℂ => max 0 (weight d q.2) * (1 + 1/(2*d)*(M+2*d)))
      (𝓝 p) (𝓝 0) := by
    change Tendsto _ _ (𝓝 (max 0 (weight d p.2) * (1 + 1/(2*d)*(M+2*d)))) at ct
    rw [hw, zero_mul] at ct
    exact ct
  have hl : Tendsto (fun q => compactify d P q - q.2) (𝓝 p) (𝓝 0) :=
    squeeze_zero_norm (cf_bound hd P hs hb hm) ct'
  have ha := hl.add (continuous_snd.tendsto p)
  rw [ContinuousAt, show compactify d P p = p.2 from if_neg h]
  simpa only [sub_add_cancel, zero_add] using ha

private lemma support_cf (hd : 0 < d) (P : Motion a)
    (hs : ∀ t z, M ≤ |z.re| → P.F (t,z) = z) (t : ℝ) (z : ℂ)
    (hz : ¬ (|z.re| < M ∧ |z.im| < 2*d)) : compactify d P (t,z) = z := by
  dsimp only [compactify]
  split_ifs with h
  · have hw : 0 < weight d z := lt_min one_pos (sub_pos.mpr ((div_lt_iff₀ hd).mpr h))
    have hle : M ≤ |(expand d z).re| := by
      rw [expand, smul_re, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hw)]
      exact (le_of_not_gt (fun e => hz ⟨e,h⟩)).trans
        (le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ hw).mpr (min_le_left _ _)))
    rw [hs _ _ hle, redo hd h]
  rfl

private lemma tube {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {V : Set (ℝ × X)} (hv : ∀ x ∈ K, V ∈ 𝓝 (a,x)) :
    ∀ᶠ t in 𝓝 a, ∀ x ∈ K, (t,x) ∈ V := by
  have h : {a} ×ˢ K ⊆ interior V := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = a := ht
    exact mem_interior_iff_mem_nhds.mpr (hv x hx)
  obtain ⟨U,W,hu,_,ha,hw,he⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior h
  filter_upwards [hu.mem_nhds (ha (mem_singleton a))] with t ht
  exact fun x hx => interior_subset (@he (t,x) ⟨ht,hw hx⟩)

private lemma clamp {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 a, p t) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ t, p (σ t)) ∧ ∀ᶠ t in 𝓝 a, σ t = t := by
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp h
  let σ := fun t => max (a-ε) (min (a+ε) t)
  refine ⟨σ,by unfold σ; fun_prop,fun t => hsub (mem_closedBall.mpr ?_),?_⟩
  · rw [Real.dist_eq,abs_le]
    have hu : σ t ≤ a+ε := max_le (by linarith) (min_le_left _ _)
    have hl : a-ε ≤ σ t := le_max_left _ _
    constructor <;> linarith
  · filter_upwards [closedBall_mem_nhds a hε] with t ht
    rw [mem_closedBall,Real.dist_eq,abs_le] at ht
    unfold σ
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private structure Chart (K : Set ℂ) where
  f : ℂ → ℂ
  g : ℂ → ℂ
  cf : ContinuousOn f K
  cg : ∀ x ∈ K, ContinuousAt g (f x)
  left : ∀ x ∈ K, g (f x) = x
  right : ∀ x ∈ K, ∀ᶠ y in 𝓝 (f x), f (g y) = y

private lemma transport {K : Set ℂ} (hk : IsCompact K) (C : Chart K) (P : Motion a)
    (hs : ∀ t z, z ∉ interior K → P.F (t,z) = z) :
    ∃ Q : Motion a, (∀ t z, z ∉ C.f '' K → Q.F (t,z) = z) ∧
      ∀ t x, x ∈ K → Q.F (t,C.f x) = C.f (P.F (t,x)) := by
  classical
  let L := C.f '' K
  let F := fun p : ℝ × ℂ => if p.2 ∈ L then C.f (P.F (p.1,C.g p.2)) else p.2
  have fix (t : ℝ) (x : ℂ) (hx : x ∉ L) : F (t,x) = x := if_neg hx
  have eval (t : ℝ) (x : ℂ) (hx : x ∈ K) : F (t,C.f x) = C.f (P.F (t,x)) := by
    dsimp only [F]
    rw [if_pos (show C.f x ∈ L from mem_image_of_mem _ hx), C.left x hx]
  have hm (t : ℝ) : MapsTo (fun x => P.F (t,x)) K K :=
    stable (P.inj t) (fun z hz => hs t z (mt (@interior_subset _ _ K z) hz))
  have im (t : ℝ) {x} (hx : x ∈ L) : F (t,x) ∈ L := by
    obtain ⟨z,hz,rfl⟩ := hx
    rw [eval _ _ hz]
    exact mem_image_of_mem _ (hm t hz)
  have inj (t : ℝ) : Function.Injective (fun x => F (t,x)) := by
    intro x y h
    change F (t,x) = F (t,y) at h
    by_cases hx : x ∈ L
    · by_cases hy : y ∈ L
      · obtain ⟨z,hz,rfl⟩ := hx
        obtain ⟨w,hw,rfl⟩ := hy
        rw [eval _ _ hz, eval _ _ hw] at h
        have he := congrArg C.g h
        rw [C.left _ (hm t hz), C.left _ (hm t hw)] at he
        exact congrArg _ (P.inj t he)
      rw [fix _ _ hy] at h
      exact (hy (h ▸ im t hx)).elim
    rw [fix _ _ hx] at h
    by_cases hy : y ∈ L
    · exact (hx (h.symm ▸ im t hy)).elim
    exact h.trans (fix _ _ hy)
  have ini (x : ℂ) : F (a,x) = x := by
    by_cases hx : x ∈ L
    · obtain ⟨z,hz,rfl⟩ := hx
      rw [eval _ _ hz, P.init]
    exact fix _ _ hx
  refine ⟨⟨F,?_,inj,ini⟩,fix,eval⟩
  have cl : IsClosed L := (hk.image_of_continuousOn C.cf).isClosed
  have cg : ContinuousOn C.g L := by
    rintro _ ⟨x,hx,rfl⟩
    exact (C.cg x hx).continuousWithinAt
  have ci : ContinuousOn F (univ ×ˢ L) := by
    refine (C.cf.comp (P.cont.comp_continuousOn
      (continuousOn_fst.prodMk (cg.comp continuousOn_snd (fun _ h => h.2)))) ?_).congr
        (fun z hz => if_pos hz.2)
    rintro ⟨t,_⟩ ⟨_,x,hx,rfl⟩
    change P.F (t,C.g (C.f x)) ∈ K
    rw [C.left _ hx]
    exact hm t hx
  have co : ContinuousOn F (univ ×ˢ (interior L)ᶜ) := by
    apply continuous_snd.continuousOn.congr
    rintro ⟨t,y⟩ ⟨_,hy⟩
    by_cases e : y ∈ L
    · obtain ⟨x,hx,rfl⟩ := e
      have hn : x ∉ interior K := by
        intro h
        apply hy
        apply mem_interior_iff_mem_nhds.mpr
        filter_upwards [C.right x hx, (C.cg x hx) (show K ∈ 𝓝 (C.g (C.f x)) by rw [C.left x hx]; exact mem_interior_iff_mem_nhds.mp h)] with z he hz
        exact ⟨_,hz,he⟩
      exact (eval t _ hx).trans (congrArg _ (hs t _ hn))
    exact fix _ _ e
  rw [← continuousOn_univ]
  apply (ci.union_of_isClosed co (isClosed_univ.prod cl)
    (isClosed_univ.prod isOpen_interior.isClosed_compl)).mono
  intro z _
  by_cases h : z.2 ∈ L
  · exact .inl ⟨trivial,h⟩
  exact .inr ⟨trivial,fun e => h (interior_subset e)⟩

private lemma logarithmic (P : Motion a) {L : Set ℂ} (hl : IsCompact L) (h0 : 0 ∉ L)
    (hf : ∀ t z, z ∉ L → P.F (t,z) = z) :
    ∃ (M : ℝ) (D : ℝ × ℂ → ℂ), 0 < M ∧ Continuous D ∧
      (∀ t z, M ≤ |z.re| → D (t,z) = 0) ∧ (∀ z, D (a,z) = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 a, ∀ z, ‖D (t,z)‖ < ε) ∧
      (∀ t, Function.Injective (fun z => z + D (t,z))) ∧
      ∀ᶠ t in 𝓝 a, ∀ z, exp (z + D (t,z)) = P.F (t, exp z) := by
  let R := fun p : ℝ × ℂ => if p.2 = 0 then 1 else P.F p / p.2
  have ro (t : ℝ) (z : ℂ) (hz : z ∉ L) : R (t,z) = 1 := by
    dsimp only [R]
    split_ifs with h
    · rfl
    rw [hf _ _ hz, div_self h]
  have ra (z) : R (a,z) = 1 := by
    dsimp only [R]
    split_ifs with h
    · rfl
    rw [P.init, div_self h]
  have cr : Continuous R := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases h : p.2 = 0
    · apply (continuousAt_const (y := (1:ℂ))).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt
        (hl.isClosed.isOpen_compl.mem_nhds (show p.2 ∈ Lᶜ by rw [h]; exact h0))] with q hq
      exact ro _ _ hq
    apply (P.cont.continuousAt.div continuousAt_snd h).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (isOpen_ne.mem_nhds h)] with q hq
    exact if_neg hq
  have good : ∀ᶠ t in 𝓝 a, ∀ z, R (t,z) ∈ slitPlane := by
    have ht := tube (a := a) hl (V := R ⁻¹' slitPlane) (fun x _ =>
      (isOpen_slitPlane.preimage cr).mem_nhds (by simp [ra]))
    filter_upwards [ht] with t h
    intro z
    by_cases hz : z ∈ L
    · exact h z hz
    simp [ro t z hz]
  obtain ⟨σ,cσ,hσ,eσ⟩ := clamp good
  let B := fun p : ℝ × ℂ => log (R (σ p.1,p.2))
  have cb : Continuous B := (cr.comp ((cσ.comp continuous_fst).prodMk continuous_snd)).clog
    (fun p => hσ _ _)
  have ba (z) : B (a,z) = 0 := by simp [B,eσ.self_of_nhds,ra]
  have bo (t z) (hz : z ∉ L) : B (t,z) = 0 := by simp [B,ro _ _ hz]
  have ex (t z) : exp (z + B (t,exp z)) = P.F (σ t,exp z) := by
    rw [exp_add, show exp (B (t,exp z)) = R (σ t,exp z) from
      exp_log (slitPlane_ne_zero (hσ _ _))]
    simp [R, exp_ne_zero, mul_div_cancel₀]
  obtain ⟨m,hm⟩ := hl.bddAbove_image (f := fun z => |Real.log ‖z‖|)
    ((continuousOn_id.norm.log (fun z hz => norm_ne_zero_iff.mpr
      (show z ≠ 0 from fun e => h0 (e ▸ hz)))).abs)
  refine ⟨|m|+1,fun p => B (p.1,exp p.2),by positivity,
    cb.comp (continuous_fst.prodMk (continuous_exp.comp continuous_snd)),?_,fun _ => ba _,?_,?_,?_⟩
  · intro t z hz
    apply bo
    intro he
    have h : |Real.log ‖exp z‖| ≤ m := hm (mem_image_of_mem _ he)
    rw [norm_exp,Real.log_exp] at h
    linarith [le_abs_self m]
  · intro ε hε
    have ht := tube (a := a) hl (V := {p | ‖B p‖ < ε}) (fun x _ =>
      (isOpen_lt cb.norm continuous_const).mem_nhds (by simpa only [mem_ofPred_eq,ba,norm_zero] using hε))
    filter_upwards [ht] with t ht'
    intro z
    by_cases hz : exp z ∈ L
    · exact ht' _ hz
    simpa only [bo _ _ hz,norm_zero] using hε
  · intro t z w h
    have he := congrArg exp h
    dsimp only at he h
    rw [ex,ex] at he
    rw [P.inj _ he] at h
    exact add_right_cancel h
  · filter_upwards [eσ] with t ht
    intro z
    simpa only [ht] using ex t z

private def box (M d : ℝ) := {z : ℂ | |z.re| ≤ M ∧ |z.im| ≤ 2*d}

private lemma box_compact (M d : ℝ) : IsCompact (box M d) := by
  apply (isCompact_closedBall (0:ℂ) (M+2*d)).of_isClosed_subset
  · exact (isClosed_le continuous_re.abs continuous_const).inter
      (isClosed_le continuous_im.abs continuous_const)
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact (norm_le_abs_re_add_abs_im _).trans (add_le_add hz.1 hz.2)

private lemma box_inside (M : ℝ) {U : Set ℂ} (hu : IsOpen U)
    (hp : ∀ x : ℝ, exp (x : ℂ) ∈ U) :
    ∃ d : ℝ, 0 < d ∧ 2*d < π ∧ ∀ z ∈ box M d, exp z ∈ U ∩ slitPlane := by
  let g := fun p : ℝ × ℝ => exp ((p.2 : ℂ) + p.1 * I)
  have hv : IsOpen (g ⁻¹' (U ∩ slitPlane)) := (hu.inter isOpen_slitPlane).preimage
    (by unfold g; fun_prop)
  have ht := tube (a := 0) (isCompact_Icc (a := -M) (b := M))
    (V := g ⁻¹' (U ∩ slitPlane)) (fun x _ => hv.mem_nhds (by
      simp only [mem_preimage,g,ofReal_zero,zero_mul,add_zero]
      refine ⟨hp x,?_⟩
      rw [← ofReal_exp]
      exact Or.inl (show 0 < ((Real.exp x : ℝ) : ℂ).re from Real.exp_pos x)))
  obtain ⟨ε,hε,h⟩ := nhds_basis_closedBall.mem_iff.mp ht
  refine ⟨min ε π / 4,by positivity,by linarith [min_le_right ε π,Real.pi_pos],?_⟩
  intro z hz
  have hy : z.im ∈ closedBall (0:ℝ) ε := by
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    linarith [hz.2,min_le_left ε π]
  have he : g (z.im,z.re) = exp z := by simp [g]
  rw [← he]
  exact h hy z.re (abs_le.mp hz.1)

private lemma log_chart {U : Set ℂ} (C : Chart U)
    (hd : 2*d < π) (he : ∀ z ∈ box M d, exp z ∈ U ∩ slitPlane) :
    ∃ D : Chart (box M d), ∀ z, D.f z = C.f (exp z) := by
  refine ⟨⟨C.f ∘ exp, log ∘ C.g,
    C.cf.comp continuous_exp.continuousOn (fun z hz => (he z hz).1),?_,?_,?_⟩,fun _ => rfl⟩
  · intro z hz
    apply (continuousAt_clog _).comp (C.cg _ (he z hz).1)
    rw [C.left _ (he z hz).1]
    exact (he z hz).2
  · intro z hz
    simp only [Function.comp_apply,C.left _ (he z hz).1]
    exact log_exp (by linarith [(abs_le.mp hz.2).1]) (by linarith [(abs_le.mp hz.2).2])
  · intro z hz
    have h := (he z hz).1
    have ho : C.g (C.f (exp z)) ∈ slitPlane := by rw [C.left _ h]; exact (he z hz).2
    filter_upwards [C.right _ h, (C.cg _ h) (isOpen_slitPlane.mem_nhds ho)] with y hy hm
    simp only [Function.comp_apply,exp_log (slitPlane_ne_zero hm),hy]

private lemma along_ray (P : Motion a) {L : Set ℂ} (hl : IsCompact L) (h0 : 0 ∉ L)
    (hf : ∀ t z, z ∉ L → P.F (t,z) = z)
    {U : Set ℂ} (hu : IsOpen U) (C : Chart U) (hp : ∀ x : ℝ, exp (x : ℂ) ∈ U) :
    ∃ Q : Motion a, (∀ t z, z ∉ C.f '' U → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ x : ℝ, Q.F (t,C.f (exp x)) = C.f (P.F (t, exp x)) := by
  obtain ⟨M,D,hm,cd,hs,hda,hb,hi,he⟩ := logarithmic P hl h0 hf
  obtain ⟨d,hd,hd',hu'⟩ := box_inside M hu hp
  obtain ⟨E,hE⟩ := log_chart C hd' hu'
  obtain ⟨σ,cσ,hσ,eσ⟩ := clamp (hb 1 one_pos)
  let B : Motion a := {
    F := fun p => p.2 + D (σ p.1,p.2)
    cont := continuous_snd.add (cd.comp ((cσ.comp continuous_fst).prodMk continuous_snd))
    inj := fun t => hi (σ t)
    init := fun z => by simp [eσ.self_of_nhds,hda]
  }
  have bs (t z) (hz : M ≤ |z.re|) : B.F (t,z) = z := by simp [B,hs _ _ hz]
  have bb (t z) : ‖B.F (t,z) - z‖ ≤ 1 := by simpa [B] using (hσ t z).le
  let G : Motion a := {
    F := compactify d B
    cont := cf_cont hd B bs bb hm
    inj := cf_inj hd B
    init := fun z => by
      dsimp only [compactify]
      split_ifs with h
      · rw [B.init,redo hd h]
      rfl
  }
  have gs (t z) (hz : z ∉ interior (box M d)) : G.F (t,z) = z := by
    apply support_cf hd B bs
    intro h
    exact hz (mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (((isOpen_lt continuous_re.abs continuous_const).inter
        (isOpen_lt continuous_im.abs continuous_const)).mem_nhds h)
          (fun _ he => ⟨he.1.le,he.2.le⟩)))
  obtain ⟨Q,hq,eq⟩ := transport (box_compact _ _) E G gs
  refine ⟨Q,fun t z hz => hq t z ?_,?_⟩
  · rintro ⟨w,hw,rfl⟩
    exact hz ⟨exp w,(hu' _ hw).1,(hE w).symm⟩
  filter_upwards [eσ,he,hb d hd] with t ht et bt
  intro x
  rw [← et]
  by_cases hx : |x| ≤ M
  · have hk : (x : ℂ) ∈ box M d := ⟨hx,by simp; positivity⟩
    have hi' : |(x : ℂ).im| < 2*d := by simp; positivity
    have ex : expand d x = (x : ℂ) := by
      simpa only [flat hd (show |(x : ℂ).im| ≤ d by simpa using hd.le)] using undo hd x
    have eg : G.F (t,x) = (x : ℂ) + D (t,x) := by
      change compactify d B (t,x) = _
      dsimp only [compactify]
      rw [if_pos hi',ex]
      change shrink d ((x : ℂ) + D (σ t,x)) = _
      rw [ht, flat hd (by simpa using (abs_im_le_norm (D (t,x))).trans (bt x).le)]
    rw [← hE, eq t _ hk, eg, hE]
  · rw [hs t x (le_of_not_ge hx),add_zero,hq]
    rintro ⟨z,hz,e⟩
    rw [hE] at e
    have hh := congrArg C.g e
    rw [C.left _ (hu' _ hz).1,C.left _ (hp x)] at hh
    have hh' := congrArg norm hh
    rw [norm_exp,norm_exp,ofReal_re,Real.exp_eq_exp] at hh'
    exact hx (hh' ▸ hz.1)

private def mob (A B v z : ℂ) := A + v / (z-B)

private lemma mob_ne {A B v z : ℂ} (hv : v ≠ 0) (hz : z ≠ B) : mob A B v z ≠ A :=
  fun e => div_ne_zero hv (sub_ne_zero.mpr hz) (add_eq_left.mp e)

private lemma mob_cancel {A B v z : ℂ} (hv : v ≠ 0) (_hz : z ≠ B) :
    mob B A v (mob A B v z) = z := by
  rw [mob,mob,add_sub_cancel_left,div_div_cancel₀ hv,add_sub_cancel]

private lemma mob_cont {A B v z : ℂ} (hz : z ≠ B) : ContinuousAt (mob A B v) z :=
  continuousAt_const.add (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
    (sub_ne_zero.mpr hz))

private def mobChart {K : Set ℂ} (A B v : ℂ) (hv : v ≠ 0) (hb : B ∉ K) : Chart K where
  f := mob A B v
  g := mob B A v
  cf := fun _ hz => (mob_cont (ne_of_mem_of_not_mem hz hb)).continuousWithinAt
  cg := fun _ hz => mob_cont (mob_ne hv (ne_of_mem_of_not_mem hz hb))
  left := fun _ hz => mob_cancel hv (ne_of_mem_of_not_mem hz hb)
  right := by
    intro x hx
    filter_upwards [isOpen_ne.mem_nhds (mob_ne (A := A) hv (ne_of_mem_of_not_mem hx hb))]
      with y hy
    exact mob_cancel hv hy

private lemma local_ray (P : Motion a) {K U : Set ℂ} (hk : IsCompact K)
    (hf : ∀ t z, z ∉ interior K → P.F (t,z) = z)
    (hu : IsOpen U) (A B v : ℂ) (hv : v ≠ 0) (ha : A ∉ K)
    (hn : ∀ z ∈ K, mob B A v z ≠ 0)
    (hp : ∀ x : ℝ, exp x ≠ B ∧ mob A B v (exp x) ∈ U) :
    ∃ Q : Motion a, (∀ t z, z ∉ U → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ x : ℝ, Q.F (t,mob A B v (exp x)) = P.F (t,mob A B v (exp x)) := by
  let C := mobChart B A v hv ha
  obtain ⟨R,hr,er⟩ := transport hk C P hf
  let V := {z | z ≠ B ∧ mob A B v z ∈ U}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    exact fun z hz => inter_mem (isOpen_ne.mem_nhds hz.1) ((mob_cont hz.1) (hu.mem_nhds hz.2))
  let D := mobChart (K := V) A B v hv (fun h => h.1 rfl)
  have h0 : 0 ∉ C.f '' K := by
    rintro ⟨z,hz,h⟩
    exact hn z hz h
  obtain ⟨Q,hq,eq⟩ := along_ray R (hk.image_of_continuousOn C.cf) h0 hr hV D hp
  refine ⟨Q,fun t z hz => hq t z (by rintro ⟨w,hw,rfl⟩; exact hz hw.2),?_⟩
  filter_upwards [eq] with t ht
  intro x
  let z := mob A B v (exp x)
  refine (ht x).trans ?_
  by_cases hz : z ∈ K
  · have h : C.f z = exp x := mob_cancel hv (hp x).1
    have e := er t z hz
    rw [h] at e
    have hm := stable (P.inj t) (U := K) (fun w hw => hf t w
      (fun h' => hw (interior_subset h'))) hz
    rw [e]
    exact C.left _ hm
  have ho : exp x ∉ C.f '' K := by
    rintro ⟨w,hw,e⟩
    apply hz
    change D.f (exp x) ∈ K
    rw [← e,show D.f (C.f w) = w from C.left _ hw]
    exact hw
  rw [hr _ _ ho,hf _ _ (fun h => hz (interior_subset h))]
  rfl

private def line (p v : ℂ) (x : ℝ) := p + v / (x + I)

private lemma x_ne (x : ℝ) : (x : ℂ) + I ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

private lemma line_cont (p v : ℂ) : Continuous (line p v) :=
  continuous_const.add (continuous_const.div (continuous_ofReal.add continuous_const) x_ne)

private lemma line_ne (p : ℂ) {v : ℂ} (hv : v ≠ 0) (x : ℝ) : line p v x ≠ p :=
  fun e => div_ne_zero hv (x_ne _) (add_eq_left.mp e)

private def coord (p v z : ℂ) := (v / (z-p)).re

private lemma coord_cont {p z : ℂ} (v : ℂ) (hz : z ≠ p) : ContinuousAt (coord p v) z :=
  continuous_re.continuousAt.comp ((continuousAt_const (y := v)).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hz))

private lemma coord_line (p : ℂ) {v : ℂ} (hv : v ≠ 0) (x : ℝ) :
    coord p v (line p v x) = x := by
  simp [coord,line,div_div_cancel₀ hv]

private lemma circle_line {p c : ℂ} {s : ℝ} (h : p ∈ sphere c s) (z : ℂ)
    (hz : z ∈ sphere c s) (hne : z ≠ p) :
    line p (2*I*(c-p)) (coord p (2*I*(c-p)) z) = z := by
  let w := z-p
  let u := c-p
  have hw : w ≠ 0 := sub_ne_zero.mpr hne
  have hn : ‖w-u‖ = ‖u‖ := by
    dsimp only [w,u]
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, dist_comm c p,
      mem_sphere.mp h,mem_sphere.mp hz]
  have hh : normSq (w-u) = normSq u := by rw [normSq_eq_norm_sq,normSq_eq_norm_sq,hn]
  have hi : (2*I*u/w).im = 1 := by
    rw [div_im, ← sub_div, div_eq_iff (show normSq w ≠ 0 by rw [normSq_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hw))]
    simp only [normSq_apply,sub_re,sub_im,mul_re,mul_im,I_re,I_im,Complex.re_ofNat,Complex.im_ofNat] at hh ⊢
    linarith
  have e : (coord p (2*I*u) z : ℂ) + I = 2*I*u/w := by
    apply Complex.ext
    · simp [coord,w]
    · simp [hi]
  have hv : 2*I*u ≠ 0 := by
    intro hv
    simp [hv] at hi
  unfold line
  change p + 2*I*u / ((coord p (2*I*u) z : ℂ) + I) = z
  rw [e,div_div_cancel₀ hv]
  exact add_sub_cancel _ _

private lemma ray_parameters (p : ℂ) {v : ℂ} (hv : v ≠ 0) {l u : ℝ} (h : l < u) :
    ∃ B b : ℂ, b ≠ 0 ∧ mob (line p v u) B b 0 = line p v l ∧
      (∀ x : ℝ, exp x ≠ B ∧ mob (line p v u) B b (exp x) ∈ line p v '' Ioo l u) ∧
      ∀ y ∈ Ioo l u, ∃ x : ℝ, mob (line p v u) B b (exp x) = line p v y := by
  let B := -((l : ℂ) + I) / (u + I)
  let b := v * ((u : ℂ) - l) / (u + I)^2
  have hb : b ≠ 0 := div_ne_zero (mul_ne_zero hv (sub_ne_zero.mpr
    (fun e => h.ne' (ofReal_injective e)))) (pow_ne_zero _ (x_ne _))
  have form (t : ℝ) (ht : 0 ≤ t) :
      (t : ℂ) ≠ B ∧ mob (line p v u) B b t = line p v ((l+u*t)/(1+t)) := by
    have ht' : 0 < 1+t := by linarith
    have hn : (1:ℂ) + t ≠ 0 := by exact_mod_cast ht'.ne'
    have den : (l:ℂ)+I + (u+I)*t ≠ 0 := by
      intro e
      have hi := congrArg Complex.im e
      simp at hi
      linarith
    have he : (t:ℂ)-B = ((l:ℂ)+I + (u+I)*t)/(u+I) := by
      unfold B
      field_simp [x_ne]
      ring
    refine ⟨sub_ne_zero.mp (he.symm ▸ div_ne_zero den (x_ne _)),?_⟩
    rw [mob,he,line,line]
    push_cast
    rw [show ((l:ℂ)+u*t)/(1+t)+I = ((l:ℂ)+I + (u+I)*t)/(1+t) by
      field_simp
      ring]
    unfold b
    field_simp [x_ne]
    ring
  refine ⟨B,b,hb,by simpa using (form 0 le_rfl).2,?_,?_⟩
  · intro x
    rw [← ofReal_exp]
    have ht := Real.exp_pos x
    obtain ⟨e,g⟩ := form _ ht.le
    refine ⟨e,_,⟨(lt_div_iff₀ (by positivity : 0 < 1 + Real.exp x)).mpr ?_,
      (div_lt_iff₀ (by positivity : 0 < 1 + Real.exp x)).mpr ?_⟩,g.symm⟩
    · nlinarith
    · linarith
  · intro y hy
    let t := (y-l)/(u-y)
    have ht : 0 < t := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
    refine ⟨Real.log t,?_⟩
    rw [← ofReal_exp,Real.exp_log ht,(form t ht.le).2]
    congr 1
    apply (div_eq_iff (by positivity : 1+t ≠ 0)).mpr
    have he : t*(u-y) = y-l := div_mul_cancel₀ _ (sub_pos.mpr hy.2).ne'
    linarith

private lemma line_circle {p c : ℂ} {s : ℝ} (h : p ∈ sphere c s) (x : ℝ) :
    line p (2*I*(c-p)) x ∈ sphere c s := by
  have e : line p (2*I*(c-p)) x - c = (I-x)/(x+I)*(c-p) := by
    unfold line
    field_simp [x_ne]
    ring
  have ee : ‖I-x‖ = ‖(x:ℂ)+I‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← normSq_eq_norm_sq,← normSq_eq_norm_sq]
    simp [normSq_apply]
  rw [mem_sphere,dist_eq_norm,e,norm_mul,norm_div,ee,div_self (norm_ne_zero_iff.mpr
    (x_ne x)),one_mul,← dist_eq_norm,dist_comm]
  exact mem_sphere.mp h

/-- The compact moving set in one component fits between stationary endpoints. -/
private lemma interval_room {A W : Set ℝ} (hk : IsCompact A) (hw : IsOpen W)
    (ha : A ⊆ W) {x : ℝ} (hx : x ∈ A) :
    ∃ l u : ℝ, l < u ∧ l ∉ A ∧ u ∉ A ∧ Ioo l u ⊆ connectedComponentIn W x ∧
      A ∩ connectedComponentIn W x ⊆ Ioo l u := by
  let C := connectedComponentIn W x
  have hc : IsOpen C := hw.connectedComponentIn
  have hn : (A ∩ C).Nonempty := ⟨x,hx,mem_connectedComponentIn (ha hx)⟩
  have hkc : IsCompact (A ∩ C) := by
    have he : A ∩ C = A ∩ closure C := by
      refine Subset.antisymm (inter_subset_inter_right _ subset_closure) ?_
      rintro y ⟨hy,hc'⟩
      obtain ⟨z,hz,hzy⟩ := mem_closure_iff.mp hc' (connectedComponentIn W y)
        hw.connectedComponentIn (mem_connectedComponentIn (ha hy))
      have e : connectedComponentIn W y = C :=
        (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzy).symm
      exact ⟨hy,e ▸ mem_connectedComponentIn (ha hy)⟩
    rw [he]
    exact hk.inter_right isClosed_closure
  obtain ⟨m,hm,hle⟩ := hkc.exists_isMinOn hn continuousOn_id
  obtain ⟨n,hn',hge⟩ := hkc.exists_isMaxOn hn continuousOn_id
  obtain ⟨l,_,hl,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.mem_nhds hm.2)
  obtain ⟨_,u,hu,ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.mem_nhds hn'.2)
  obtain ⟨l',hll,hlm⟩ := exists_between hl.1
  obtain ⟨u',hnu,huu⟩ := exists_between hu.2
  have hl' : l' ∈ C := hs ⟨hll,hlm.trans hl.2⟩
  have hu' : u' ∈ C := ht ⟨hu.1.trans hnu,huu⟩
  have hmn : m ≤ n := hle hn'
  refine ⟨l',u',hlm.trans (hmn.trans_lt hnu),fun h => hlm.not_ge (hle ⟨h,hl'⟩),
    fun h => hnu.not_ge (hge ⟨h,hu'⟩),?_,fun z hz =>
      ⟨hlm.trans_le (hle hz), lt_of_le_of_lt (hge hz) hnu⟩⟩
  exact Ioo_subset_Icc_self.trans (isPreconnected_connectedComponentIn.ordConnected.out hl' hu')

private def region (p v : ℂ) (U : Set ℂ) (T : Set ℝ) :=
  {z | z ∈ U ∧ z ≠ p ∧ coord p v z ∈ T}

private lemma region_open (p v : ℂ) {U : Set ℂ} {T : Set ℝ}
    (hu : IsOpen U) (ht : IsOpen T) : IsOpen (region p v U T) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (hu.mem_nhds hz.1) (inter_mem (isOpen_ne.mem_nhds hz.2.1)
    ((coord_cont v hz.2.1) (ht.mem_nhds hz.2.2)))

private lemma one_sector (P : Motion a) {K U : Set ℂ} (hk : IsCompact K)
    (hf : ∀ t z, z ∉ interior K → P.F (t,z) = z)
    (hu : IsOpen U) (p : ℂ) {v : ℂ} (hv : v ≠ 0)
    (ha : line p v ⁻¹' K ⊆ line p v ⁻¹' U) (hpk : p ∉ K)
    {x : ℝ} (hx : line p v x ∈ K) :
    let T := connectedComponentIn (line p v ⁻¹' U) x
    ∃ Q : Motion a, (∀ t z, z ∉ region p v U T → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ y ∈ T, Q.F (t,line p v y) = P.F (t,line p v y) := by
  let T := connectedComponentIn (line p v ⁻¹' U) x
  have hw := hu.preimage (line_cont p v)
  have hc : IsCompact (line p v ⁻¹' K) := by
    apply (hk.image_of_continuousOn (f := coord p v) (fun z hz =>
      (coord_cont v (ne_of_mem_of_not_mem hz hpk)).continuousWithinAt)).of_isClosed_subset
      (hk.isClosed.preimage (line_cont p v))
    exact fun y hy => ⟨_,hy,coord_line p hv y⟩
  obtain ⟨l,u,hlu,hl,hur,hs,he⟩ := interval_room hc hw ha (x := x) hx
  obtain ⟨B,b,hb,hz,hi,ho⟩ := ray_parameters p hv hlu
  have hn (z) (hzk : z ∈ K) : mob B (line p v u) b z ≠ 0 := by
    intro h
    have e := mob_cancel (A := B) hb (show z ≠ line p v u from ne_of_mem_of_not_mem hzk hur)
    rw [h,hz] at e
    exact hl (show line p v l ∈ K by rwa [e])
  let V := region p v U T
  -- Restrict the support to the open arc, including in the transverse direction.
  let W := region p v U (Ioo l u)
  have hi' (r : ℝ) : exp r ≠ B ∧ mob (line p v u) B b (exp r) ∈ W := by
    obtain ⟨h,y,hy,e⟩ := hi r
    rw [← e]
    exact ⟨h,connectedComponentIn_subset (line p v ⁻¹' U) x (hs hy),line_ne p hv y,
      by rwa [coord_line p hv]⟩
  obtain ⟨Q,hq,eq⟩ := local_ray P hk hf (region_open p v hu isOpen_Ioo) _ _ _ hb hur hn hi'
  have hsub : W ⊆ V := fun _ h => ⟨h.1,h.2.1,hs h.2.2⟩
  refine ⟨Q,fun t z hz' => hq t z (fun h => hz' (hsub h)),?_⟩
  filter_upwards [eq] with t ht'
  intro y hy
  by_cases h : y ∈ Ioo l u
  · obtain ⟨r,hr⟩ := ho y h
    rw [← hr,ht']
  have hyk : line p v y ∉ K := fun h' => h (he ⟨h',hy⟩)
  rw [hf _ _ (fun h' => hyk (interior_subset h'))]
  exact hq _ _ (fun h' => h (by simpa only [coord_line p hv] using h'.2.2))

private def Motion.mul (P Q : Motion a) : Motion a where
  F := fun p => P.F (p.1,Q.F p)
  cont := P.cont.comp (continuous_fst.prodMk Q.cont)
  inj := fun t => (P.inj t).comp (Q.inj t)
  init := fun z => by rw [Q.init,P.init]

private lemma sectors (P : Motion a) {K U : Set ℂ} (hk : IsCompact K)
    (hf : ∀ t z, z ∉ interior K → P.F (t,z) = z)
    (hu : IsOpen U) (p : ℂ) {v : ℂ} (hv : v ≠ 0)
    (ha : line p v ⁻¹' K ⊆ line p v ⁻¹' U) (hpk : p ∉ K)
    (S : Finset ℝ) (hs : ∀ x ∈ S, line p v x ∈ K) :
    let T := ⋃ x ∈ S, connectedComponentIn (line p v ⁻¹' U) x
    ∃ Q : Motion a, (∀ t z, z ∉ region p v U T → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ y ∈ T, Q.F (t,line p v y) = P.F (t,line p v y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨⟨Prod.snd,continuous_snd,fun _ => Function.injective_id,fun _ => rfl⟩,
      fun _ _ _ => rfl,Eventually.of_forall (by simp)⟩
  | @insert x S _ ih =>
    let W := line p v ⁻¹' U
    let C := connectedComponentIn W x
    let T := ⋃ z ∈ S, connectedComponentIn W z
    obtain ⟨Q,hq,eq⟩ := ih (fun y hy => hs _ (Finset.mem_insert_of_mem hy))
    have e : (⋃ z ∈ insert x S, connectedComponentIn W z) = C ∪ T := by
      simp [C,T]
    change ∃ Q : Motion a, (∀ t z, z ∉ region p v U (⋃ z ∈ insert x S, connectedComponentIn W z) →
      Q.F (t,z) = z) ∧ ∀ᶠ t in 𝓝 a, ∀ y ∈ (⋃ z ∈ insert x S, connectedComponentIn W z),
        Q.F (t,line p v y) = P.F (t,line p v y)
    rw [e]
    by_cases h : C ⊆ T
    · rw [union_eq_self_of_subset_left h]
      exact ⟨Q,hq,eq⟩
    have hd : Disjoint C T := by
      rw [disjoint_left]
      intro y hy ht
      obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp ht
      have ee : C = connectedComponentIn W z :=
        (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hyz).symm
      exact h (fun r hr => mem_iUnion₂.mpr ⟨z,hz,ee ▸ hr⟩)
    obtain ⟨R,hr,er⟩ := one_sector P hk hf hu p hv ha hpk (hs _ (Finset.mem_insert_self _ _))
    refine ⟨R.mul Q,?_,?_⟩
    · intro t z hz
      change R.F (t,Q.F (t,z)) = z
      rw [hq _ _ (fun he => hz ⟨he.1,he.2.1,.inr he.2.2⟩)]
      exact hr _ _ (fun he => hz ⟨he.1,he.2.1,.inl he.2.2⟩)
    filter_upwards [eq,er] with t hqt hrt
    intro y hy
    change R.F (t,Q.F (t,line p v y)) = _
    rcases hy with hy|hy
    · rw [hq _ _ (fun he => disjoint_left.mp hd hy
        (by simpa only [coord_line p hv] using he.2.2))]
      exact hrt _ hy
    have hyw : y ∈ W := by
      obtain ⟨z,_,he⟩ := mem_iUnion₂.mp hy
      exact connectedComponentIn_subset _ _ he
    have him : Q.F (t,line p v y) ∈ region p v U T :=
      stable (Q.inj t) (hq t) ⟨hyw,line_ne p hv y,by rwa [coord_line p hv]⟩
    exact (hr _ _ (fun he => disjoint_left.mp hd he.2.2 him.2.2)).trans (hqt y hy)

private lemma cut_pole (P : Motion a) {K U : Set ℂ} (hk : IsCompact K)
    (hf : ∀ t z, z ∉ interior K → P.F (t,z) = z)
    (hu : IsOpen U) {p c : ℂ} {s : ℝ} (hpos : 0 < s)
    (hp : p ∈ sphere c s) (hpk : p ∉ K) (ha : sphere c s ∩ K ⊆ U) :
    ∃ Q : Motion a, (∀ t z, z ∉ U → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ z ∈ sphere c s, Q.F (t,z) = P.F (t,z) := by
  let v := 2*I*(c-p)
  have hv : v ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (sub_ne_zero.mpr
    (dist_pos.mp (by rw [dist_comm,mem_sphere.mp hp]; exact hpos)))
  let W := line p v ⁻¹' U
  let A := line p v ⁻¹' K
  have hw : IsOpen W := hu.preimage (line_cont p v)
  have hc : IsCompact A := by
    apply (hk.image_of_continuousOn (f := coord p v) (fun z hz =>
      (coord_cont v (ne_of_mem_of_not_mem hz hpk)).continuousWithinAt)).of_isClosed_subset
      (hk.isClosed.preimage (line_cont p v))
    exact fun y hy => ⟨_,hy,coord_line p hv y⟩
  have hs : A ⊆ W := fun x hx => ha ⟨line_circle hp x,hx⟩
  have cov : A ⊆ ⋃ x ∈ A, connectedComponentIn W x :=
    fun x hx => mem_iUnion₂.mpr ⟨x,hx,mem_connectedComponentIn (hs hx)⟩
  obtain ⟨S,sub,fin,h⟩ := hc.elim_finite_subcover_image (fun _ _ => hw.connectedComponentIn) cov
  obtain ⟨Q,hq,eq⟩ := sectors P hk hf hu p hv hs hpk fin.toFinset
    (fun _ hx => sub (fin.mem_toFinset.mp hx))
  refine ⟨Q,fun t z hz => hq _ _ (fun he => hz he.1),?_⟩
  filter_upwards [eq] with t ht
  intro z hz
  by_cases e : z = p
  · subst z
    exact (hq t p (fun he => he.2.1 rfl)).trans
      (hf _ _ (fun he => hpk (interior_subset he))).symm
  have hz' : line p v (coord p v z) = z := circle_line hp z hz e
  by_cases hy : coord p v z ∈ ⋃ x ∈ fin.toFinset, connectedComponentIn W x
  · simpa only [hz'] using ht _ hy
  have hn : z ∉ K := by
    intro he
    have hh : coord p v z ∈ A := show line p v (coord p v z) ∈ K by rwa [hz']
    obtain ⟨x,hx,he'⟩ := mem_iUnion₂.mp (h hh)
    exact hy (mem_iUnion₂.mpr ⟨x,fin.mem_toFinset.mpr hx,he'⟩)
  exact (hq _ _ (fun he => hy he.2.2)).trans (hf _ _ (fun he => hn (interior_subset he))).symm

private def radius (R k x : ℝ) := x + k * (max R x - R)

private def stretch (c : ℂ) (R k : ℝ) (z : ℂ) :=
  c + (radius R k (max R (dist z c)) / max R (dist z c)) • (z - c)

private lemma st_cont (c : ℂ) {R : ℝ} (hr : 0 < R) (k : ℝ) :
    Continuous (stretch c R k) := by
  unfold stretch radius
  exact continuous_const.add ((Continuous.div (by fun_prop) (by fun_prop)
    (fun z => (hr.trans_le (le_max_left R (dist z c))).ne')).smul
      (continuous_id.sub continuous_const))

private lemma st_fixed {c z : ℂ} {R : ℝ} (hr : 0 < R) (k : ℝ)
    (h : dist z c ≤ R) : stretch c R k z = z := by
  rw [stretch,max_eq_left h,radius,max_self,sub_self,mul_zero,add_zero,div_self hr.ne',
    one_smul,add_sub_cancel]

private lemma st_rad {c z : ℂ} {R k : ℝ} (hr : 0 < R) (hk : 0 < 1+k)
    (h : R ≤ dist z c) :
    R ≤ dist (stretch c R k z) c ∧ dist (stretch c R k z) c = radius R k (dist z c) := by
  have hb : R ≤ radius R k (dist z c) := by
    rw [radius,max_eq_right h]
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr h)]
  have hd := hr.trans_le h
  have he : dist (stretch c R k z) c = radius R k (dist z c) := by
    rw [stretch,max_eq_right h,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (div_pos (hr.trans_le hb) hd).le,← dist_eq_norm,div_mul_cancel₀ _ hd.ne']
  exact ⟨he.symm ▸ hb,he⟩

private lemma st_cancel {R k l : ℝ} (hr : 0 < R) (hk : 0 < 1+k)
    (hl : (1+l)*(1+k) = 1) (c z : ℂ) :
    stretch c R l (stretch c R k z) = z := by
  rcases le_total (dist z c) R with hx|hx
  · rw [st_fixed hr _ hx,st_fixed hr _ hx]
  obtain ⟨hh,e⟩ := st_rad hr hk hx
  have hrad : radius R l (radius R k (dist z c)) = dist z c := by
    have he : R ≤ radius R k (dist z c) := hh.trans_eq e
    rw [radius,max_eq_right he,radius,max_eq_right hx]
    linarith [congrArg (fun a : ℝ => a*(dist z c - R)) hl]
  have hp : 0 < radius R k (dist z c) := hr.trans_le (hh.trans_eq e)
  rw [stretch,max_eq_right hh,e,hrad,stretch,max_eq_right hx,add_sub_cancel_left,smul_smul,
    div_mul_div_cancel₀ hp.ne',div_self (hr.trans_le hx).ne',one_smul,add_sub_cancel]

/-- Without a protected patch, conjugate by a radial stretch outside an inner collar. -/
private lemma radial_cut (P : Motion a) (c : ℂ) {s u r : ℝ} (hs : 0 < s) (hu : s < u)
    (hf : ∀ t z, z ∉ ball c r → P.F (t,z) = z) :
    ∃ Q : Motion a, (∀ t z, z ∈ sphere c u → Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ z ∈ sphere c s, Q.F (t,z) = P.F (t,z) := by
  let R := (s+u)/2
  have hr : 0 < R := by unfold R; linarith
  have hsr : s < R := by unfold R; linarith
  have hru : R < u := by unfold R; linarith
  let k := |r| / (u-R)
  let l := (1+k)⁻¹ - 1
  have hk : 0 < 1+k := add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (abs_nonneg _) (sub_nonneg.mpr hru.le))
  have he : 1+l = (1+k)⁻¹ := by unfold l; ring
  have hl : (1+l)*(1+k) = 1 := by rw [he,inv_mul_cancel₀ hk.ne']
  let F := stretch c R k
  let G := stretch c R l
  have hg : Function.LeftInverse G F := st_cancel hr hk hl c
  have hi : Function.LeftInverse F G := st_cancel hr (he.symm ▸ inv_pos.mpr hk)
    ((mul_comm _ _).trans hl) c
  let Q : Motion a := {
    F := fun p => G (P.F (p.1,F p.2))
    cont := (st_cont c hr l).comp (P.cont.comp
      (continuous_fst.prodMk ((st_cont c hr k).comp continuous_snd)))
    inj := fun t => hi.injective.comp ((P.inj t).comp hg.injective)
    init := by intro z; rw [P.init,hg z]
  }
  refine ⟨Q,?_,?_⟩
  · intro t z hz
    have h := mem_sphere.mp hz
    have e : dist (F z) c = u + |r| := by
      rw [show dist (F z) c = _ from (st_rad hr hk (hru.le.trans_eq h.symm)).2,h,radius,
        max_eq_right hru.le,show k*(u-R) = |r| from div_mul_cancel₀ _ (sub_pos.mpr hru).ne']
    change G (P.F (t,F z)) = z
    rw [hf _ _ (mt mem_ball.mp (by linarith [le_abs_self r])),hg z]
  have ht := tube (a := a) (isCompact_sphere c s) (V := P.F ⁻¹' ball c R)
    (fun z hz => (isOpen_ball.preimage P.cont).mem_nhds (by
      rw [mem_preimage,P.init,mem_ball,mem_sphere.mp hz]; exact hsr))
  filter_upwards [ht] with t ht'
  intro z hz
  change stretch c R l (P.F (t,stretch c R k z)) = _
  rw [st_fixed hr k ((mem_sphere.mp hz).le.trans hsr.le),st_fixed hr l (mem_ball.mp (ht' z hz)).le]

private lemma pole_exists {c y : ℂ} {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hy : dist y c = s+d) :
    ∃ p ∈ sphere c s, dist p y < 3*d := by
  have hp : 0 < s+d := by positivity
  let k := s/(s+d)
  have hk : 0 < k := div_pos hs hp
  have he : k*(s+d) = s := div_mul_cancel₀ _ hp.ne'
  have hl : k < 1 := (div_lt_one hp).mpr (by linarith)
  refine ⟨c+k • (y-c),?_,?_⟩
  · rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg hk.le,← dist_eq_norm,hy,he]
  rw [dist_comm,dist_eq_norm,show y - (c+k • (y-c)) = (1-k) • (y-c) by module,
    norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hl.le),← dist_eq_norm,hy]
  linarith

private lemma complex_cut {ι : Type} (S : Finset ι) (Y : ι → ℂ) (P : Motion a)
    (c : ℂ) {s d r : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hy : ∀ i ∈ S, dist (Y i) c = s+d)
    (hf : ∀ t z, z ∉ ball c r → P.F (t,z) = z)
    (hp : ∀ t, ∀ i ∈ S, ∀ z ∈ ball (Y i) (4*d), P.F (t,z) = z) :
    ∃ Q : Motion a, (∀ t z, z ∈ sphere c (s+2*d) → Q.F (t,z) = z) ∧
      (∀ t, ∀ i ∈ S, ∀ z ∈ ball (Y i) (2*d), Q.F (t,z) = z) ∧
      ∀ᶠ t in 𝓝 a, ∀ z ∈ sphere c s, Q.F (t,z) = P.F (t,z) := by
  rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
  · obtain ⟨Q,ho,he⟩ := radial_cut P c hs (show s < s+2*d by linarith) hf
    exact ⟨Q,ho,by simp [h],he⟩
  let K := closedBall c (r+1) ∩ ⋂ j ∈ S, (ball (Y j) (3*d))ᶜ
  let U := ball c (s+2*d) ∩ ⋂ j ∈ S, (closedBall (Y j) (2*d))ᶜ
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isOpen_ball.isClosed_compl)
  have hu : IsOpen U := isOpen_ball.inter (isOpen_biInter_finset
    fun _ _ => isClosed_closedBall.isOpen_compl)
  have ha : sphere c s ∩ K ⊆ U := by
    rintro z ⟨hz,_,hz'⟩
    refine ⟨mem_ball.mpr (by linarith [mem_sphere.mp hz]),mem_iInter₂.mpr ?_⟩
    intro j hj h
    exact mem_iInter₂.mp hz' j hj (mem_ball.mpr (by linarith [mem_closedBall.mp h]))
  have fix (t z) (hz : z ∉ interior K) : P.F (t,z) = z := by
    by_contra ne
    have hzc : z ∈ ball c r := Classical.byContradiction fun h => ne (hf t z h)
    have hm : z ∈ ball c (r+1) ∩ ⋂ j ∈ S, (closedBall (Y j) (3*d))ᶜ := by
      refine ⟨ball_subset_ball (by linarith : r ≤ r+1) hzc,mem_iInter₂.mpr ?_⟩
      intro j hj h
      exact ne (hp t j hj z (mem_ball.mpr (by linarith [mem_closedBall.mp h])))
    apply hz
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset ((isOpen_ball.inter (isOpen_biInter_finset
      fun _ _ => isClosed_closedBall.isOpen_compl)).mem_nhds hm) ?_
    rintro w ⟨hw,h'⟩
    exact ⟨ball_subset_closedBall hw,mem_iInter₂.mpr fun j hj h =>
      mem_iInter₂.mp h' j hj (ball_subset_closedBall h)⟩
  obtain ⟨p,hpc,hpi⟩ := pole_exists hs hd (hy i hi)
  have hpk : p ∉ K := fun h => mem_iInter₂.mp h.2 i hi (mem_ball.mpr hpi)
  obtain ⟨Q,hq,he⟩ := cut_pole P hk fix hu hs hpc hpk ha
  refine ⟨Q,fun t z hz => hq t z (fun h =>
    (mem_ball.mp h.1).ne (mem_sphere.mp hz)),?_,he⟩
  exact fun t j hj z hz => hq t z (fun h => mem_iInter₂.mp h.2 j hj (ball_subset_closedBall hz))

end BandCut

open BandCut

theorem mo_41610_c2_r1_h2 : OMA.R_mo_41610_c2_R1.H2 := by
  let E := EuclideanSpace ℝ (Fin 2)
  intro c r d hd hdr S hs a P cp pa po pe s u A
  let e := Complex.orthonormalBasisOneI.repr
  obtain ⟨σ,cσ,hσ,eσ⟩ := clamp pe
  let B : Motion a := {
    F := fun z => e.symm (P (σ z.1) (e z.2))
    cont := e.symm.continuous.comp (cp.comp
      ((cσ.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))
    inj := fun t => e.symm.injective.comp ((P (σ t)).injective.comp e.injective)
    init := by
      intro z
      rw [eσ.self_of_nhds,pa]
      exact e.symm_apply_apply _
  }
  have hy (y) (h : y ∈ S) : dist (e.symm y) (e.symm c) = s+d := by
    rw [e.symm.isometry.dist_eq,mem_sphere.mp (hs _ h)]
    unfold s
    ring
  have hf (t : ℝ) (z : ℂ) (h : z ∉ ball (e.symm c) r) : B.F (t,z) = z := by
    have hn : e z ∉ ball c r := by
      rw [mem_ball,← e.symm.isometry.dist_eq,e.symm_apply_apply]
      exact h
    exact (congrArg e.symm (po (σ t) hn)).trans (e.symm_apply_apply z)
  have hp (t : ℝ) (y) (h : y ∈ S) (z : ℂ) (hz : z ∈ ball (e.symm y) (4*d)) :
      B.F (t,z) = z := by
    have hm : e z ∈ ball y (4*d) := by
      rw [mem_ball,← e.symm.isometry.dist_eq,e.symm_apply_apply]
      exact hz
    exact (congrArg e.symm (hσ t y h hm)).trans (e.symm_apply_apply z)
  obtain ⟨Q,ho,hp',he⟩ := complex_cut S e.symm B (e.symm c)
    (show 0 < s by unfold s; linarith) hd hy hf hp
  let F := fun z : ℝ × E => e (Q.F (z.1,e.symm z.2))
  have cf : Continuous F := e.continuous.comp (Q.cont.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  refine ⟨_,(he.and eσ : ∀ᶠ t in 𝓝 a, _),F,cf.continuousOn,?_,?_⟩
  · intro x _
    unfold F
    rw [Q.init,e.apply_symm_apply]
  rintro t ⟨ht,ht'⟩
  refine ⟨(e.injective.comp ((Q.inj t).comp e.symm.injective)).injOn,?_,?_,?_⟩
  · intro x hx
    have h : e.symm x ∈ sphere (e.symm c) s := by rwa [mem_sphere,e.symm.isometry.dist_eq]
    change e (Q.F (t,e.symm x)) = _
    rw [ht _ h]
    change e (e.symm (P (σ t) (e (e.symm x)))) = _
    rw [e.apply_symm_apply,e.apply_symm_apply,ht']
  · intro x hx
    have h : e.symm x ∈ sphere (e.symm c) (s+2*d) := by
      rw [mem_sphere,e.symm.isometry.dist_eq,mem_sphere.mp hx]
      unfold s u
      ring
    exact (congrArg e (ho t _ h)).trans (e.apply_symm_apply _)
  · intro y hy' x hx
    have h : e.symm x ∈ ball (e.symm y) (2*d) := by
      rw [mem_ball,e.symm.isometry.dist_eq]
      exact hx.2
    exact (congrArg e (hp' t y hy' _ h)).trans (e.apply_symm_apply _)

end

end -- mo-41610-c2.R1.H2.lean

theorem OMA.solution : type_of% @OMA.S_mo_41610_c2.main :=
  OMA.R_mo_41610_c2_R1.main
    mo_41610_c2_r1_h1
    mo_41610_c2_r1_h2
