import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1
import Mathlib

-- Credit: @Qwert-ly

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical
open OMA.S_arxiv_2611_16672_c2

namespace FlatSeparator

variable {n : ℕ}

private def axis (i : Fin n) : Space n := fun j => if i = j then 1 else 0

private lemma axis_le (i : Fin n) : ‖axis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : i = j <;> simp [axis, h]

private lemma expand (l : Space n →L[ℝ] ℝ) (v : Space n) :
    l v = ∑ i, v i * l (axis i) := by
  have e : ∑ i, v i • axis i = v := by
    ext j
    simp [Finset.sum_apply, axis, mul_ite]
  calc
    l v = l (∑ i, v i • axis i) := congrArg l e.symm
    _ = _ := by simp

private def dir (v : Space n) (f : Space n → ℝ) (x : Space n) :=
  fderiv ℝ f x v

private lemma smoothDir {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (v : Space n) :
    ContDiff ℝ ∞ (dir v f) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact h.clm_apply contDiff_const

private lemma line (x v : Space n) (t : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

private lemma mv {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (x v : Space n) :
    ∃ t ∈ Ioo (0 : ℝ) 1, f (x + v) - f x = dir v f (x + t • v) := by
  let g (r : ℝ) := f (x + r • v)
  have d (r : ℝ) : HasDerivAt g (dir v f (x + r • v)) r :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (line x v r)
  have dg : Differentiable ℝ g := fun r => (d r).differentiableAt
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope g zero_lt_one dg.continuous.continuousOn
    dg.differentiableOn
  refine ⟨t, ht, ?_⟩
  rw [(d t).deriv] at e
  simpa [g] using e.symm

private lemma step_le (x v : Space n) {r : ℝ} (hr : 0 ≤ r) :
    dist (x + r • v) x = r * ‖v‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

private lemma boundBall {E F : Type} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {g : E → F} (hg : Continuous g) (x : E) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, dist y x ≤ r → ‖g y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩

private def Flat (K : Set (Space n)) (f : Space n → ℝ) : Prop :=
  ∀ x ∈ K, ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, |f y| ≤ C * dist y x ^ (m + 1)

variable {K : Set (Space n)} {f : Space n → ℝ}

private lemma vanish (h : Flat K f) {x : Space n} (hx : x ∈ K) : f x = 0 := by
  obtain ⟨_, b⟩ := h x hx 0
  have he : |f x| ≤ 0 := by simpa using b.self_of_nhds
  exact abs_eq_zero.mp (le_antisymm he (abs_nonneg _))

private lemma segmentBound {g : Space n → ℝ} (hg : ContDiff ℝ ∞ g) (x : Space n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y w, dist y x ≤ 1 → ‖w‖ ≤ 1 →
      |g (y + w) - g y| ≤ M * ‖w‖ := by
  have d : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  obtain ⟨M, hM, b⟩ := boundBall d.continuous x 2
  refine ⟨M, hM, ?_⟩
  intro y w hy hw
  obtain ⟨t, ht, e⟩ := mv hg y w
  have h : dist (y + t • w) x ≤ 2 := by
    apply (dist_triangle _ y _).trans
    rw [step_le _ _ ht.1.le]
    linarith only [hy, hw, mul_le_of_le_one_left (norm_nonneg w) ht.2.le]
  rw [e, dir, ← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (b _ h) (norm_nonneg _))

private lemma fill {g q : Space n → ℝ} [Nonempty (Fin n)] (x : Space n)
    (cg : Continuous g) (cq : Continuous q)
    (b : ∀ᶠ y in 𝓝 x, y ≠ x → g y ≤ q y) : ∀ᶠ y in 𝓝 x, g y ≤ q y := by
  have bp : ∀ᶠ y in 𝓝[≠] x, g y ≤ q y := by
    filter_upwards [b.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h hy
    exact h hy
  have bx := le_of_tendsto_of_tendsto ((cg.tendsto x).mono_left nhdsWithin_le_nhds)
    ((cq.tendsto x).mono_left nhdsWithin_le_nhds) bp
  filter_upwards [b] with y hy
  by_cases e : y = x
  · subst y; exact bx
  exact hy e

-- A difference of step d^(m+1) costs m+1 powers of d.
private lemma flatAxis (hf : ContDiff ℝ ∞ f) (h : Flat K f) (i : Fin n) :
    Flat K (dir (axis i) f) := by
  intro x hx m
  let p := m + 1
  let v := axis i
  have hv : ‖v‖ ≤ 1 := axis_le i
  obtain ⟨M, hM, b⟩ := segmentBound (smoothDir hf v) x
  obtain ⟨C, hC⟩ := h x hx (m + p)
  have aux : ∀ᶠ z in 𝓝 x, |f z| ≤ |C| * dist z x ^ (p + p) := by
    filter_upwards [hC] with z hz
    rw [show m + p + 1 = p + p by unfold p; omega] at hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  refine ⟨|C| * (2 ^ (p + p) + 1) + M, ?_⟩
  let : Nonempty (Fin n) := ⟨i⟩
  refine fill x (smoothDir hf (axis i)).continuous.abs ?_ ?_
  · fun_prop
  let a (y : Space n) := dist y x ^ p
  have ca : Continuous a := by unfold a; fun_prop
  have ht : Tendsto (fun y => y + a y • v) (𝓝 x) (𝓝 x) := by
    have ct : Continuous (fun y => y + a y • v) := by fun_prop
    simpa [a, p] using ct.tendsto x
  filter_upwards [aux, ht.eventually aux, ball_mem_nhds x zero_lt_one] with y hy hz hd
  change dist y x < 1 at hd
  intro he
  have ha : 0 < a y := pow_pos (dist_pos.mpr he) _
  have had : a y ≤ dist y x := by
    unfold a p
    rw [pow_succ]
    exact mul_le_of_le_one_left dist_nonneg (pow_le_one₀ dist_nonneg hd.le)
  have hw : ‖a y • v‖ ≤ a y := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le hv
  have hdist : dist (y + a y • v) x ≤ 2 * dist y x := by
    apply (dist_triangle _ y _).trans
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith only [hw, had]
  obtain ⟨t, ht', e⟩ := mv hf y (a y • v)
  let w := t • a y • v
  have hw' : ‖w‖ ≤ a y := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht'.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht'.2.le).trans hw
  have hb := (b y w hd.le (hw'.trans (had.trans hd.le))).trans
    (mul_le_mul_of_nonneg_left hw' hM)
  have hh : a y * |dir v f (y + w)| ≤ |C| * (2 ^ (p + p) + 1) * (a y) ^ 2 := by
    change _ = fderiv ℝ f (y + w) (a y • v) at e
    rw [map_smul, smul_eq_mul] at e
    change _ = a y * dir v f (y + w) at e
    rw [← abs_of_pos ha, ← abs_mul, ← e, abs_of_pos ha]
    apply (abs_sub _ _).trans
    calc
      _ ≤ |C| * (2 * dist y x) ^ (p + p) + |C| * dist y x ^ (p + p) :=
        add_le_add (hz.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ dist_nonneg hdist _) (abs_nonneg _))) hy
      _ = _ := by rw [mul_pow, pow_add (dist y x)]; unfold a; ring
  change |dir v f y| ≤ (|C| * (2 ^ (p + p) + 1) + M) * a y
  have sub := (abs_sub_abs_le_abs_sub (dir v f y) (dir v f (y + w))).trans
    (by rw [abs_sub_comm]; exact hb : |dir v f y - dir v f (y + w)| ≤ M * a y)
  apply le_of_mul_le_mul_left _ ha
  linarith only [hh, mul_le_mul_of_nonneg_left sub ha.le]

-- Uniformity is obtained only after taking derivatives pointwise.
private lemma uniformFlat (hK : IsCompact K) (m : ℕ) (hf : ContDiff ℝ ∞ f) (h : Flat K f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y, dist y x ≤ 1 → |f y| ≤ C * dist y x ^ m := by
  induction m generalizing f with
  | zero =>
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Space n)
    obtain ⟨C, hC, b⟩ := boundBall hf.continuous 0 (1 + R)
    refine ⟨C, hC, ?_⟩
    intro x hx y hy
    rw [pow_zero, mul_one, ← Real.norm_eq_abs]
    exact b y ((dist_triangle _ x _).trans (add_le_add hy (hR hx)))
  | succ m ih =>
    choose C hC b using fun i : Fin n =>
      ih (f := dir (axis i) f) (smoothDir hf (axis i)) (flatAxis hf h i)
    refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, ?_⟩
    intro x hx y hy
    obtain ⟨t, ht, e⟩ := mv hf x (y - x)
    rw [show x + (y - x) = y by abel, vanish h hx, sub_zero] at e
    let z := x + t • (y - x)
    have hz : dist z x ≤ dist y x := by
      unfold z
      rw [step_le _ _ ht.1.le, dist_eq_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    rw [e, dir, expand, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have hi : |(y - x) i| ≤ dist y x := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (y - x) i
    rw [abs_mul]
    calc
      _ ≤ dist y x * (C i * dist y x ^ m) :=
        mul_le_mul hi ((b i x hx z (hz.trans hy)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hz m) (hC i)))
          (abs_nonneg _) dist_nonneg
      _ = _ := by rw [pow_succ]; ring

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

-- Near x outside K, use a fixed smooth profile with a bounded parameter.
-- Differentiation replaces the profile and increases the exponent by one.
private def Model (K : Set (Space n)) (p : Space n → ℝ)
    (Q : P × Space n → ℝ) (j : ℕ) (R : ℝ) : Prop :=
  ∀ x ∉ K, ∃ (u : P) (t : ℝ), ‖u‖ ≤ R ∧ 0 < t ∧
    (t = 1 ∨ (K.Nonempty → ∃ z ∈ K, t * dist x z ≤ R)) ∧
    p =ᶠ[𝓝 x] fun y => t ^ j * Q (u, t • (y - x))

variable {p : Space n → ℝ} {Q : P × Space n → ℝ} {j : ℕ} {R : ℝ}

private lemma localDiff (hq : ContDiff ℝ ∞ Q) {x y : Space n} {u : P} {c t : ℝ}
    (he : p =ᶠ[𝓝 y] fun z => c * Q (u, t • (z - x))) : DifferentiableAt ℝ p y := by
  have d : Differentiable ℝ Q := hq.differentiable (by simp)
  have dg : Differentiable ℝ (fun z => c * Q (u, t • (z - x))) := by fun_prop
  exact (dg y).congr_of_eventuallyEq he

private lemma modelDiff (hq : ContDiff ℝ ∞ Q) (hp : Model K p Q j R)
    {x : Space n} (hx : x ∉ K) : DifferentiableAt ℝ p x := by
  obtain ⟨_, _, _, _, _, e⟩ := hp x hx
  exact localDiff hq e

private def profileDir (v : Space n) (Q : P × Space n → ℝ) (z : P × Space n) :=
  fderiv ℝ Q z (0, v)

private lemma smoothProfile (hq : ContDiff ℝ ∞ Q) (v : Space n) :
    ContDiff ℝ ∞ (profileDir v Q) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ Q) := hq.fderiv_right (by simp)
  exact h.clm_apply contDiff_const

private lemma modelDir (hq : ContDiff ℝ ∞ Q) (hp : Model K p Q j R) (v : Space n) :
    Model K (dir v p) (profileDir v Q) (j + 1) R := by
  intro x hx
  obtain ⟨u, t, hu, ht, htK, e⟩ := hp x hx
  refine ⟨u, t, hu, ht, htK, ?_⟩
  have near : ∀ᶠ y in 𝓝 x, p =ᶠ[𝓝 y] fun z => t ^ j * Q (u, t • (z - x)) :=
    eventually_eventually_nhds.mpr e
  filter_upwards [near] with y ey
  let a (s : ℝ) : P × Space n := (u, t • (y + s • v - x))
  have da : HasDerivAt a (t • ((0, v) : P × Space n)) 0 := by
    change HasDerivAt a (t • (0 : P), t • v) 0
    rw [smul_zero]
    exact (hasDerivAt_const (0 : ℝ) u).prodMk (((line y v 0).sub_const x).const_smul t)
  have d₁ := ((hq.differentiable (by simp) (a 0)).hasFDerivAt.comp_hasDerivAt 0 da).const_mul
    (t ^ j)
  have d₂ : HasDerivAt (fun s : ℝ => p (y + s • v)) (dir v p y) 0 := by
    have dy := localDiff hq ey
    have l := line y v 0
    have dy' : DifferentiableAt ℝ p (y + (0 : ℝ) • v) := by simpa using dy
    simpa [Function.comp_def, dir] using dy'.hasFDerivAt.comp_hasDerivAt 0 l
  have hline : Tendsto (fun s : ℝ => y + s • v) (𝓝 0) (𝓝 y) := by
    simpa using (line y v 0).continuousAt.tendsto
  have d₃ : HasDerivAt (fun s : ℝ => p (y + s • v))
      (t ^ j * (fderiv ℝ Q (a 0) (t • ((0, v) : P × Space n)))) 0 :=
    d₁.congr_of_eventuallyEq (ey.comp_tendsto hline)
  change dir v p y = _
  rw [d₂.unique d₃, map_smul, smul_eq_mul, pow_succ, mul_assoc]
  simp [a, profileDir]

variable [FiniteDimensional ℝ P]

private lemma productZero (hK : IsCompact K) (hf : ContDiff ℝ ∞ f) (h : Flat K f)
    (hq : ContDiff ℝ ∞ Q) (hp : Model K p Q j R) {x : Space n} (hx : x ∈ K) :
    HasFDerivAt (fun y => f y * p y) (0 : Space n →L[ℝ] ℝ) x := by
  obtain ⟨C, hC, b⟩ := uniformFlat hK (j + 2) hf h
  let S := max R 1
  have hs : 1 ≤ S := le_max_right _ _
  have hs' : 0 ≤ S := zero_le_one.trans hs
  obtain ⟨M, hM, q⟩ := boundBall hq.continuous 0 S
  let D := C * S ^ j * M
  have hD : 0 ≤ D := by unfold D; positivity
  have est (y : Space n) (hy : dist y x ≤ 1) :
      |f y * p y| ≤ D * dist y x ^ 2 := by
    by_cases hk : y ∈ K
    · rw [vanish h hk, zero_mul, abs_zero]
      exact mul_nonneg hD (sq_nonneg _)
    obtain ⟨u, t, hu, ht, htK, e⟩ := hp y hk
    obtain ⟨z, hz, ez⟩ := hK.exists_isMinOn (show K.Nonempty from ⟨x, hx⟩)
      (show ContinuousOn (dist y) K from (continuous_const.dist continuous_id).continuousOn)
    have hz' : dist y z ≤ dist y x := ez hx
    have ht' : t * dist y z ≤ S := by
      rcases htK with rfl | htK
      · rw [one_mul]
        exact hz'.trans (hy.trans hs)
      obtain ⟨w, hw, bw⟩ := htK ⟨x, hx⟩
      exact (mul_le_mul_of_nonneg_left (show dist y z ≤ dist y w from ez hw) ht.le).trans
        (bw.trans (le_max_left _ _))
    have qu : |Q (u, 0)| ≤ M := by
      rw [← Real.norm_eq_abs]
      apply q
      rw [dist_zero_right, Prod.norm_def, norm_zero]
      exact max_le (hu.trans (le_max_left _ _)) hs'
    have hpy : p y = t ^ j * Q (u, 0) := by
      simpa only [sub_self, smul_zero] using e.self_of_nhds
    rw [hpy, abs_mul, abs_mul, abs_pow, abs_of_pos ht]
    calc
      _ ≤ (C * dist y z ^ (j + 2)) * (t ^ j * M) :=
        mul_le_mul (b z hz y (hz'.trans hy)) (mul_le_mul_of_nonneg_left qu (by positivity))
          (by positivity) (by positivity)
      _ = C * (t * dist y z) ^ j * M * dist y z ^ 2 := by rw [pow_add, mul_pow]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht' j) hC) hM)
        (pow_le_pow_left₀ dist_nonneg hz' 2) (by positivity) hD
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hc' : Continuous (fun y => D * dist y x) := by fun_prop
  have small : ∀ᶠ y in 𝓝 x, D * dist y x < c :=
    (tendsto_order.mp (hc'.tendsto x)).2 c (by simpa using hc)
  filter_upwards [small, ball_mem_nhds x zero_lt_one] with y hy hd
  simp only [vanish h hx, zero_mul, zero_apply, sub_zero,
    Real.norm_eq_abs, ← dist_eq_norm]
  exact (est y (mem_ball.mp hd).le).trans (by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy.le dist_nonneg)

private lemma productDiff (hK : IsCompact K) (hf : ContDiff ℝ ∞ f) (h : Flat K f)
    (hq : ContDiff ℝ ∞ Q) (hp : Model K p Q j R) :
    Differentiable ℝ (fun x => f x * p x) := by
  intro x
  by_cases hx : x ∈ K
  · exact (productZero hK hf h hq hp hx).differentiableAt
  exact (hf.differentiable (by simp) x).mul (modelDiff hq hp hx)

private lemma alongLine {x v : Space n} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) (dir v f x) 0 := by
  have d : DifferentiableAt ℝ f (x + (0 : ℝ) • v) := by simpa using hf
  simpa [Function.comp_def, dir] using d.hasFDerivAt.comp_hasDerivAt 0 (line x v 0)

private lemma productSmooth (hK : IsCompact K) (m : ℕ) (hf : ContDiff ℝ ∞ f) (h : Flat K f)
    (hq : ContDiff ℝ ∞ Q) (hp : Model K p Q j R) :
    ContDiff ℝ m (fun x => f x * p x) := by
  induction m generalizing f p Q j with
  | zero => exact contDiff_zero.mpr (productDiff hK hf h hq hp).continuous
  | succ m ih =>
    let g (x : Space n) := f x * p x
    have dg : Differentiable ℝ g := productDiff hK hf h hq hp
    have partials (i : Fin n) : ContDiff ℝ m (dir (axis i) g) := by
      have h₁ := ih (f := dir (axis i) f) (p := p) (Q := Q) (j := j)
        (smoothDir hf (axis i)) (flatAxis hf h i) hq hp
      have h₂ := ih (f := f) (p := dir (axis i) p) (Q := profileDir (axis i) Q) (j := j + 1)
        hf h (smoothProfile hq (axis i)) (modelDir hq hp (axis i))
      have eq : dir (axis i) g =
          fun x => dir (axis i) f x * p x + f x * dir (axis i) p x := by
        funext x
        by_cases hx : x ∈ K
        · have ez : fderiv ℝ g x = 0 := (productZero hK hf h hq hp hx).fderiv
          rw [vanish h hx, vanish (flatAxis hf h i) hx, zero_mul, zero_mul, add_zero]
          simp [dir, ez]
        have d := (alongLine (v := axis i) (hf.differentiable (by simp) x)).mul
          (alongLine (v := axis i) (modelDiff hq hp hx))
        have e := (alongLine (v := axis i) (dg x)).unique d
        simpa using e
      rw [eq]
      exact h₁.add h₂
    let L (i : Fin n) : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have eq : fderiv ℝ g = fun x => ∑ i, dir (axis i) g x • L i := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      rw [expand (fderiv ℝ g x) v]
      simp [L, dir, mul_comm]
    have ds : ContDiff ℝ m (fderiv ℝ g) := by
      rw [eq]
      exact ContDiff.sum fun i _ => (partials i).smul_const (L i)
    change ContDiff ℝ (↑(m + 1)) g
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    simp [dg, ds]

-- A nearest point is chosen only to compute distances.
private structure Near (A : Set (Space n)) where
  pt : Space n → Space n
  mem : ∀ x, pt x ∈ A
  best : ∀ x a, a ∈ A → dist x (pt x) ≤ dist x a

private def nearest {A : Set (Space n)} (h : IsCompact A) (a : A.Nonempty) : Near A := by
  have ex (x : Space n) : ∃ y ∈ A, ∀ z ∈ A, dist x y ≤ dist x z := by
    obtain ⟨y, hy, e⟩ := h.exists_isMinOn a
      (show ContinuousOn (dist x) A from (continuous_const.dist continuous_id).continuousOn)
    exact ⟨y, hy, fun _ hz => e hz⟩
  exact ⟨fun x => (ex x).choose, fun x => (ex x).choose_spec.1,
    fun x => (ex x).choose_spec.2⟩

variable {A B : Set (Space n)}

private def Near.d (a : Near A) (x : Space n) := dist x (a.pt x)

private lemma Near.tri (a : Near A) (x y : Space n) :
    a.d x ≤ dist x y + a.d y :=
  (a.best x _ (a.mem y)).trans (dist_triangle x y _)

private lemma Near.nn (a : Near A) (x : Space n) : 0 ≤ a.d x := dist_nonneg

private lemma Near.zero (a : Near A) {x : Space n} (hx : x ∈ A) : a.d x = 0 :=
  le_antisymm ((a.best x x hx).trans (dist_self x).le) (a.nn x)

private lemma Near.pos (a : Near A) {x : Space n} (hx : x ∉ A) : 0 < a.d x :=
  dist_pos.mpr fun e => hx (e.symm ▸ a.mem x)

private def gap (a : Near A) (b : Near B) (x : Space n) := a.d x + b.d x

private lemma gapTri (a : Near A) (b : Near B) (x y : Space n) :
    gap a b x ≤ 2 * dist x y + gap a b y := by
  unfold gap
  linarith [a.tri x y, b.tri x y]

private def scale (m : ℕ) : ℝ := 2 ^ m

private lemma scalePos (m : ℕ) : 0 < scale m := by unfold scale; positivity

private lemma scaleMono {m k : ℕ} (h : m ≤ k) : scale m ≤ scale k :=
  pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private lemma scaleTwo (m : ℕ) : scale (m + 2) = 4 * scale m := by
  unfold scale
  rw [pow_add]
  ring

private def Fits (r : ℝ) (m : ℕ) : Prop :=
  32 ≤ scale m * r ∧ (m = 0 ∨ scale m * r ≤ 64)

private lemma chooseScale {r : ℝ} (hr : 0 < r) : ∃ m, Fits r m := by
  obtain ⟨k, hk⟩ := exists_nat_gt (32 / r)
  have hk2 : 32 / r < (2 : ℝ) ^ k := hk.trans (by exact_mod_cast Nat.lt_two_pow_self)
  have ex : ∃ m, 32 ≤ scale m * r := ⟨k, ((div_lt_iff₀ hr).mp hk2).le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases e : Nat.find ex with
  | zero => exact Or.inl rfl
  | succ m =>
    have h : scale m * r < 32 := lt_of_not_ge (Nat.find_min ex (by omega : m < Nat.find ex))
    right
    unfold scale at h ⊢
    rw [pow_succ]
    linarith

-- A smooth cube bump for the supremum norm.
private def bump (x : Space n) : ℝ :=
  ∏ i, Real.smoothTransition ((9 - x i ^ 2) / 5)

private lemma bumpSmooth : ContDiff ℝ ∞ (bump (n := n)) := by
  let F (i : Fin n) (x : Space n) := Real.smoothTransition ((9 - x i ^ 2) / 5)
  have h (i : Fin n) : ContDiff ℝ ∞ (F i) := by
    have d : ContDiff ℝ ∞ (fun x : Space n => (9 - x i ^ 2) / 5) := by fun_prop
    exact Real.smoothTransition.contDiff.comp d
  have all (s : Finset (Fin n)) : ContDiff ℝ ∞ (fun x => ∏ i ∈ s, F i x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact contDiff_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (h i).mul ih
  exact all Finset.univ

private lemma bumpNN (x : Space n) : 0 ≤ bump x :=
  Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _

private lemma bumpOne {x : Space n} (h : ‖x‖ ≤ 2) : bump x = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have l := (norm_le_pi_norm x i).trans h
  rw [Real.norm_eq_abs] at l
  apply Real.smoothTransition.one_of_one_le
  nlinarith [sq_le_sq.mpr (show |x i| ≤ |(2 : ℝ)| by simpa using l)]

private lemma bumpSmall {x : Space n} (h : bump x ≠ 0) : ‖x‖ ≤ 3 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_contra! e
  apply h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs (x i), abs_nonneg (x i)]

private abbrev Grid (n : ℕ) := ℕ × (Fin n → ℤ)
private abbrev Window (n : ℕ) := Fin 3 × (Fin n → Fin 13)
private abbrev Params (n : ℕ) := Window n → ℝ × ℝ × Space n

private def lattice (z : Fin n → ℤ) : Space n := fun i => z i
private def base (x : Space n) : Fin n → ℤ := fun i => ⌊x i⌋
private def offset (x : Space n) (w : Grid n) := scale w.1 • x - lattice w.2

private lemma baseClose (x : Space n) : ‖x - lattice (base x)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  change ‖x i - (⌊x i⌋ : ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (x i)]

private lemma offDist (x y : Space n) (w : Grid n) :
    dist (offset x w) (offset y w) = scale w.1 * dist x y := by
  unfold offset
  rw [dist_eq_norm, show scale w.1 • x - lattice w.2 - (scale w.1 • y - lattice w.2) =
    scale w.1 • (x - y) by rw [smul_sub]; abel, norm_smul, Real.norm_eq_abs,
    abs_of_pos (scalePos _), dist_eq_norm]

private def active (A : Set (Space n)) (b : Near B) (w : Grid n) : Prop :=
  ∃ z ∈ A, Fits (b.d z) w.1 ∧ ‖offset z w‖ ≤ 1

private def gate (A : Set (Space n)) (b : Near B) (w : Grid n) : ℝ :=
  if active A b w then 1 else 0

private def term (A : Set (Space n)) (b : Near B) (x : Space n) (w : Grid n) :=
  gate A b w * bump (offset x w)

private def cutoff (A : Set (Space n)) (b : Near B) (x : Space n) :=
  Real.smoothTransition (∑' w, term A b x w)

private lemma termNN (A : Set (Space n)) (b : Near B) (x : Space n) (w : Grid n) :
    0 ≤ term A b x w := by
  apply mul_nonneg _ (bumpNN _)
  unfold gate
  split <;> norm_num

private lemma termSmall {b : Near B} {x : Space n} {w : Grid n} (h : term A b x w ≠ 0) :
    ‖offset x w‖ ≤ 3 := by
  apply bumpSmall
  intro e
  exact h (by rw [term, e, mul_zero])

private lemma termNear (b : Near B) {x : Space n} {w : Grid n} (h : term A b x w ≠ 0) :
    ∃ z ∈ A, Fits (b.d z) w.1 ∧ scale w.1 * dist x z ≤ 4 := by
  have ha : active A b w := by
    by_contra hn
    exact h (by simp [term, gate, hn])
  obtain ⟨z, hz, hfit, hclose⟩ := ha
  have hx := termSmall h
  refine ⟨z, hz, hfit, ?_⟩
  rw [← offDist x z w, dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith)

private lemma termGap (a : Near A) (b : Near B) {x : Space n} {w : Grid n}
    (h : term A b x w ≠ 0) :
    24 ≤ scale w.1 * gap a b x ∧ (w.1 = 0 ∨ scale w.1 * gap a b x ≤ 72) := by
  obtain ⟨z, hz, ⟨lo, hi⟩, close⟩ := termNear b h
  have u := mul_le_mul_of_nonneg_left (gapTri a b z x) (scalePos w.1).le
  have v := mul_le_mul_of_nonneg_left (gapTri a b x z) (scalePos w.1).le
  have e : gap a b z = b.d z := by rw [gap, a.zero hz, zero_add]
  rw [e, dist_comm z x] at u
  rw [e] at v
  refine ⟨by linarith, ?_⟩
  rcases hi with hi | hi
  · exact Or.inl hi
  exact Or.inr (by linarith)

private lemma nearbyScales (a : Near A) (b : Near B) {x y : Space n} {m : ℕ}
    (hm : Fits (gap a b x) m) (hy : scale m * dist y x ≤ 1)
    {w : Grid n} (h : term A b y w ≠ 0) : m ≤ w.1 + 1 ∧ w.1 ≤ m + 1 := by
  obtain ⟨lo, hi⟩ := termGap a b h
  have nn : 0 ≤ gap a b y := add_nonneg (a.nn _) (b.nn _)
  have u := mul_le_mul_of_nonneg_left (gapTri a b x y) (scalePos m).le
  rw [dist_comm x y] at u
  have v := mul_le_mul_of_nonneg_left (gapTri a b y x) (scalePos m).le
  constructor
  · by_contra! e
    have r := mul_le_mul_of_nonneg_right (scaleMono (by omega : w.1 + 2 ≤ m)) nn
    rw [scaleTwo] at r
    rcases hm.2 with he | he
    · omega
    linarith
  · by_contra! e
    have r := mul_le_mul_of_nonneg_right (scaleMono (by omega : m + 2 ≤ w.1)) nn
    rw [scaleTwo] at r
    rcases hi with he | he
    · omega
    linarith [hm.1]

private def shiftGrid (v : Space n) (i : Fin n → Fin 13) : Fin n → ℤ :=
  fun j => ⌊v j⌋ + (i j).val - 6

private lemma shiftBound (v : Space n) (i : Fin n → Fin 13) :
    ‖v - lattice (shiftGrid v i)‖ ≤ 8 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)).mpr
  intro j
  have hi : ((i j).val : ℝ) < 13 := by exact_mod_cast (i j).isLt
  have hn : (0 : ℝ) ≤ (i j).val := by positivity
  simp only [Pi.sub_apply, lattice, shiftGrid, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat, Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (v j), Int.lt_floor_add_one (v j)]

private lemma shiftCovers (v : Space n) (z : Fin n → ℤ) (h : ‖v - lattice z‖ ≤ 5) :
    ∃ i, shiftGrid v i = z := by
  have get (j : Fin n) : ∃ r : Fin 13, ⌊v j⌋ + (r.val : ℤ) - 6 = z j := by
    have l := (norm_le_pi_norm (v - lattice z) j).trans h
    change ‖v j - (z j : ℝ)‖ ≤ 5 at l
    rw [Real.norm_eq_abs, abs_le] at l
    have h₁ : ⌊v j⌋ - 6 ≤ z j := by
      have hh : (⌊v j⌋ : ℝ) - 6 ≤ (z j : ℝ) := by linarith [Int.floor_le (v j)]
      exact_mod_cast hh
    have h₂ : z j ≤ ⌊v j⌋ + 6 := by
      have hh : (z j : ℝ) ≤ (⌊v j⌋ : ℝ) + 6 := by linarith [Int.lt_floor_add_one (v j)]
      exact_mod_cast hh
    refine ⟨⟨(z j - ⌊v j⌋ + 6).toNat, by omega⟩, ?_⟩
    change ⌊v j⌋ + ((z j - ⌊v j⌋ + 6).toNat : ℤ) - 6 = z j
    omega
  choose i hi using get
  exact ⟨i, funext hi⟩

private def indexAt (m : ℕ) (x : Space n) (i : Window n) : Grid n :=
  let k := m - 1 + i.1.val
  (k, shiftGrid (scale k • x) i.2)

private lemma indexInj (m : ℕ) (x : Space n) : Function.Injective (indexAt m x) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  have he : m - 1 + i.val = m - 1 + j.val := congrArg Prod.fst h
  have hij : i = j := Fin.ext (Nat.add_left_cancel he)
  subst j
  have hs : shiftGrid (scale (m - 1 + i.val) • x) u =
      shiftGrid (scale (m - 1 + i.val) • x) v := congrArg Prod.snd h
  have huv : u = v := by
    funext l
    have hh := congrFun hs l
    unfold shiftGrid at hh
    exact Fin.ext (by omega)
  rw [huv]

private lemma inWindow (a : Near A) (b : Near B) {x y : Space n} {m : ℕ}
    (hm : Fits (gap a b x) m) (hy : scale m * dist y x ≤ 1)
    {w : Grid n} (h : term A b y w ≠ 0) : ∃ i, indexAt m x i = w := by
  obtain ⟨l, u⟩ := nearbyScales a b hm hy h
  have h₁ : scale w.1 ≤ 2 * scale m := by
    exact (scaleMono u).trans_eq (by unfold scale; rw [pow_succ, mul_comm])
  have h₂ : dist (offset x w) (offset y w) ≤ 2 := by
    rw [offDist, dist_comm x y]
    linarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ dist y x from dist_nonneg)]
  have h₃ : ‖offset x w‖ ≤ 5 := by
    have h₄ := termSmall h
    have h₅ := dist_triangle (offset x w) (offset y w) 0
    rw [dist_zero_right, dist_zero_right] at h₅
    linarith
  obtain ⟨v, hv⟩ := shiftCovers (scale w.1 • x) w.2 h₃
  let i : Fin 3 := ⟨w.1 - (m - 1), by omega⟩
  have e : m - 1 + i.val = w.1 := by dsimp [i]; omega
  refine ⟨(i, v), ?_⟩
  change (m - 1 + i.val, shiftGrid (scale (m - 1 + i.val) • x) v) = w
  rw [e, hv]

private lemma localSum (a : Near A) (b : Near B) {x y : Space n} {m : ℕ}
    (hm : Fits (gap a b x) m) (hy : scale m * dist y x ≤ 1) :
    (∑' w, term A b y w) = ∑ i : Window n, term A b y (indexAt m x i) := by
  calc
    _ = ∑ w ∈ Finset.univ.image (indexAt m x), term A b y w := by
      apply tsum_eq_sum
      intro w hw
      by_contra h
      obtain ⟨i, hi⟩ := inWindow a b hm hy (w := w) h
      exact hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    _ = _ := Finset.sum_image (indexInj m x).injOn

private lemma smallMove (m : ℕ) (x : Space n) :
    ∀ᶠ y in 𝓝 x, scale m * dist y x ≤ 1 := by
  have h : Continuous (fun y => scale m * dist y x) := by fun_prop
  exact ((tendsto_order.mp (h.tendsto x)).2 1 (by simp)).mono fun _ hy => hy.le

private lemma onA (a : Near A) (b : Near B) {x : Space n} (hx : x ∈ A \ B) :
    cutoff A b =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨m, hm⟩ := chooseScale (b.pos hx.2)
  have hg : Fits (gap a b x) m := by rwa [gap, a.zero hx.1, zero_add]
  let w : Grid n := (m, base (scale m • x))
  have ho : ‖offset x w‖ ≤ 1 := baseClose _
  have ha : active A b w := ⟨x, hx.1, hm, ho⟩
  filter_upwards [smallMove m x] with y hy
  have h₁ : ‖offset y w‖ ≤ 2 := by
    have h := dist_triangle (offset y w) (offset x w) 0
    rw [dist_zero_right, dist_zero_right, offDist] at h
    exact h.trans ((add_le_add hy ho).trans (by norm_num))
  have h₂ : term A b y w = 1 := by simp [term, gate, ha, bumpOne h₁]
  obtain ⟨i, hi⟩ := inWindow a b hg hy (w := w) (by rw [h₂]; norm_num)
  change cutoff A b y = 1
  unfold cutoff
  apply Real.smoothTransition.one_of_one_le
  rw [localSum a b hg hy]
  have hs := Finset.single_le_sum (f := fun j => term A b y (indexAt m x j))
    (fun j _ => termNN A b y (indexAt m x j)) (Finset.mem_univ i)
  simpa only [hi, h₂] using hs

private lemma onB (a : Near A) (b : Near B) {x : Space n} (hx : x ∈ B \ A) :
    cutoff A b =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [ball_mem_nhds x (half_pos (a.pos hx.2))] with y hy
  have dy : b.d y < a.d y := by
    have h := a.tri x y
    rw [dist_comm x y] at h
    have h' : b.d y ≤ dist y x := b.best _ _ hx.1
    linarith [mem_ball.mp hy]
  have eq (w : Grid n) : term A b y w = 0 := by
    by_contra hn
    obtain ⟨z, hz, fit, close⟩ := termNear b hn
    have h₁ : a.d y ≤ dist y z := a.best _ _ hz
    have h₂ := b.tri z y
    rw [dist_comm z y] at h₂
    have h₃ : b.d z ≤ 2 * dist y z := by linarith
    linarith [fit.1, mul_le_mul_of_nonneg_left h₃ (scalePos w.1).le]
  change cutoff A b y = 0
  unfold cutoff
  apply Real.smoothTransition.zero_of_nonpos
  simp [eq]

private def profile (z : Params n × Space n) : ℝ :=
  Real.smoothTransition (∑ i : Window n,
    (z.1 i).1 * bump ((z.1 i).2.2 + (z.1 i).2.1 • z.2))

private lemma profileSmooth : ContDiff ℝ ∞ (profile (n := n)) := by
  let F (i : Window n) (z : Params n × Space n) :=
    (z.1 i).1 * bump ((z.1 i).2.2 + (z.1 i).2.1 • z.2)
  have h (i : Window n) : ContDiff ℝ ∞ (F i) := by
    have a : ContDiff ℝ ∞ (fun z : Params n × Space n => (z.1 i).1) := by fun_prop
    have b : ContDiff ℝ ∞ (fun z : Params n × Space n =>
        (z.1 i).2.2 + (z.1 i).2.1 • z.2) := by fun_prop
    exact a.mul (bumpSmooth.comp b)
  have d : ContDiff ℝ ∞ (fun z => ∑ i : Window n, F i z) :=
    ContDiff.sum fun i _ => h i
  exact Real.smoothTransition.contDiff.comp d

private def params (A : Set (Space n)) (b : Near B) (m : ℕ) (x : Space n) : Params n :=
  fun i =>
    let w := indexAt m x i
    (gate A b w, scale w.1 / scale m, offset x w)

private lemma paramsBound (A : Set (Space n)) (b : Near B) (m : ℕ) (x : Space n) :
    ‖params A b m x‖ ≤ 8 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)).mpr
  intro i
  let w := indexAt m x i
  change ‖(gate A b w, scale w.1 / scale m, offset x w)‖ ≤ 8
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  refine ⟨?_, ?_, shiftBound (scale w.1 • x) i.2⟩
  · unfold gate
    split <;> norm_num
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (scalePos _) (scalePos _)),
    div_le_iff₀ (scalePos _)]
  have h : w.1 ≤ m + 2 := by
    change m - 1 + i.1.val ≤ m + 2
    omega
  apply (scaleMono h).trans
  rw [scaleTwo]
  linarith [scalePos m]

private lemma rescale (A : Set (Space n)) (b : Near B) (m : ℕ) (x y : Space n) :
    profile (params A b m x, scale m • (y - x)) =
      Real.smoothTransition (∑ i : Window n, term A b y (indexAt m x i)) := by
  unfold profile
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let w := indexAt m x i
  change gate A b w * bump (offset x w + (scale w.1 / scale m) • scale m • (y - x)) =
    gate A b w * bump (offset y w)
  rw [smul_smul, div_mul_cancel₀ _ (scalePos m).ne', smul_sub]
  unfold offset
  apply congrArg (gate A b w * ·)
  apply congrArg (bump (n := n))
  abel

private lemma makeModel (a : Near A) (b : Near B)
    (sep : (A ∩ B).Nonempty → ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ A, ∀ y ∈ B,
      ∃ z ∈ A ∩ B, dist x z ≤ L * dist x y) :
    ∃ R : ℝ, Model (A ∩ B) (cutoff A b) profile 0 R := by
  have bound : ∃ R : ℝ, 8 ≤ R ∧ ((A ∩ B).Nonempty → ∀ x : Space n, ∀ m : ℕ,
      scale m * gap a b x ≤ 64 → ∃ z ∈ A ∩ B, scale m * dist x z ≤ R) := by
    by_cases hk : (A ∩ B).Nonempty
    · obtain ⟨L, hL, s⟩ := sep hk
      refine ⟨(1 + L) * 64, by linarith, ?_⟩
      intro _ x m hm
      obtain ⟨z, hz, e⟩ := s _ (a.mem x) _ (b.mem x)
      have h₁ : dist (a.pt x) (b.pt x) ≤ gap a b x := by
        exact (dist_triangle _ x _).trans_eq (by rw [dist_comm (a.pt x) x]; rfl)
      have h₂ : dist x z ≤ (1 + L) * gap a b x := by
        have u : dist x (a.pt x) ≤ gap a b x := le_add_of_nonneg_right (b.nn x)
        linarith [dist_triangle x (a.pt x) z, mul_le_mul_of_nonneg_left h₁ hL]
      refine ⟨z, hz, ?_⟩
      calc
        _ ≤ scale m * ((1 + L) * gap a b x) := mul_le_mul_of_nonneg_left h₂ (scalePos m).le
        _ = (1 + L) * (scale m * gap a b x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (by linarith)
    exact ⟨8, le_rfl, fun h => (hk h).elim⟩
  obtain ⟨R, hr, boundR⟩ := bound
  refine ⟨R, ?_⟩
  intro x hx
  have pos : 0 < gap a b x := by
    by_cases h : x ∈ A
    · exact add_pos_of_nonneg_of_pos (a.nn x) (b.pos fun he => hx ⟨h, he⟩)
    exact add_pos_of_pos_of_nonneg (a.pos h) (b.nn x)
  obtain ⟨m, hm⟩ := chooseScale pos
  refine ⟨params A b m x, scale m, (paramsBound _ _ _ _).trans hr, scalePos m, ?_, ?_⟩
  · rcases hm.2 with h | h
    · left
      simp [h, scale]
    exact Or.inr fun hk => boundR hk x m h
  filter_upwards [smallMove m x] with y hy
  simp only [cutoff, pow_zero, one_mul, rescale, localSum a b hm hy]

private theorem separate (A B : Set (Space n)) (ha : IsCompact A) (hb : IsCompact B)
    (sep : (A ∩ B).Nonempty → ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ A, ∀ y ∈ B,
      ∃ z ∈ A ∩ B, dist x z ≤ L * dist x y)
    (hf : ContDiff ℝ ∞ f) (h : Flat (A ∩ B) f) :
    ∃ g : Space n → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, |g y| ≤ |f y|) ∧
      (∀ x ∈ A \ B, g =ᶠ[𝓝 x] f) ∧ ∀ x ∈ B \ A, g =ᶠ[𝓝 x] (fun _ => 0) := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · let a := nearest ha hA
      let b := nearest hb hB
      obtain ⟨_, hp⟩ := makeModel a b sep
      refine ⟨fun y => f y * cutoff A b y, ?_, ?_, ?_, ?_⟩
      · exact contDiff_infty.mpr fun m => productSmooth (ha.inter hb) m hf h profileSmooth hp
      · intro y
        change |f y * cutoff A b y| ≤ |f y|
        have h₁ : 0 ≤ cutoff A b y := Real.smoothTransition.nonneg _
        have h₂ : cutoff A b y ≤ 1 := Real.smoothTransition.le_one _
        rw [abs_mul, abs_of_nonneg h₁]
        exact mul_le_of_le_one_right (abs_nonneg _) h₂
      · intro x hx
        filter_upwards [onA a b hx] with y hy
        exact (congrArg (f y * ·) hy).trans (mul_one _)
      intro x hx
      filter_upwards [onB a b hx] with y hy
      exact (congrArg (f y * ·) hy).trans (mul_zero _)
    exact ⟨f, hf, fun _ => le_rfl, fun _ _ => Filter.EventuallyEq.rfl,
      fun x hx => (hB ⟨x, hx.1⟩).elim⟩
  exact ⟨fun _ => 0, contDiff_const, fun y => by rw [abs_zero]; exact abs_nonneg (f y),
    fun x hx => (hA ⟨x, hx.1⟩).elim, fun _ _ => Filter.EventuallyEq.rfl⟩

end FlatSeparator

theorem OMA.solution : OMA.R_arxiv_2611_16672_c2_R2_H2_R1.H3 := by
  intro n A B ha hb sep f hf h
  exact FlatSeparator.separate A B ha hb sep hf h
