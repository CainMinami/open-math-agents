import OMAStatements.S_arxiv_1905_01694

-- Problem: the harmonic mean of two functions in the classes U, P, M, N of normalized
-- univalent functions stays in the class (arXiv 1905.01694, Theorems 1-3 of Ali, Obradovic
-- and Ponnusamy, and the remark for P).
-- Upstream: statements/arxiv-1905.01694.lean (declaration OMA.S_arxiv_1905_01694.main)
-- Credit: @marcusbuffett
-- Proof: write u = z / f(z). On the punctured disk f'(z) (z / f(z))^2 = u - z u', so each
-- defining operator is an affine expression in u and its first three derivatives. The harmonic
-- mean F satisfies z / F(z) = (z / f(z) + z / g(z)) / 2 there, hence each operator of F is the
-- average of the operators of f and g, and the triangle inequality gives the bound. F itself is
-- holomorphic and normalized at 0 because F(z) = z * 2 p q / (p + q) with p = f(z)/z and
-- q = g(z)/z holomorphic, p(0) = q(0) = 1.

section

open OMA.S_arxiv_1905_01694 Metric Set

/-- `z / f(z)` is smooth on the punctured unit disk. -/
lemma A {f : ℂ → ℂ} (hf : IsNormalized f) {z} (h : z ∈ ball (0 : ℂ) 1) (h0 : z ≠ 0) {n} :
    ContDiffAt ℂ n (fun w => w / f w) z :=
  contDiffAt_id.div (DifferentiableOn.analyticAt hf.1 (isOpen_ball.mem_nhds h)).contDiffAt
    (hf.2.2.2 z h h0)

/-- `f'(z) (z / f(z))^2 = u - z u'` with `u = z / f(z)`. -/
lemma key {f : ℂ → ℂ} (hf : IsNormalized f) {z} (h : z ∈ ball (0 : ℂ) 1) (h0 : z ≠ 0) :
    deriv f z * (z / f z) ^ 2 =
      deriv^[0] (fun w => w / f w) z - z * deriv^[1] (fun w => w / f w) z := by
  have := hf.2.2.2 z h h0
  change _ = z / f z - z * deriv _ z
  rw [deriv_fun_div differentiableAt_fun_id ((hf.1 z h).differentiableAt (isOpen_ball.mem_nhds h)) this,
    deriv_id'']
  field_simp
  ring

lemma S {f : ℂ → ℂ} (hf : IsNormalized f) :
    ∃ p, DifferentiableOn ℂ p (ball 0 1) ∧ p 0 = 1 ∧ ∀ z, f z = z * p z :=
  ⟨dslope f 0, (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hf.1,
    by simp [hf.2.2.1], fun z => by simpa [hf.2.1] using (sub_smul_dslope f 0 z).symm⟩

lemma T {f g : ℂ → ℂ} (hf : IsNormalized f) (hg : IsNormalized g)
    (hs : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z + g z ≠ 0) : IsNormalized (harmonicMean f g) := by
  have m := ball_mem_nhds (0 : ℂ) one_pos
  obtain ⟨p, hp, p0, fz⟩ := S hf
  obtain ⟨q, hq, q0, gz⟩ := S hg
  have t : ∀ z ∈ ball (0 : ℂ) 1, p z + q z ≠ 0 := fun z h e => by
    by_cases h0 : z = 0
    · norm_num [h0, p0, q0] at e
    · exact hs z h h0 (by rw [fz, gz, ← mul_add, e, mul_zero])
  have E : harmonicMean f g = fun z => z * (2 * p z * q z / (p z + q z)) := by
    funext z
    by_cases h : z = 0 <;> simp [harmonicMean, fz, gz, h, ← mul_add]
    field_simp
  have H : DifferentiableOn ℂ (fun z => 2 * p z * q z / (p z + q z)) (ball 0 1) :=
    ((hp.const_mul 2).mul hq).div (hp.add hq) t
  refine ⟨E ▸ differentiableOn_id.mul H, by simp [harmonicMean, hf.2.1], ?_, fun z h h0 => by
    simp [harmonicMean, hf.2.2.2 z h h0, hg.2.2.2 z h h0, hs z h h0]⟩
  norm_num [E, deriv_fun_mul, H.differentiableAt m, p0, q0]

/-- The iterated derivatives of `z / F(z)` are the averages of those of `z / f(z)` and
`z / g(z)` on the punctured disk. -/
lemma C {f g : ℂ → ℂ} (hf : IsNormalized f) (hg : IsNormalized g)
    (hs : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z + g z ≠ 0) {z} (h : z ∈ ball (0 : ℂ) 1)
    (h0 : z ≠ 0) (k : ℕ) :
    deriv^[k] (fun w => w / harmonicMean f g w) z =
      (deriv^[k] (fun w => w / f w) z + deriv^[k] (fun w => w / g w) z) / 2 := by
  have e : (fun w => w / harmonicMean f g w) =ᶠ[nhds z] fun w => (w / f w + w / g w) / 2 := by
    filter_upwards [isOpen_ball.mem_nhds h, isOpen_ne.mem_nhds h0] with w a b
    have := hf.2.2.2 w a b
    have := hg.2.2.2 w a b
    have := hs w a b
    simp [harmonicMean]
    field_simp
    ring
  simp only [← iteratedDeriv_eq_iterate]
  rw [e.iteratedDeriv_eq, iteratedDeriv_div_const,
    iteratedDeriv_fun_add (A hf h h0) (A hg h h0)]

lemma avg {a b : ℂ} {c : ℝ} (x : ‖a‖ ≤ c) (y : ‖b‖ ≤ c) : ‖(a + b) / 2‖ ≤ c := by
  rw [norm_div, Complex.norm_two]
  linarith [norm_add_le a b]

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01694.main := by
  intro f g hs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨a, c⟩ ⟨b, d⟩ <;>
    refine ⟨T a b hs, fun z h h0 => ?_⟩ <;>
    convert avg (c z h h0) (d z h h0) using 2 <;>
    simp only [opU, opP, opM, opN, key (T a b hs) h h0, key a h h0, key b h h0, C a b hs h h0] <;>
    ring

end
