import OMAReductions.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H3_R1
import Mathlib
/-!
# Smooth cycles generating rational homology
Credit: @drdedge. Problem by @Hennyrick. Uses sections of @William7743's
proof proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H2.lean, blob
d9b303c4469dfffdfb529a0ee6c2529cb8463d99. These include work of
@scipher888 (#366223) as marked below.
The finite retract model bounds the dimension of homology. Smooth
representability makes the map from smooth supported cycles onto that
space surjective. A rational section then gives simultaneous smooth
representatives whose classes span.
-/
-- UniformCauchy
section
noncomputable section
namespace SmallHodge
open Set Filter Metric
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Uniform bound for a scalar family, using the directional Cauchy
-- argument of @scipher888, PR #366223. The radius and sup bound
-- here are independent of the chosen cochain.
theorem bounded_local_derivative {d : ℕ} {u₀ : Fin d → ℂ} {r₀ M : ℝ}
    (hr₀pos : 0 < r₀) (hpos : 0 ≤ M) {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hr₀sub : closedBall u₀ r₀ ⊆ U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U)
    (hM : ∀ w ∈ closedBall u₀ r₀, ‖g w‖ ≤ M)
    (u) (hu : u ∈ Metric.closedBall u₀ (r₀ / 2)) : ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let v₁ : Fin d → ℂ := (‖v‖⁻¹ : ℝ) • v
    have hv₁ : ‖v₁‖ = 1 := by
      simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
    let γ : ℂ → ℂ := fun z => g (u + z • v₁)
    have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 2), u + z • v₁ ∈ Metric.closedBall u₀ r₀ := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
        _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
        _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
        _ ≤ r₀ / 2 + r₀ / 2 := by linarith
        _ = r₀ := by ring
    have hγ_on : DifferentiableOn ℂ γ (Metric.closedBall 0 (r₀ / 2)) :=
      hg.comp ((differentiable_const u).add (differentiable_id.smul_const v₁)).differentiableOn
        (fun z hz => hr₀sub (hmaps z hz))
    have hγ_diff : DiffContOnCl ℂ γ (Metric.ball 0 (r₀ / 2)) := by
      refine ⟨hγ_on.mono Metric.ball_subset_closedBall, ?_⟩
      rw [closure_ball (0 : ℂ) (by positivity)]
      exact hγ_on.continuousOn
    have hderiv_γ : HasDerivAt γ ((fderiv ℂ g u) v₁) 0 := by
      have hgu : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • v₁) := by
        have h1 : HasFDerivAt g (fderiv ℂ g u) u :=
          (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall
            (by linarith : r₀ / 2 ≤ r₀) hu)))).hasFDerivAt
        have h0eq : u + (0 : ℂ) • v₁ = u := by simp
        rwa [h0eq]
      have hline : HasDerivAt (fun z : ℂ => u + z • v₁) v₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u
      exact hgu.comp_hasDerivAt 0 hline
    have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 2)
      (C := M) (by positivity) hγ_diff (fun z hz => hM _ (hmaps z (Metric.sphere_subset_closedBall hz)))
    rw [hderiv_γ.deriv] at hca
    have hscale : (fderiv ℂ g u) v = (‖v‖ : ℂ) • (fderiv ℂ g u) v₁ := by
      rw [← map_smul]; congr 1
      rw [Complex.coe_smul]
      simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
    rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
    have hle : M / (r₀ / 2) = 2 * M / r₀ := by ring
    rw [hle] at hca
    nlinarith

theorem bounded_local_variation {d : ℕ} {u₀ : Fin d → ℂ} {r₀ M : ℝ}
    (hr₀pos : 0 < r₀) (hpos : 0 ≤ M) {U : Set (Fin d → ℂ)}
    (hU : IsOpen U) (hr₀sub : closedBall u₀ r₀ ⊆ U)
    {g : (Fin d → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U)
    (hM : ∀ w ∈ closedBall u₀ r₀, ‖g w‖ ≤ M)
    {u : Fin d → ℂ} (hu : u ∈ closedBall u₀ (r₀/2)) :
    dist (g u) (g u₀) ≤ (2*M/r₀) * dist u u₀ := by
  -- Step 1: First-order bound on `closedBall u₀ (r₀ / 2)`
  have hfd_bound := bounded_local_derivative hr₀pos hpos hU hr₀sub hg hM
  -- Step 2: Lipschitz bound for `g` on `closedBall u₀ (r₀ / 2)`
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  rw [dist_eq_norm,dist_eq_norm]
  exact hg_lip u hu u₀ (mem_closedBall_self (by positivity))

end SmallHodge
end
end

-- UniformAnalytic
section
/-!
Uniform convergence on an open set in several complex variables.
Only the scalar directional estimate and completeness of the operator
space are used. No theorem on coherent sheaf cohomology is invoked.
-/
noncomputable section
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ}
    {F : ℕ → (Fin d → ℂ) → ℂ} {f : (Fin d → ℂ) → ℂ}

theorem cauchy_uniform_differences
    (op : IsOpen U) {r : ℝ} (pos : 0 < r) (sub : closedBall x r ⊆ U)
    (diff : ∀ n, DifferentiableOn ℂ (F n) U) (lim : TendstoUniformlyOn F f atTop U)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, dist (fderiv ℂ (F n) x) (fderiv ℂ (F m) x) < ε ∧
      ∀ y ∈ closedBall x (r/2), dist (F n y - F m y) (F n x - F m x) ≤ ε * dist y x := by
  obtain ⟨N,bound⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 lim (ε*r/8) (by positivity))
  refine ⟨N,fun n hn m hm => ?_⟩
  have h : ∀ y ∈ closedBall x r, ‖(F n - F m) y‖ ≤ ε*r/4 := by
    intro y hy
    rw [Pi.sub_apply,← dist_eq_norm]
    linarith [bound n hn y (sub hy),bound m hm y (sub hy),
      dist_triangle_left (F n y) (F m y) (f y)]
  have small : 2 * (ε*r/4) / r < ε := by rw [div_lt_iff₀ pos]; nlinarith
  have hx := op.mem_nhds (sub (mem_closedBall_self pos.le))
  constructor
  · rw [dist_eq_norm,← fderiv_sub ((diff n).differentiableAt hx) ((diff m).differentiableAt hx)]
    exact lt_of_le_of_lt (bounded_local_derivative pos (by positivity) op sub
      ((diff n).sub (diff m)) h _ (mem_closedBall_self (by positivity))) small
  intro y hy
  exact (bounded_local_variation pos (by positivity) op sub
    ((diff n).sub (diff m)) h hy).trans (mul_le_mul_of_nonneg_right small.le dist_nonneg)

theorem uniform_analytic (op : IsOpen U) (diff : ∀ n, DifferentiableOn ℂ (F n) U)
    (lim : TendstoUniformlyOn F f atTop U) (hx : x ∈ U) : DifferentiableAt ℂ f x := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (op.mem_nhds hx)
  have estimates := cauchy_uniform_differences op pos sub diff lim
  have c : CauchySeq (fun n => fderiv ℂ (F n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,h⟩ := estimates ε hε
    exact ⟨N,fun n hn m hm => (h n hn m hm).1⟩
  obtain ⟨D,hd⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨D,hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)⟩
  intro ε he
  have part : 0 < ε/3 := by positivity
  obtain ⟨N,bd⟩ := estimates _ part
  obtain ⟨n,hn,near⟩ := ((eventually_ge_atTop N).and (Metric.tendsto_nhds.mp hd _ part)).exists
  have slope := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp
    ((diff n).differentiableAt (op.mem_nhds hx)).hasFDerivAt) part
  filter_upwards [closedBall_mem_nhds x (half_pos pos),slope] with y hy inc
  have limy := lim.tendsto_at (sub (closedBall_subset_closedBall (by linarith : r/2 ≤ r) hy))
  have delta : dist (f y - F n y) (f x - F n x) ≤ ε/3 * dist y x := by
    apply le_of_tendsto ((limy.sub tendsto_const_nhds).dist ((lim.tendsto_at hx).sub tendsto_const_nhds))
    exact (eventually_ge_atTop N).mono (fun m hm => (bd m hm n hn).2 y hy)
  rw [dist_eq_norm,dist_eq_norm] at delta
  rw [dist_eq_norm] at near
  have rest := ContinuousLinearMap.le_of_opNorm_le _ near.le (y - x)
  change ‖f y - f x - D (y - x)‖ ≤ ε * ‖y - x‖
  change ‖F n y - F n x - (fderiv ℂ (F n) x) (y - x)‖ ≤ ε / 3 * ‖y - x‖ at inc
  rw [show f y - f x - D (y - x) =
    (f y - F n y - (f x - F n x)) +
    (F n y - F n x - (fderiv ℂ (F n) x) (y - x)) +
    (fderiv ℂ (F n) x - D) (y - x) by rw [ContinuousLinearMap.sub_apply]; abel]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add delta inc) rest).trans (by linarith)))

end SmallHodge
end
end

-- SampleCompact
section
/-!
Compactness from sampling on a compact set. The target may be an abstract
normed space of cochains. We need only that its metric be controlled by
the sup of the complex samples, which may be taken on a larger domain.
-/
noncomputable section
namespace SmallHodge
open Set Filter Metric
open scoped Topology

variable {X E F : Type} [TopologicalSpace X] [MetricSpace F]

theorem samples_totally_bounded {K : Set X} {S : Set E}
    (compact : IsCompact K) (T : E → F) (v : E → X → ℂ)
    {M : ℝ} (bd : ∀ e ∈ S, ∀ x ∈ K, ‖v e x‖ ≤ M)
    (equicont : ∀ ε > (0 : ℝ), ∀ x ∈ K, ∃ B ∈ 𝓝 x,
      ∀ t ∈ B, ∀ e ∈ S, dist (v e t) (v e x) ≤ ε)
    (ctrl : ∀ e ∈ S, ∀ f ∈ S, ∀ r > (0 : ℝ),
      (∀ x ∈ K, dist (v e x) (v f x) ≤ r) → dist (T e) (T f) ≤ r) :
    TotallyBounded (T '' S) := by
  classical
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  have step : 0 < ε/8 := by positivity
  choose! B mem close using equicont _ step
  obtain ⟨I,sub,cov⟩ := compact.elim_nhds_subcover B mem
  obtain ⟨A,_,fin,net⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : ℂ) M) step
  let : Fintype A := fin.fintype
  have rep (y : ↥(T '' S)) : ∃ e ∈ S, T e = y.val := y.property
  choose pick inside recovery using rep
  have round (y : ↥(T '' S)) (i : ↥I) : ∃ a : A, dist (v (pick y) i.val) a.val < ε/8 := by
    have point : v (pick y) i.val ∈ closedBall (0 : ℂ) M := by
      rw [mem_closedBall,dist_zero_right]
      exact bd _ (inside y) _ (sub _ i.property)
    obtain ⟨a,ha,near⟩ := mem_iUnion₂.mp (net point)
    exact ⟨⟨a,ha⟩,mem_ball.mp near⟩
  choose code near using round
  refine ⟨↥I → ↥A,inferInstance,code,?_⟩
  intro y z eq
  rw [← recovery y,← recovery z]
  refine lt_of_le_of_lt (ctrl _ (inside y) _ (inside z) (ε/2) (by positivity) ?_) (by linarith)
  intro x hx
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp (cov hx)
  have h₁ := close i (sub _ hi) x hit _ (inside y)
  have h₂ := close i (sub _ hi) x hit _ (inside z)
  have py := near y ⟨i,hi⟩
  have pz := near z ⟨i,hi⟩
  rw [eq] at py
  change dist (v (pick y) i) (code z ⟨i,hi⟩).val < ε/8 at py
  change dist (v (pick z) i) (code z ⟨i,hi⟩).val < ε/8 at pz
  have h₃ := dist_triangle_right (v (pick y) i) (v (pick z) i) (code z ⟨i,hi⟩).val
  have h₄ := dist_triangle (v (pick y) x) (v (pick y) i) (v (pick z) i)
  have h₅ := dist_triangle_right (v (pick y) x) (v (pick z) x) (v (pick z) i)
  linarith

end SmallHodge
end
end

-- MontelSamples
section
/-!
A concrete Montel estimate. Holomorphic representatives on balls
slightly larger than a compact family of sample points give total
boundedness after restriction. The sample atlas can be a disjoint
union of compact cores in different trivializations.
-/
noncomputable section
namespace SmallHodge
open Set Filter Metric
open scoped Topology

variable {X E F : Type} [TopologicalSpace X] [MetricSpace F]
    {v : E → X → ℂ} {S : Set E} {x : X} {M : ℝ}

def BoundedGerms (v : E → X → ℂ) (S : Set E) (x : X) (M : ℝ) : Prop :=
  ∃ (d : ℕ) (h : X → Fin d → ℂ) (r : ℝ) (U : Set (Fin d → ℂ)),
    ContinuousAt h x ∧ 0 < r ∧ IsOpen U ∧ closedBall (h x) r ⊆ U ∧
    ∃ W ∈ 𝓝 x, ∀ e ∈ S, ∃ g : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ g U ∧ (∀ u ∈ closedBall (h x) r, ‖g u‖ ≤ M) ∧
      ∀ t ∈ W, v e t = g (h t)

theorem BoundedGerms.bound (germ : BoundedGerms v S x M) (e) (he : e ∈ S) :
    ‖v e x‖ ≤ M := by
  obtain ⟨_,h,_,_,_,pos,_,_,_,near,local_rep⟩ := germ
  obtain ⟨_,_,bd,eq⟩ := local_rep e he
  rw [eq x (mem_of_mem_nhds near)]
  exact bd _ (mem_closedBall_self pos.le)

theorem BoundedGerms.equicont (germ : BoundedGerms v S x M)
    (pos : 0 ≤ M) {ε : ℝ} (he : 0 < ε) :
    ∃ B ∈ 𝓝 x, ∀ t ∈ B, ∀ e ∈ S, dist (v e t) (v e x) ≤ ε := by
  obtain ⟨d,h,r,U,cont,hr,op,sub,W,near,local_rep⟩ := germ
  have c : ContinuousAt (fun t => (2*M/r) * dist (h t) (h x)) x :=
    continuousAt_const.mul (cont.dist continuousAt_const)
  have small : ∀ᶠ t in 𝓝 x, (2*M/r) * dist (h t) (h x) < ε :=
    c.eventually (gt_mem_nhds (by simp [he]))
  refine ⟨W ∩ (h ⁻¹' closedBall (h x) (r/2) ∩ {t | (2*M/r) * dist (h t) (h x) < ε}),
    inter_mem near (inter_mem (cont (closedBall_mem_nhds _ (half_pos hr))) small),?_⟩
  rintro t ⟨ht,inB,l⟩ e hE
  obtain ⟨g,hg,bound,eq⟩ := local_rep e hE
  rw [eq _ ht,eq x (mem_of_mem_nhds near)]
  exact (bounded_local_variation hr pos op sub hg bound inB).trans (le_of_lt l)

theorem bounded_holomorphic_samples {K : Set X} (compact : IsCompact K)
    (T : E → F) (v : E → X → ℂ) (pos : 0 ≤ M)
    (rep : ∀ x ∈ K, BoundedGerms v S x M)
    (ctrl : ∀ e ∈ S, ∀ f ∈ S, ∀ r > (0 : ℝ),
      (∀ x ∈ K, dist (v e x) (v f x) ≤ r) → dist (T e) (T f) ≤ r) :
    TotallyBounded (T '' S) :=
  samples_totally_bounded compact T v
    (fun e he x hx => (rep x hx).bound e he)
    (fun _ h x hx => (rep x hx).equicont pos h) ctrl

end SmallHodge
end
end

-- ComplexCharts
section
/-!
Holomorphicity in a specified atlas. A germ is required to be complex
differentiable in every chart through its base point. The overlap
regularity needed to build examples can be supplied separately.
-/
noncomputable section
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {X : Type} [TopologicalSpace X] {d : ℕ} {x : X} {f g : X → ℂ} {U V : Set X}

structure ComplexCharts (X : Type) [TopologicalSpace X] (d : ℕ) where
  patches : Set (OpenPartialHomeomorph X (Fin d → ℂ))
  cover : ∀ x, ∃ e ∈ patches, x ∈ e.source

def ComplexCharts.HolAt (A : ComplexCharts X d) (f : X → ℂ) (x : X) : Prop :=
  ∀ e ∈ A.patches, x ∈ e.source → DifferentiableAt ℂ (f ∘ e.symm) (e x)

def ComplexCharts.Hol (A : ComplexCharts X d) (U : Set X) (f : X → ℂ) : Prop :=
  ∀ x ∈ U, A.HolAt f x

variable {A : ComplexCharts X d}

theorem ComplexCharts.HolAt.const (A : ComplexCharts X d) (x : X) (c : ℂ) :
    A.HolAt (fun _ => c) x :=
  fun _ _ _ => differentiableAt_const _

theorem ComplexCharts.HolAt.add (hf : A.HolAt f x) (hg : A.HolAt g x) :
    A.HolAt (fun y => f y + g y) x :=
  fun e he hx => (hf e he hx).add (hg e he hx)

theorem ComplexCharts.HolAt.sub (hf : A.HolAt f x) (hg : A.HolAt g x) :
    A.HolAt (fun y => f y - g y) x :=
  fun e he hx => (hf e he hx).sub (hg e he hx)

theorem ComplexCharts.HolAt.mul (hf : A.HolAt f x) (hg : A.HolAt g x) :
    A.HolAt (fun y => f y * g y) x :=
  fun e he hx => (hf e he hx).mul (hg e he hx)

theorem ComplexCharts.HolAt.congr (hf : A.HolAt f x) (h : f =ᶠ[𝓝 x] g) : A.HolAt g x := by
  intro e he hx
  have hlim : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [ContinuousAt,e.left_inv hx] using e.continuousAt_symm (e.map_source hx)
  exact (hf e he hx).congr_of_eventuallyEq (h.symm.comp_tendsto hlim)

theorem ComplexCharts.HolAt.cont (h : A.HolAt f x) : ContinuousAt f x := by
  obtain ⟨e,he,hx⟩ := A.cover x
  exact (e.symm.continuousAt_iff_continuousAt_comp_right hx).mpr (h e he hx).continuousAt

theorem ComplexCharts.Hol.cont (h : A.Hol U f) : ContinuousOn f U :=
  fun x hx => (h x hx).cont.continuousWithinAt

theorem ComplexCharts.Hol.pull (h : A.Hol U f)
    {e : OpenPartialHomeomorph X (Fin d → ℂ)} (he : e ∈ A.patches) :
    DifferentiableOn ℂ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := by
  intro y hy
  have a := h _ hy.2 e he (e.map_target hy.1)
  rw [e.right_inv hy.1] at a
  exact a.differentiableWithinAt

theorem ComplexCharts.Hol.limit {F : ℕ → X → ℂ} (h : ∀ n, A.Hol U (F n)) (op : IsOpen U)
    (lim : TendstoUniformlyOn F f atTop U) : A.Hol U f := by
  intro x hx e he hs
  have ul : TendstoUniformlyOn (fun n => F n ∘ e.symm) (f ∘ e.symm)
      atTop (e.target ∩ e.symm ⁻¹' U) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim ε pos] with n hn
    exact fun y hy => hn _ hy.2
  exact uniform_analytic (e.isOpen_inter_preimage_symm op) (fun n => (h n).pull he) ul
    ⟨e.map_source hs,by rwa [mem_preimage,e.left_inv hs]⟩

theorem ComplexCharts.germs {E : Type} {S : Set E} {v : E → X → ℂ} {M : ℝ}
    (A : ComplexCharts X d) (op : IsOpen U) (hx : x ∈ U)
    (hol : ∀ e ∈ S, A.Hol U (v e)) (bd : ∀ e ∈ S, ∀ y ∈ U, ‖v e y‖ ≤ M) :
    BoundedGerms v S x M := by
  obtain ⟨p,hp,hs⟩ := A.cover x
  have op' := p.isOpen_inter_preimage_symm op
  have inside : p x ∈ p.target ∩ p.symm ⁻¹' U := ⟨p.map_source hs,by rwa [mem_preimage,p.left_inv hs]⟩
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op'.mem_nhds inside)
  refine ⟨d,p,r,_,p.continuousAt hs,pos,op',sub,p.source,p.open_source.mem_nhds hs,?_⟩
  intro e he
  exact ⟨v e ∘ p.symm,(hol e he).pull hp,fun y hy => bd e he _ (sub hy).2,
    fun t ht => by rw [Function.comp_apply,p.left_inv ht]⟩

end SmallHodge
end
end

-- AnalyticTables
section
/-!
Banach spaces of bounded holomorphic tables with pointwise linear
relations. Extension by zero is used only to encode the sup norm.
Holomorphicity is imposed on the original open domains.
-/
noncomputable section
namespace SmallHodge
open Set Filter Metric BoundedContinuousFunction
open scoped Topology

structure TableEntry (I X : Type) where
  row : I
  pt : X

variable {I X : Type} [TopologicalSpace X] {d : ℕ} {A : ComplexCharts X d}
instance (I X : Type) : TopologicalSpace (TableEntry I X) := ⊥
instance (I X : Type) : DiscreteTopology (TableEntry I X) := ⟨rfl⟩

abbrev Entries (I X : Type) := TableEntry I X →ᵇ ℂ

def table (p : Entries I X) (i : I) (x : X) := p ⟨i,x⟩

structure AnalyticTables (A : ComplexCharts X d) (I : Type) where
  U : I → Set X
  op : ∀ i, IsOpen (U i)
  law : Submodule ℂ (I → X → ℂ)
  closed : IsClosed (law : Set (I → X → ℂ))
  congr : ∀ {f g : I → X → ℂ}, f ∈ law → (∀ i, EqOn (f i) (g i) (U i)) → g ∈ law

variable (R : AnalyticTables A I)

def AnalyticTables.space : Submodule ℂ (Entries I X) where
  carrier := {p | table p ∈ R.law ∧ (∀ i, A.Hol (R.U i) (table p i)) ∧
    ∀ i x, x ∉ R.U i → table p i x = 0}
  zero_mem' := ⟨R.law.zero_mem,fun _ x _ => ComplexCharts.HolAt.const A x 0,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro p q ⟨lp,hp,zp⟩ ⟨lq,hq,zq⟩
    refine ⟨R.law.add_mem lp lq,fun i x h => (hp i x h).add (hq i x h),?_⟩
    intro i x hx
    change table p i x + table q i x = 0
    rw [zp i x hx,zq i x hx,add_zero]
  smul_mem' := by
    rintro c p ⟨l,h,z⟩
    refine ⟨R.law.smul_mem c l,fun i x hx =>
      (ComplexCharts.HolAt.const A x c).mul (h i x hx),?_⟩
    intro i x hx
    change c * table p i x = 0
    rw [z i x hx,mul_zero]

abbrev AnalyticTables.B := ↥R.space

theorem AnalyticTables.space_closed : IsClosed (R.space : Set (Entries I X)) := by
  refine isClosed_of_closure_subset (fun p hp => ?_)
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp hp
  have eq (i : I) : TendstoUniformlyOn (fun n => table (u n) i) (table p i) atTop univ := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp lim ε he] with n hn
    rw [dist_comm] at hn
    exact fun x _ => lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := p) (g := u n) ⟨i,x⟩) hn
  have pt (i : I) (x : X) := (eq i).tendsto_at (mem_univ x)
  have hlim : Tendsto (fun n => table (u n)) atTop (𝓝 (table p)) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (pt i))
  refine ⟨R.closed.mem_of_tendsto hlim (Eventually.of_forall fun n => (hu n).1),
    fun i => ComplexCharts.Hol.limit (fun n => (hu n).2.1 i) (R.op i)
      ((eq i).mono (subset_univ _)),?_⟩
  intro i x hx
  exact tendsto_nhds_unique (pt i x) (tendsto_const_nhds.congr
    (fun n => ((hu n).2.2 i x hx).symm))

instance AnalyticTables.complete : CompleteSpace R.B := R.space_closed.completeSpace_coe

variable {R}

def AnalyticTables.atRow (b : R.B) := table b.val

theorem AnalyticTables.law_of (b : R.B) : AnalyticTables.atRow b ∈ R.law :=
  b.property.1

theorem AnalyticTables.hol_of (b : R.B) (i) : A.Hol (R.U i) (AnalyticTables.atRow b i) :=
  b.property.2.1 i

theorem AnalyticTables.zero_of (b : R.B) (i x) (h : x ∉ R.U i) :
    AnalyticTables.atRow b i x = 0 := b.property.2.2 i x h

theorem AnalyticTables.norm_row (b : R.B) (i x) :
    ‖AnalyticTables.atRow b i x‖ ≤ ‖b‖ := norm_coe_le_norm b.val ⟨i,x⟩

theorem AnalyticTables.eq_of_rows {b c : R.B}
    (h : ∀ i, EqOn (AnalyticTables.atRow b i) (AnalyticTables.atRow c i) (R.U i)) :
    b = c := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  rintro ⟨i,x⟩
  change AnalyticTables.atRow b i x = AnalyticTables.atRow c i x
  by_cases hx : x ∈ R.U i
  · exact h i hx
  rw [AnalyticTables.zero_of b _ _ hx,AnalyticTables.zero_of c _ _ hx]

theorem AnalyticTables.dist_rows {b c : R.B} {r : ℝ} (pos : 0 ≤ r)
    (h : ∀ i, ∀ x ∈ R.U i, dist (AnalyticTables.atRow b i x) (AnalyticTables.atRow c i x) ≤ r) :
    dist b c ≤ r := by
  apply (BoundedContinuousFunction.dist_le pos).mpr
  rintro ⟨i,x⟩
  change dist (AnalyticTables.atRow b i x) (AnalyticTables.atRow c i x) ≤ r
  by_cases hx : x ∈ R.U i
  · exact h i x hx
  rwa [AnalyticTables.zero_of b _ _ hx,AnalyticTables.zero_of c _ _ hx,dist_self]

end SmallHodge
end
end

-- TableMaps
section
/-!
A uniform method of constructing bounded holomorphic cochains and maps
between them from the local formulas on each overlap.
-/
noncomputable section
namespace SmallHodge
open Set Filter Metric BoundedContinuousFunction
open scoped Topology
open AnalyticTables
variable {I J X : Type} [TopologicalSpace X] {d : ℕ}
    {A : ComplexCharts X d} {R : AnalyticTables A I} {S : AnalyticTables A J}

theorem AnalyticTables.pack {f : I → X → ℂ} (law : f ∈ R.law)
    (hol : ∀ i, A.Hol (R.U i) (f i)) {C : ℝ} (pos : 0 ≤ C)
    (bd : ∀ i, ∀ x ∈ R.U i, ‖f i x‖ ≤ C) :
    ∃ b : R.B, ∀ i, EqOn (atRow b i) (f i) (R.U i) := by
  classical
  let g : TableEntry I X → ℂ := fun a => if a.pt ∈ R.U a.row then f a.row a.pt else 0
  have bounded (a : TableEntry I X) : ‖g a‖ ≤ C := by
    unfold g
    split
    · exact bd _ _ ‹_›
    simpa using pos
  let p : Entries I X := ofNormedAddCommGroupDiscrete g C bounded
  have ok (i) : EqOn (table p i) (f i) (R.U i) := fun x hx => if_pos hx
  have hp : p ∈ R.space := by
    refine ⟨R.congr law (fun i => (ok i).symm),?_,fun i x hx => if_neg hx⟩
    intro i x hx
    exact (hol i x hx).congr ((ok i).symm.eventuallyEq_of_mem ((R.op i).mem_nhds hx))
  exact ⟨⟨p,hp⟩,ok⟩

theorem AnalyticTables.map_rows (f : R.B → J → X → ℂ)
    (law : ∀ b, f b ∈ S.law) (hol : ∀ b j, A.Hol (S.U j) (f b j))
    {C : ℝ} (pos : 0 ≤ C) (bd : ∀ b j, ∀ x ∈ S.U j, ‖f b j x‖ ≤ C * ‖b‖)
    (add : ∀ b c j, ∀ x ∈ S.U j, f (b+c) j x = f b j x + f c j x)
    (smul : ∀ (t : ℂ) b j, ∀ x ∈ S.U j, f (t • b) j x = t * f b j x) :
    ∃ T : R.B →L[ℂ] S.B, ∀ b j, EqOn (atRow (T b) j) (f b j) (S.U j) := by
  choose g eq using fun b => pack (R := S) (law b) (hol b) (mul_nonneg pos (norm_nonneg _)) (bd b)
  let L : R.B →ₗ[ℂ] S.B := {
    toFun := g
    map_add' := by
      intro b c
      apply eq_of_rows
      intro j x hx
      change atRow (g (b+c)) j x = atRow (g b) j x + atRow (g c) j x
      rw [eq _ j hx,eq _ j hx,eq _ j hx,add _ _ _ _ hx]
    map_smul' := by
      intro t b
      apply eq_of_rows
      intro j x hx
      change atRow (g (t • b)) j x = t * atRow (g b) j x
      rw [eq _ j hx,eq _ j hx,smul _ _ _ _ hx] }
  have bounded (b) : ‖L b‖ ≤ C * ‖b‖ := by
    rw [← dist_zero_right]
    apply dist_rows (mul_nonneg pos (norm_nonneg _))
    intro j x hx
    change dist (atRow (g b) j x) 0 ≤ C * ‖b‖
    rw [eq _ _ hx,dist_zero_right]
    exact bd b j x hx
  exact ⟨L.mkContinuous C bounded,eq⟩

end SmallHodge
end
end

-- BallTables
section
/-!
Bounded holomorphic functions on an open ball, as a special case of
analytic tables. Joint continuity on the parameter set times the
closed ball gives continuity for the sup norm on the open ball.
-/
noncomputable section
namespace SmallHodge
open Set Filter Metric AnalyticTables
open scoped Topology
variable {d : ℕ}

def modelCharts (d : ℕ) : ComplexCharts (Fin d → ℂ) d where
  patches := {OpenPartialHomeomorph.refl _}
  cover := fun _ => ⟨_,rfl,mem_univ _⟩

theorem model_hol {f : (Fin d → ℂ) → ℂ} {x} :
    (modelCharts d).HolAt f x ↔ DifferentiableAt ℂ f x := by
  constructor
  · exact fun h => h _ rfl (mem_univ _)
  intro h e he _
  change e = OpenPartialHomeomorph.refl _ at he
  subst e
  exact h

def ballTables (x : Fin d → ℂ) (r : ℝ) : AnalyticTables (modelCharts d) Unit where
  U := fun _ => ball x r
  op := fun _ => isOpen_ball
  law := ⊤
  closed := isClosed_univ
  congr := fun _ _ => Submodule.mem_top

def rowEval {I X : Type} [TopologicalSpace X] {A : ComplexCharts X d}
    (R : AnalyticTables A I) (i : I) (x : X) : R.B →L[ℂ] ℂ :=
  let L : R.B →ₗ[ℂ] ℂ := {
    toFun b := atRow b i x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  L.mkContinuous 1 (fun b => by rw [one_mul]; exact norm_row b i x)

theorem ball_family {x : Fin d → ℂ} {r : ℝ} {J : Set ℝ} (compact : IsCompact J)
    (F : ℝ → (Fin d → ℂ) → ℂ)
    (cont : ContinuousOn (Function.uncurry F) (J ×ˢ closedBall x r))
    (hol : ∀ t ∈ J, ∀ y ∈ ball x r, DifferentiableAt ℂ (F t) y) :
    ∃ g : ℝ → (ballTables x r).B, ContinuousOn g J ∧
      ∀ t ∈ J, ∀ y ∈ ball x r, rowEval (ballTables x r) () y (g t) = F t y := by
  have K := compact.prod (isCompact_closedBall x r)
  obtain ⟨C,bd⟩ := K.exists_bound_of_continuousOn cont
  have pack_one (t : ℝ) (ht : t ∈ J) :
      ∃ b : (ballTables x r).B, ∀ y ∈ ball x r, atRow b () y = F t y := by
    obtain ⟨b,eq⟩ := pack (R := ballTables x r) (f := fun _ => F t)
      Submodule.mem_top (fun _ y hy => model_hol.mpr (hol t ht y hy))
      (C := max C 0) (le_max_right _ _)
      (fun _ y hy => (bd (t,y) ⟨ht,ball_subset_closedBall hy⟩).trans (le_max_left _ _))
    exact ⟨b,fun y hy => eq () hy⟩
  choose! g hg using pack_one
  refine ⟨g,?_,hg⟩
  have uc := K.uniformContinuousOn_of_continuous cont
  apply UniformContinuousOn.continuousOn
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,s⟩ := Metric.uniformContinuousOn_iff.mp uc _ (half_pos he)
  refine ⟨δ,hδ,fun u hu v hv near => lt_of_le_of_lt (dist_rows (half_pos he).le ?_) (half_lt_self he)⟩
  rintro ⟨⟩ y hy
  rw [hg u hu y hy,hg v hv y hy]
  have hy' : y ∈ closedBall x r := ball_subset_closedBall hy
  apply le_of_lt
  apply s (u,y) ⟨hu,hy'⟩ (v,y) ⟨hv,hy'⟩
  simpa [Prod.dist_eq] using near

end SmallHodge
end
end

-- AnalyticIntegral
section
/-!
An interval integral of functions holomorphic in several complex
parameters is holomorphic if the family is jointly continuous. Integrate
inside the Banach space of bounded holomorphic functions on a ball.
-/
noncomputable section
namespace SmallHodge
open Set Filter Metric AnalyticTables MeasureTheory
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {a b r : ℝ}

theorem analytic_integral_ball (F : ℝ → (Fin d → ℂ) → ℂ) (pos : 0 < r)
    (cont : ContinuousOn (Function.uncurry F) (uIcc a b ×ˢ closedBall x r))
    (hol : ∀ t ∈ uIcc a b, ∀ y ∈ ball x r, DifferentiableAt ℂ (F t) y) :
    DifferentiableAt ℂ (fun y => ∫ t in a..b, F t y) x := by
  obtain ⟨g,cg,rep⟩ := ball_family isCompact_uIcc F cont hol
  have int : IntervalIntegrable g volume a b := cg.intervalIntegrable
  let G := ∫ t in a..b, g t
  have dg := model_hol.mp (hol_of G () x (mem_ball_self pos))
  apply dg.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x pos] with y hy
  change (∫ t in a..b, F t y) = rowEval (ballTables x r) () y (∫ t in a..b, g t)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ int]
  exact intervalIntegral.integral_congr fun t ht => (rep t ht y hy).symm

theorem analytic_interval (F : ℝ → (Fin d → ℂ) → ℂ) (op : IsOpen U) (hx : x ∈ U)
    (cont : ContinuousOn (Function.uncurry F) (uIcc a b ×ˢ U))
    (hol : ∀ t ∈ uIcc a b, ∀ y ∈ U, DifferentiableAt ℂ (F t) y) :
    DifferentiableAt ℂ (fun y => ∫ t in a..b, F t y) x := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  exact analytic_integral_ball F pos (cont.mono (Set.prod_mono Subset.rfl sub))
    (fun t ht y hy => hol t ht y (sub (ball_subset_closedBall hy)))

end SmallHodge
end
end

-- CauchyParameter
section
/-!
The scalar Cauchy integral with holomorphic parameters. The difference
quotient at a moving point has a jointly holomorphic extension across
the zero hyperplane. Only one-variable Cauchy is used.
-/
noncomputable section
namespace SmallHodge
open Set Filter Metric Complex
open scoped Topology Real
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {c : ℂ} {r : ℝ}

theorem analytic_circle (F : ℂ → (Fin d → ℂ) → ℂ) (op : IsOpen U) (hx : x ∈ U)
    (pos : 0 ≤ r)
    (cont : ∀ z ∈ sphere c r, ∀ y ∈ U, ContinuousAt (Function.uncurry F) (z,y))
    (hol : ∀ z ∈ sphere c r, ∀ y ∈ U, DifferentiableAt ℂ (F z) y) :
    DifferentiableAt ℂ (fun y => ∮ z in C(c,r), F z y) x := by
  let G : ℝ → (Fin d → ℂ) → ℂ := fun t y => deriv (circleMap c r) t • F (circleMap c r t) y
  refine analytic_interval (a := 0) (b := 2*π) G op hx ?_ ?_
  · rintro ⟨t,y⟩ ⟨_,hy⟩
    have h : ContinuousAt (fun p : ℝ × (Fin d → ℂ) => deriv (circleMap c r) p.1) (t,y) := by
      simp_rw [deriv_circleMap]
      exact ((continuous_circleMap _ _).continuousAt.comp continuousAt_fst).mul continuousAt_const
    let k : ℝ × (Fin d → ℂ) → ℂ × (Fin d → ℂ) := fun p => (circleMap c r p.1,p.2)
    have hk : ContinuousAt k (t,y) :=
      ((continuous_circleMap _ _).continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    have hF : ContinuousAt (Function.uncurry F) (k (t,y)) :=
      cont _ (circleMap_mem_sphere c pos t) _ hy
    exact (h.smul (hF.comp (f := k) hk)).continuousWithinAt
  intro t _ y hy
  exact (differentiableAt_const (deriv (circleMap c r) t)).smul
    (hol _ (circleMap_mem_sphere c pos t) _ hy)

theorem analytic_dslope (F : ℂ → (Fin d → ℂ) → ℂ) (v : (Fin d → ℂ) → ℂ)
    (op : IsOpen U) (hx : x ∈ U) (pos : 0 < r)
    (into : ∀ y ∈ U, v y ∈ ball (0 : ℂ) r) (dv : ∀ y ∈ U, DifferentiableAt ℂ v y)
    (cont : ∀ z ∈ sphere (0 : ℂ) r, ∀ y ∈ U, ContinuousAt (Function.uncurry F) (z,y))
    (hol : ∀ z ∈ sphere (0 : ℂ) r, ∀ y ∈ U, DifferentiableAt ℂ (F z) y)
    (base : ∀ y ∈ U, DifferentiableAt ℂ (F 0) y)
    (line : ∀ y ∈ U, DifferentiableOn ℂ (fun z => F z y) (closedBall (0 : ℂ) r)) :
    DifferentiableAt ℂ (fun y => dslope (fun z => F z y) 0 (v y)) x := by
  let G : ℂ → (Fin d → ℂ) → ℂ := fun z y => (z - v y)⁻¹ • dslope (fun w => F w y) 0 z
  have eq (y) (hy : y ∈ U) :
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(0,r), G z y) = dslope (fun z => F z y) 0 (v y) := by
    have h₀ := closedBall_mem_nhds (0 : ℂ) pos
    have hc := (continuousOn_dslope h₀).2 ⟨(line y hy).continuousOn,(line y hy).differentiableAt h₀⟩
    apply Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (countable_singleton 0) (into y hy) hc
    intro z hz
    apply (differentiableAt_dslope_of_ne (show z ≠ 0 from hz.2)).mpr
    exact (line y hy).differentiableAt (closedBall_mem_nhds_of_mem hz.1)
  have nz (z) (hz : z ∈ sphere (0 : ℂ) r) : z ≠ 0 :=
    sphere_disjoint_ball.ne_of_mem hz (mem_ball_self pos)
  have nd (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) : z - v y ≠ 0 :=
    sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz (into y hy))
  have cg (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) :
      ContinuousAt (Function.uncurry G) (z,y) := by
    have p : ContinuousAt (fun a : ℂ × (Fin d → ℂ) => a.1 - v a.2) (z,y) :=
      continuousAt_fst.sub ((dv _ hy).continuousAt.comp continuousAt_snd)
    have d : ContinuousAt (fun a : ℂ × (Fin d → ℂ) =>
        a.1⁻¹ • (F a.1 a.2 - F 0 a.2)) (z,y) :=
      (continuousAt_fst.inv₀ (nz _ hz)).smul ((cont _ hz _ hy).sub
        ((base _ hy).continuousAt.comp continuousAt_snd))
    apply ((p.inv₀ (nd _ hz _ hy)).smul d).congr
    filter_upwards [continuousAt_fst.eventually_ne (nz _ hz)] with a ha
    simp only [Function.uncurry,G,dslope_of_ne _ ha,slope,sub_zero,vsub_eq_sub]
    rfl
  have hg (z) (hz : z ∈ sphere (0 : ℂ) r) (y) (hy : y ∈ U) : DifferentiableAt ℂ (G z) y := by
    simp only [G,dslope_of_ne _ (nz _ hz),slope,sub_zero,vsub_eq_sub]
    exact ((differentiableAt_const z |>.sub (dv _ hy)).inv (nd _ hz _ hy)).smul
      (differentiableAt_const z⁻¹ |>.smul ((hol _ hz _ hy).sub (base _ hy)))
  have dg := analytic_circle G op hx pos.le cg hg
  exact ((differentiableAt_const ((2 * π * I : ℂ)⁻¹)).smul dg).congr_of_eventuallyEq
    (eventually_of_mem (op.mem_nhds hx) fun y hy => (eq y hy).symm)

end SmallHodge
end
end

-- DirectionalHol
section
/-!
A Cauchy integral with a moving base point proves complex
differentiability of every directional derivative in a finite
coordinate space. No theorem about separate analyticity is needed.
-/
noncomputable section
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → ℂ}

theorem directional_hol (op : IsOpen U) (diff : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y v) U := by
  intro x hx
  let k : ℂ × (Fin d → ℂ) → (Fin d → ℂ) := fun p => p.2 + p.1 • v
  let F (z : ℂ) (y) := f (y + z • v)
  have dk : Differentiable ℂ k := by
    unfold k
    fun_prop
  have nb : k ⁻¹' U ∈ 𝓝 ((0 : ℂ),x) :=
    dk.continuous.continuousAt.preimage_mem_nhds
      (op.mem_nhds (show k (0,x) ∈ U by simpa [k] using hx))
  obtain ⟨r,pos,into⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nb
  have joint (z) (hz : z ∈ closedBall (0 : ℂ) r) (y) (hy : y ∈ ball x r) :
      DifferentiableAt ℂ (Function.uncurry F) (z,y) := by
    have inn : (z,y) ∈ closedBall ((0 : ℂ),x) r :=
      mem_closedBall.mpr (max_le (mem_closedBall.mp hz) (mem_ball.mp hy).le)
    exact (diff.differentiableAt (op.mem_nhds (into inn))).comp (z,y) (dk _)
  have param (z) (hz : z ∈ closedBall (0 : ℂ) r) (y) (hy : y ∈ ball x r) :
      DifferentiableAt ℂ (F z) y :=
    (joint z hz y hy).comp y ((differentiableAt_const z).prodMk differentiableAt_id)
  have line (y) (hy : y ∈ ball x r) :
      DifferentiableOn ℂ (fun z => F z y) (closedBall (0 : ℂ) r) :=
    fun z hz => ((joint z hz y hy).comp z (f := fun w => (w,y))
      (differentiableAt_id.prodMk (differentiableAt_const y))).differentiableWithinAt
  have h := analytic_dslope F (fun _ => 0) isOpen_ball (mem_ball_self (x := x) pos) pos
    (fun _ _ => mem_ball_self pos) (fun _ _ => differentiableAt_const _)
    (fun z hz y hy => (joint z (sphere_subset_closedBall hz) y hy).continuousAt)
    (fun z hz => param z (sphere_subset_closedBall hz))
    (param 0 (mem_closedBall_self pos.le)) line
  apply DifferentiableAt.differentiableWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hx] with y hy
  rw [dslope_same]
  have dl : HasDerivAt (fun z : ℂ => y + z • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have der : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using (diff.differentiableAt (op.mem_nhds hy)).hasFDerivAt
  exact (der.comp_hasDerivAt 0 dl).deriv.symm

end SmallHodge
end
end

-- HolomorphicSmooth
section
/-!
Smoothness of several-variable holomorphic maps with finite
coordinate domains. The inductive step uses each directional
derivative as a scalar-valued holomorphic function.
-/
noncomputable section
namespace SmallHodge
open Set
open scoped ContDiff Topology
variable {d : ℕ} {U : Set (Fin d → ℂ)}

theorem scalar_smooth (op : IsOpen U) {f : (Fin d → ℂ) → ℂ}
    (diff : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero => simpa using diff.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen op,contDiffOn_clm_apply]
    exact ⟨diff,by simp,fun v => ih (directional_hol op diff v)⟩

theorem finite_hol_smooth {I : Type} [Fintype I] (op : IsOpen U)
    {f : (Fin d → ℂ) → (I → ℂ)} (diff : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ f U := by
  have h : ContDiffOn ℂ ∞ f U := by
    apply contDiffOn_pi.mpr
    intro i
    exact scalar_smooth op (differentiableOn_pi.mp diff i)
  exact h.restrict_scalars ℝ

end SmallHodge
end
end

-- SmoothInverse
section
/-!
A left inverse for an immersed parametrization, smooth on a
neighborhood of the image point. Invertibility of the projected
derivative is an open condition.
-/
noncomputable section
namespace SupportDimension
open Set Filter
open scoped Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem smooth_local_inverse {f : E → E} {u : E}
    (smooth : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ f x)
    (der : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) u) :
    ∃ g : E → E, (∀ᶠ y in 𝓝 (f u), ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ x in 𝓝 u, g (f x) = x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have atU := smooth.self_of_nhds
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have st := atU.hasStrictFDerivAt' der nz
  let h := st.toOpenPartialHomeomorph f
  have hit : f u ∈ h.target := st.image_mem_toOpenPartialHomeomorph_target
  have pt : h.symm (f u) = u := st.localInverse_apply_image
  have lim : Tendsto h.symm (𝓝 (f u)) (𝓝 u) := by
    simpa only [ContinuousAt,pt] using h.continuousAt_symm hit
  let G := range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)
  have op : IsOpen G := ContinuousLinearEquiv.isOpen
  have inv : ∀ᶠ x in 𝓝 u, fderiv ℝ f x ∈ G :=
    (atU.continuousAt_fderiv nz).eventually (op.eventually_mem
      (show fderiv ℝ f u ∈ G from ⟨_,der.fderiv.symm⟩))
  refine ⟨h.symm,?_,st.eventually_left_inverse⟩
  filter_upwards [h.open_target.mem_nhds hit,lim.eventually smooth,lim.eventually inv]
    with y hy reg equiv
  obtain ⟨e,he⟩ := equiv
  apply h.contDiffAt_symm (f₀' := e) hy _ reg
  change HasFDerivAt f (e : E →L[ℝ] E) _
  rw [he]
  exact (reg.differentiableAt nz).hasFDerivAt

theorem smooth_left_inverse {f : E → F} {u : E}
    (smooth : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ f x)
    (inj : Function.Injective (fderiv ℝ f u)) :
    ∃ g : F → E, (∀ᶠ y in 𝓝 (f u), ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ x in 𝓝 u, g (f x) = x) := by
  let A := fderiv ℝ f u
  let P := A.toLinearMap.leftInverse.toContinuousLinearMap
  have iden : P.comp A = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext (fun x => LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective A.toLinearMap from inj)) x)
  have der : HasFDerivAt (P ∘ f) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) u := by
    have h := P.hasFDerivAt.comp u (smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (P ∘ f) (P.comp A) u at h
    rw [iden] at h
    exact h
  obtain ⟨g,reg,ret⟩ := smooth_local_inverse
    (smooth.mono (fun x hx => P.contDiff.contDiffAt.comp x hx)) der
  refine ⟨g ∘ P,?_,ret⟩
  exact (P.continuous.continuousAt.eventually reg).mono
    (fun y hy => hy.comp y P.contDiff.contDiffAt)

end SupportDimension
end
end

-- LiftAtlas
section
/-!
Charts in the official sense, without the requirement that the whole
space be connected. This allows iterated hyperplane sections to split
into components without a Chow theorem for those individual components.
-/
noncomputable section
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}

structure LiftChart (C : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  h : HSpace n → HChartSpace d
  lift : HolLiftInto C U g
  op : IsOpen V
  image : (fun u => projPt (g u)) '' U = C ∩ V
  cont : ContinuousOn h (C ∩ V)
  ret : ∀ u ∈ U, h (projPt (g u)) = u
  inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

def HasCharts (C : Set (HSpace n)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∃ A : LiftChart C d, x ∈ A.V

theorem smooth_charts (sm : SmoothProj n d C) : HasCharts C d := by
  intro x hx
  obtain ⟨U,V,g,h,lift,op,vx,img,cont,ret,inj⟩ := sm.2.2 x hx
  exact ⟨⟨U,V,g,h,lift,op,img,cont,ret,inj⟩,vx⟩

theorem LiftChart.coordinate (A : LiftChart C d) {x} (hx : x ∈ C ∩ A.V) :
    A.h x ∈ A.U ∧ projPt (A.g (A.h x)) = x := by
  obtain ⟨u,hu,rfl⟩ := (show x ∈ (fun u => projPt (A.g u)) '' A.U by rw [A.image]; exact hx)
  rw [A.ret _ hu]
  exact ⟨hu,rfl⟩

end SupportDimension
end
end
-- LocalSmooth
section
/-!
A smooth ambient retraction germ at every point of a projective
manifold in the problem's coordinates. The given chart inverse
is only continuous. The inverse of the projected immersion below
supplies the smooth retraction.
-/
noncomputable section
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology ContDiff

theorem proj_infty {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ ∞ (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))

variable {n d : ℕ} {X : Set (HSpace n)}

theorem LiftChart.smooth (A : LiftChart X d) {u} (hu : u ∈ A.U) :
    ContDiffAt ℝ ∞ (fun y => projPt (A.g y)) u :=
  (proj_infty (A.lift.2.2 u hu).1).comp u
    ((SmallHodge.finite_hol_smooth A.lift.1 A.lift.2.1).contDiffAt (A.lift.1.mem_nhds hu))

theorem LiftChart.retract (A : LiftChart X d) {x} (hx : x ∈ X ∩ A.V) :
    ∃ r : HSpace n → HSpace n,
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y ∧ (y ∈ X → r y = y) ∧ r y ∈ X := by
  let f := fun u => projPt (A.g u)
  obtain ⟨hu,he⟩ := A.coordinate hx
  have fe : f (A.h x) = x := he
  have sm : ∀ᶠ z in 𝓝 (A.h x), ContDiffAt ℝ ∞ f z :=
    eventually_of_mem (A.lift.1.mem_nhds hu) (fun _ hz => A.smooth hz)
  obtain ⟨g,reg,inv⟩ := smooth_left_inverse sm (A.inj _ hu)
  have eq : g x = A.h x := by
    have h : g (f (A.h x)) = A.h x := inv.self_of_nhds
    rwa [fe] at h
  rw [fe] at reg
  have lim : Tendsto g (𝓝 x) (𝓝 (A.h x)) := by
    simpa only [ContinuousAt,eq] using reg.self_of_nhds.continuousAt
  have near : ∀ᶠ y in 𝓝[X ∩ A.V] x, g (f (A.h y)) = A.h y :=
    (A.cont x hx).eventually inv
  rw [eventually_nhdsWithin_iff] at near
  refine ⟨f ∘ g,?_⟩
  filter_upwards [reg,lim (A.lift.1.mem_nhds hu),near,A.op.mem_nhds hx.2]
    with y hg hy hgy hv
  refine ⟨(A.smooth hy).comp y hg,?_,(A.lift.2.2 _ hy).2⟩
  intro inX
  have e : f (A.h y) = y := (A.coordinate ⟨inX,hv⟩).2
  have ret := hgy ⟨inX,hv⟩
  rw [e] at ret
  exact (congrArg f ret).trans e

end SupportDimension
end
end

-- SmoothPatches
section
/-!
Local smooth retractions glue by composition. Each is first cut off
to the identity in the ambient vector space. At any point at least
one factor maps its neighborhood into X, and subsequent factors
fix X pointwise. No uniqueness of nearest points is needed.
-/
noncomputable section
namespace SupportDimension
open Set Filter
open scoped Topology ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E}

theorem cut_off_retraction {x : E} (r : E → E)
    (localR : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y ∧ (y ∈ X → r y = y) ∧ r y ∈ X) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ y ∈ X, g y = y) ∧ ∀ᶠ y in 𝓝 x, g y ∈ X := by
  obtain ⟨d,pos,sub⟩ := Euclidean.nhds_basis_closedBall.mem_iff.mp localR
  let c : ContDiffBump (toEuclidean x) :=
    ⟨d/2,d,half_pos pos,half_lt_self pos⟩
  let g := fun y => y + c (toEuclidean y) • (r y - y)
  have outside (y) (hy : y ∉ Euclidean.closedBall x d) : g y = y := by
    have h : d ≤ dist (toEuclidean y) (toEuclidean x) := (lt_of_not_ge hy).le
    simp [g,c.zero_of_le_dist h]
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ Euclidean.closedBall x d
    · have cc : ContDiff ℝ ∞ (fun z => c (toEuclidean z)) :=
        c.contDiff.comp (ContinuousLinearEquiv.contDiff _)
      exact contDiffAt_id.add (cc.contDiffAt.smul ((sub hy).1.sub contDiffAt_id))
    · apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [Euclidean.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      exact outside _ hz
  · intro y hx
    by_cases hy : y ∈ Euclidean.closedBall x d
    · simp [g,(sub hy).2.1 hx]
    · exact outside _ hy
  · filter_upwards [Euclidean.ball_mem_nhds (x := x) (half_pos pos)] with y hy
    have one : c (toEuclidean y) = 1 :=
      c.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simpa [g,one] using (show r y ∈ X from (sub (Euclidean.ball_subset_closedBall
      (show y ∈ Euclidean.ball x d from lt_trans hy (half_lt_self pos)))).2.2)

def FixNear (X W : Set E) : Prop :=
  ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ y ∈ X, g y = y) ∧
    ∀ x ∈ W, x ∈ X → ∀ᶠ y in 𝓝 x, g y ∈ X

omit [FiniteDimensional ℝ E] in
theorem FixNear.union {V W : Set E} (a : FixNear X V) (b : FixNear X W) :
    FixNear X (V ∪ W) := by
  obtain ⟨f,hf,ff,af⟩ := a
  obtain ⟨g,hg,gf,ag⟩ := b
  refine ⟨g ∘ f,hg.comp hf,fun x hx => by rw [Function.comp_apply,ff x hx,gf x hx],?_⟩
  intro x hx mx
  rcases hx with hv|hw
  · filter_upwards [af x hv mx] with y hy
    rw [Function.comp_apply,gf _ hy]
    exact hy
  · have lim : Tendsto f (𝓝 x) (𝓝 x) := by
      simpa only [ContinuousAt,ff x mx] using (hf.continuous.continuousAt (x := x))
    exact lim.eventually (ag x hw mx)

theorem compose_retractions (compact : IsCompact X)
    (loc : ∀ x ∈ X, ∃ r : E → E,
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ r y ∧ (y ∈ X → r y = y) ∧ r y ∈ X) :
    ∃ (V : Set E) (g : E → E), IsOpen V ∧ X ⊆ V ∧ ContDiff ℝ ∞ g ∧ MapsTo g V X ∧
      ∀ x ∈ X, g x = x := by
  have h : FixNear X X := by
    refine compact.induction_on (p := FixNear X)
      ⟨id,contDiff_id,fun _ _ => rfl,fun _ hx => (notMem_empty _ hx).elim⟩ ?_
      (fun _ _ => FixNear.union) ?_
    · rintro V W inc ⟨f,hf,fix,near⟩
      exact ⟨f,hf,fix,fun x hx => near _ (inc hx)⟩
    · intro x hx
      obtain ⟨r,hr⟩ := loc x hx
      obtain ⟨g,hg,fg,eg⟩ := cut_off_retraction r hr
      exact ⟨interior (g ⁻¹' X),mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr eg),
        g,hg,fg,fun _ h _ => mem_interior_iff_mem_nhds.mp h⟩
  obtain ⟨g,hg,fg,eg⟩ := h
  exact ⟨interior (g ⁻¹' X),g,isOpen_interior,
    fun x hx => mem_interior_iff_mem_nhds.mpr (eg x hx hx),hg,fun y h => show y ∈ g ⁻¹' X from interior_subset h,fg⟩

end SupportDimension
end
end

-- TubeAux
section
namespace SmallNerve
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
noncomputable section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Reused from @scipher888, PR #366223.
/-! ### Part 7: Compactness and Nearest-Point Tubular Retraction for `SmoothProj n d X` -/

private lemma sum_mul_star_eq_sum_norm_sq {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

private lemma sum_norm_sq_pos_of_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hpos : 0 < ‖z j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀))

private lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [sum_mul_star_eq_sum_norm_sq]
  exact_mod_cast (sum_norm_sq_pos_of_ne_zero hz).ne'

private lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

private lemma continuousOn_projPt (n : ℕ) :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  refine continuousOn_pi.mpr fun ij => ?_
  refine ContinuousOn.div
    (((continuous_apply ij.1).continuousOn).mul
      (continuous_star.comp (continuous_apply ij.2)).continuousOn)
    (continuousOn_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).continuousOn).mul
        (continuous_star.comp (continuous_apply j)).continuousOn)
    (fun z hz => sum_mul_star_ne_zero hz)

lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := {z | ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1}
  let SX : Set (Fin (n + 1) → ℂ) := S ∩ {z | ∀ f ∈ eqs, MvPolynomial.eval z f = 0}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).norm.pow 2)) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (n + 1) → ℂ)]
    refine ⟨1, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hle : ‖z j‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      have h1 : ∑ i : Fin (n + 1), ‖z i‖ ^ 2 = 1 := hz
      linarith
    nlinarith [norm_nonneg (z j)]
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hSX_closed : IsClosed {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} := by
    have heq : {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} =
        ⋂ f ∈ eqs, {z | MvPolynomial.eval z f = 0} := by
      ext z; simp
    rw [heq]
    refine isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  have hSX_comp : IsCompact SX := hS_comp.inter_right hSX_closed
  have hSX_ne0 : SX ⊆ {z : Fin (n + 1) → ℂ | z ≠ 0} := by
    intro z hz h0
    have h1 : ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1 := hz.1
    rw [h0] at h1
    simp at h1
  have himg : projPt '' SX = X := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem _).mpr ⟨z, hSX_ne0 hz, rfl, hz.2⟩
    · intro hx
      obtain ⟨z, hz0, rfl, hzeq⟩ := (hmem x).mp hx
      have hpos : 0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hz0
      let r : ℝ := Real.sqrt (∑ j : Fin (n + 1), ‖z j‖ ^ 2)
      have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
      let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
      have hc0 : c ≠ 0 := by dsimp only [c]; exact_mod_cast (inv_pos.mpr hrpos).ne'
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc0 z⟩
      · change ∑ j : Fin (n + 1), ‖c * z j‖ ^ 2 = 1
        have hsq : ∀ j, ‖c * z j‖ ^ 2 = r⁻¹ ^ 2 * ‖z j‖ ^ 2 := fun j => by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hrpos).le]
        simp_rw [hsq, ← Finset.mul_sum]
        have hr2 : r ^ 2 = ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := Real.sq_sqrt hpos.le
        rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hrpos.ne')]
      · intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        have hsc : MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
          rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdeg : ∑ i : Fin (n + 1), d i = e := by
            have := he (MvPolynomial.mem_support_iff.mp hd)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
          have hprod : ∏ i : Fin (n + 1), (c • z) i ^ d i = c ^ e * ∏ i : Fin (n + 1), z i ^ d i := by
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, hdeg]
          rw [hprod]; ring
        rw [hsc, hzeq f hf, mul_zero]
  rw [← himg]
  exact hSX_comp.image_of_continuousOn ((continuousOn_projPt n).mono hSX_ne0)
end
end SmallNerve
end
section
noncomputable section
namespace SmallHodge
open OMA.S_wp_hodge_conjecture
variable {X : Type} [TopologicalSpace X] {q : ℕ}

def side (q : ℕ) (i : Fin (q+2)) : Simplex q (BarySimplex (q+1)) :=
  ⟨_root_.stdSimplex.map i.succAbove,_root_.stdSimplex.continuous_map i.succAbove⟩

theorem side_face (s : Simplex (q+1) X) (i) : simplexFace s i = s.comp (side q i) := rfl

def weight {m : ℕ} (i : Fin m) : ℚ := (-1 : ℚ)^i.val

def lands (C : Set X) (s : Simplex q X) := ∀ t, s t ∈ C
end SmallHodge
end
end
-- VertexModel
section
/-!
Model a simplex by an affine simplex whose vertices depend only
on the chosen point labels. The affine formula and restriction
to every face commute, including repeated vertices.
-/
noncomputable section
namespace SmallHodge
open Set OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q r : ℕ}

def vert (q : ℕ) (i : Fin (q+1)) : BarySimplex q :=
  _root_.stdSimplex.vertex i

theorem side_vert (i : Fin (q+2)) (j : Fin (q+1)) :
    side q i (vert q j) = vert (q+1) (i.succAbove j) :=
  _root_.stdSimplex.map_vertex i.succAbove j

def affineModel (v : Fin (q+1) → E) : Simplex q E where
  toFun t := ∑ i, t.val i • v i
  continuous_toFun := continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)

theorem affineModel_vertex (v : Fin (q+1) → E) (i) : affineModel v (vert q i) = v i := by
  change (∑ j, (Pi.single i (1 : ℝ) : Fin (q+1) → ℝ) j • v j) = v i
  simp [Pi.single_apply,ite_smul]

theorem affineModel_map (v : Fin (q+1) → E) (f : Fin (r+1) → Fin (q+1)) (t : BarySimplex r) :
    affineModel v (_root_.stdSimplex.map f t) = affineModel (v ∘ f) t := by
  change (∑ j, (FunOnFinite.linearMap ℝ ℝ f t.val) j • v j) = ∑ i, t.val i • v (f i)
  simp only [FunOnFinite.linearMap_apply_apply,Finset.sum_smul]
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ f (fun i => t.val i • v (f i)))
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem affineModel_face (v : Fin (q+2) → E) (i) :
    simplexFace (affineModel v) i = affineModel (v ∘ i.succAbove) :=
  ContinuousMap.ext (affineModel_map _ _)

theorem affineModel_sub {v : Fin (q+1) → E} {U : Set E} (conv : Convex ℝ U)
    (sub : ∀ i, v i ∈ U) : lands U (affineModel v) := by
  intro t
  exact conv.sum_mem (fun i _ => t.property.1 i) t.property.2 (fun i _ => sub i)

def vertexModel (p : E → E) (s : Simplex q E) :=
  affineModel (fun i => p (s (vert q i)))

theorem vertexModel_face (p : E → E) (s : Simplex (q+1) E) (i) :
    simplexFace (vertexModel p s) i = vertexModel p (simplexFace s i) := by
  unfold vertexModel
  rw [affineModel_face]
  apply congrArg affineModel
  funext j
  change p (s (vert (q+1) (i.succAbove j))) = p (s (side q i (vert q j)))
  rw [side_vert]

end SmallHodge
end
end

-- SmoothAffine
section
/-!
Globally smooth extensions in the precise affine integration
coordinates of the problem. Flat affine maps and degenerate
faces are included.
-/
noncomputable section
namespace SmallHodge
open Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

def affineExtension (v : Fin (q+1) → E) (x : Param q) :=
  (1 - ∑ i,x i) • v 0 + ∑ i,x i • v i.succ

theorem affineExtension_eval (v : Fin (q+1) → E) (t : BarySimplex q) :
    affineExtension v (fun i => t.val i.succ) = affineModel v t := by
  have eq := t.property.2
  rw [Fin.sum_univ_succ] at eq
  change (1 - ∑ i : Fin q,t.val i.succ) • v 0 + ∑ i : Fin q,t.val i.succ • v i.succ =
    ∑ i, t.val i • v i
  rw [Fin.sum_univ_succ,show 1 - ∑ i : Fin q,t.val i.succ = t.val 0 from
    sub_eq_iff_eq_add.mpr eq.symm]

theorem affineExtension_smooth (v : Fin (q+1) → E) :
    ContDiff ℝ ∞ (affineExtension v) := by
  have ev (i : Fin q) : ContDiff ℝ ∞ (fun x : Param q => x i) :=
    (ContinuousLinearMap.proj i : Param q →L[ℝ] ℝ).contDiff
  exact ((contDiff_const.sub (ContDiff.sum fun i _ => ev i)).smul contDiff_const).add
    (ContDiff.sum fun i _ => (ev i).smul contDiff_const)

def smoothProjection (r : E → E) (reg : ContDiff ℝ ∞ r) (s : Simplex q E) : Simplex q E :=
  ⟨r ∘ s,reg.continuous.comp s.continuous⟩

theorem smoothProjection_affine (r : E → E) (reg : ContDiff ℝ ∞ r)
    (v : Fin (q+1) → E) :
    IsSmoothSimplex (smoothProjection r reg (affineModel v)) := by
  refine ⟨r ∘ affineExtension v,contDiff_infty.mp (reg.comp (affineExtension_smooth v)),?_⟩
  intro t
  exact congrArg r (affineExtension_eval v t)

end SmallHodge
end
end

-- LocalAux
section
namespace SmallLocal
open OMA.S_wp_hodge_conjecture
open scoped BigOperators
noncomputable section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Reused from @scipher888, PR #366223.
-- Modified convexity to star convexity. Extracted and adapted the retraction chain map.
def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

private lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : Simplex k A) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

lemma pushChain_comp {k : ℕ} {A B C_ : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C_]
    (f : C(B, C_)) (g : C(A, B)) (c : Chain k A) :
    pushChain f (pushChain g c) = pushChain (f.comp g) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, pushChain_single, pushChain_single]
    rfl

lemma pushChain_id {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    pushChain (ContinuousMap.id A) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single]
    rfl

private lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

lemma boundary_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain (k + 1) A) :
    boundary k (pushChain f c) = pushChain f (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, boundary_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushChain_single]
    rfl

lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro s hs; exact absurd rfl hs

lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c₁ c₂ : Chain k E} (h₁ : ChainIn X c₁) (h₂ : ChainIn X c₂) :
    ChainIn X (c₁ + c₂) := by
  intro s hs t
  have : c₁ s ≠ 0 ∨ c₂ s ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (by simp [h.1, h.2])
  rcases this with h | h
  · exact h₁ s h t
  · exact h₂ s h t

lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (q : ℚ) (hc : ChainIn X c) :
    ChainIn X (q • c) := by
  intro s hs t
  have : c s ≠ 0 := by
    intro h0; exact hs (by simp [h0])
  exact hc s this t

lemma chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ S, ChainIn X (f i)) :
    ChainIn X (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chainIn_zero X
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact chainIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (s : Simplex k E) (q : ℚ) (hs : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s q) := by
  intro σ hσ t
  by_cases hEq : σ = s
  · subst hEq; exact hs t
  · exact absurd (Finsupp.single_eq_of_ne hEq) hσ

lemma chainIn_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Set A} {Y : Set B} {f : C(A, B)} (hf : ∀ x ∈ X, f x ∈ Y)
    {c : Chain k A} (hc : ChainIn X c) :
    ChainIn Y (pushChain f c) := by
  have hsum : pushChain f c = ∑ s ∈ c.support, Finsupp.single (f.comp s) (c s) := by
    rw [pushChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_single (f.comp s) (c s) fun t => hf (s t) (hc s hs0 t)

private lemma chainIn_univ {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    ChainIn Set.univ c := fun _ _ _ => trivial

/-! ### Part 2: Affine simplices and affine chains inside `BarySimplex m` -/

def stdVert (m : ℕ) (j : Fin (m + 1)) : BarySimplex m :=
  ⟨fun r => if r = j then (1 : ℝ) else 0, by
    refine ⟨fun r => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

private def affSimplex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    Simplex k (BarySimplex m) where
  toFun t :=
    ⟨fun r => ∑ i : Fin (k + 1), t.val i * (v i).val r, by
      refine ⟨fun r => Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 r), ?_⟩
      calc (∑ r : Fin (m + 1), ∑ i : Fin (k + 1), t.val i * (v i).val r)
          = ∑ i : Fin (k + 1), ∑ r : Fin (m + 1), t.val i * (v i).val r := Finset.sum_comm
        _ = ∑ i : Fin (k + 1), t.val i * ∑ r : Fin (m + 1), (v i).val r :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin (k + 1), t.val i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(v i).property.2, mul_one]
        _ = 1 := t.property.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => ?_
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

private lemma affSimplex_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    (affSimplex v t).val r = ∑ i : Fin (k + 1), t.val i * (v i).val r := rfl

private lemma affSimplex_stdVert_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (a : Fin (k + 1)) : affSimplex v (stdVert k a) = v a := by
  ext r
  change ∑ i : Fin (k + 1), (if i = a then (1 : ℝ) else 0) * (v i).val r = (v a).val r
  simp

private lemma affSimplex_stdVert (m : ℕ) :
    affSimplex (stdVert m) = ContinuousMap.id (BarySimplex m) := by
  ext t r
  change ∑ i : Fin (m + 1), t.val i * (if r = i then (1 : ℝ) else 0) = t.val r
  simp

private lemma affSimplex_comp {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    (affSimplex v).comp (affSimplex w) = affSimplex (fun i => affSimplex v (w i)) := by
  ext t r
  change (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r) =
    ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r
  calc (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), t.val i * (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    _ = ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), t.val i * ((w i).val j * (v j).val r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

private lemma stdSimplex_map_eq_affSimplex {k : ℕ} (i : Fin (k + 2)) :
    (⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩ :
      Simplex k (BarySimplex (k + 1))) =
    affSimplex (stdVert (k + 1) ∘ i.succAbove) := by
  ext t r
  change (Finsupp.mapDomain i.succAbove (Finsupp.equivFunOnFinite.symm t.val)) r =
    ∑ a : Fin (k + 1), t.val a * if r = i.succAbove a then (1 : ℝ) else 0
  by_cases hr : ∃ a : Fin (k + 1), i.succAbove a = r
  · rcases hr with ⟨a₀, rfl⟩
    rw [Finsupp.mapDomain_apply (Fin.succAbove_right_injective)]
    change t.val a₀ = ∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0
    have hsum : (∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0) =
        ∑ a : Fin (k + 1), if a = a₀ then t.val a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = a₀
      · subst h; simp
      · have hne : i.succAbove a₀ ≠ i.succAbove a := fun heq =>
          h (Fin.succAbove_right_injective heq).symm
        simp [h, hne]
    rw [hsum]; simp
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : r ≠ i.succAbove a := fun h => hr ⟨a, h.symm⟩
    simp [hne]

private lemma simplexFace_affSimplex {k m : ℕ}
    (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affSimplex v) i = affSimplex (v ∘ i.succAbove) := by
  unfold simplexFace
  rw [stdSimplex_map_eq_affSimplex, affSimplex_comp]
  congr 1
  funext a
  exact affSimplex_stdVert_apply v (i.succAbove a)

private def bary {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : BarySimplex m :=
  ⟨fun r => (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (v i).val r, by
    refine ⟨fun r => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (v i).property.1 r), ?_⟩
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum : (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r) = (k : ℝ) + 1 := by
      calc (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r)
          = ∑ _i : Fin (k + 1), (1 : ℝ) := Finset.sum_congr rfl fun i _ => (v i).property.2
        _ = (k : ℝ) + 1 := by simp
    rw [hsum]
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp⟩

private lemma affSimplex_bary {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    affSimplex v (bary w) = bary (fun i => affSimplex v (w i)) := by
  ext r
  simp only [affSimplex_apply, bary]
  calc (∑ j : Fin (l + 1), ((1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j * (v j).val r := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = (1 / ((k : ℝ) + 1)) * ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), (w i).val j * (v j).val r :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), (w i).val j * (v j).val r := by
        rw [Finset.sum_comm]

/-! ### Part 3: Affine chains, cone operator, and `∂² = 0` -/

private abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private def evalAff {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affSimplex v) (1 : ℚ))

private lemma evalAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    evalAff (Finsupp.single v q) = Finsupp.single (affSimplex v) q := by
  simp [evalAff]

private def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

private lemma affBoundary_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (q : ℚ) :
    affBoundary k m (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [affBoundary]

private lemma evalAff_affBoundary {k m : ℕ} (c : AffChain (k + 1) m) :
    evalAff (affBoundary k m c) = boundary k (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, evalAff_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAff_single, simplexFace_affSimplex]

private def affCone {k m : ℕ} (p : BarySimplex m) : AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons p v) (1 : ℚ))

private lemma affCone_single {k m : ℕ} (p : BarySimplex m)
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affCone p (Finsupp.single v q) = Finsupp.single (Fin.cons p v) q := by
  simp [affCone]

private def aug {m : ℕ} : AffChain 0 m →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

private lemma aug_single {m : ℕ} (v : Fin 1 → BarySimplex m) (q : ℚ) :
    aug (Finsupp.single v q) = q := by
  simp [aug]

private lemma affBoundary_affCone_zero {m : ℕ} (p : BarySimplex m) (c : AffChain 0 m) :
    affBoundary 0 m (affCone p c) = c - aug c • Finsupp.single (fun _ => p) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, aug_single, Fin.sum_univ_two]
    have h0 : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by
      funext a; fin_cases a; rfl
    have h1 : Fin.cons p v ∘ (1 : Fin 2).succAbove = fun _ => p := by
      funext a; fin_cases a; rfl
    rw [h0, h1]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      sub_eq_add_neg]
    simp

private lemma affBoundary_affCone_succ {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
    affBoundary (k + 1) m (affCone p c) = c - affCone p (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, affBoundary_single, Fin.sum_univ_succ]
    have h0 : Fin.cons p v ∘ (0 : Fin (k + 3)).succAbove = v := by
      funext a; simp
    have hsucc : ∀ i : Fin (k + 2),
        Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
      intro i
      funext a
      cases a using Fin.cases with
      | zero => simp [Fin.succAbove]
      | succ b =>
        simp only [Function.comp_apply, Fin.cons_succ]
        have hidx : i.succ.succAbove b.succ = (i.succAbove b).succ := by
          ext
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2 <;> (simp_all [Fin.lt_def, Fin.castSucc]; try omega)
        rw [hidx, Fin.cons_succ]
    rw [h0, Fin.val_zero, pow_zero, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
      map_smul, map_sum, sub_eq_add_neg, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsucc i, affCone_single, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]

private lemma succAbove_comp_swap {k : ℕ} {i : Fin (k + 3)} {r : Fin (k + 2)}
    (hir : i.val ≤ r.val) :
    r.succ.succAbove ∘ (⟨i.val, by omega⟩ : Fin (k + 2)).succAbove =
      i.succAbove ∘ r.succAbove := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove]
  ext
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [Fin.lt_def, Fin.castSucc] <;> omega

private lemma double_face_cancel {k : ℕ} {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (g : (Fin (k + 1) → α) → M) (v : Fin (k + 3) → α) :
    (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) = 0 := by
  classical
  have hprod : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) =
      ∑ p : Fin (k + 3) × Fin (k + 2),
        ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, ← pow_add]
  rw [hprod]
  let P := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)
  let Q_ := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.1.val ≤ p.2.val)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)]
  change (∑ p ∈ P, _) + (∑ p ∈ Q_, _) = 0
  suffices hneg : (∑ p ∈ Q_, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      -(∑ p ∈ P, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) by
    rw [hneg, add_neg_cancel]
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun p hp => (p.2.succ, (⟨p.1.val, by
    have hle := (Finset.mem_filter.mp hp).2; omega⟩ : Fin (k + 2)))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [P, Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x => x.2.val) heq
    dsimp at h1 h2
    exact Prod.ext (Fin.ext h2) (Fin.succ_inj.mp h1)
  · intro q hq
    simp only [Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hgt : q.2.val < q.1.val := not_le.mp hq
    let p : Fin (k + 3) × Fin (k + 2) :=
      (⟨q.2.val, by omega⟩, ⟨q.1.val - 1, by omega⟩)
    refine ⟨p, ?_, ?_⟩
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
    · apply Prod.ext
      · apply Fin.ext; dsimp [p]; omega
      · apply Fin.ext; dsimp [p]
  · intro p hp
    have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
    have hcomp : p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        p.1.succAbove ∘ p.2.succAbove := succAbove_comp_swap hle
    have hfun : v ∘ p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        v ∘ p.1.succAbove ∘ p.2.succAbove := by
      funext x; exact congrArg v (congrFun hcomp x)
    rw [hfun]
    have hpow : (-1 : ℚ) ^ (p.2.succ.val + p.1.val) = -((-1 : ℚ) ^ (p.1.val + p.2.val)) := by
      rw [Fin.val_succ, show p.2.val + 1 + p.1.val = (p.1.val + p.2.val) + 1 by omega,
        pow_succ, mul_neg_one]
    change -((-1 : ℚ) ^ (p.1.val + p.2.val) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      ((-1 : ℚ) ^ (p.2.succ.val + p.1.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)
    rw [hpow, neg_smul]

private def affMap {k m m' : ℕ} (f : BarySimplex m → BarySimplex m') :
    AffChain k m →ₗ[ℚ] AffChain k m' :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (f ∘ v) (1 : ℚ))

private lemma affMap_single {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affMap f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [affMap]

private lemma evalAff_affMap {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (c : AffChain k l) :
    evalAff (affMap (affSimplex v) c) = pushChain (affSimplex v) (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affMap_single, evalAff_single, evalAff_single, pushChain_single, affSimplex_comp]
    rfl

private lemma affMap_affCone {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (p : BarySimplex m) (c : AffChain k m) :
    affMap f (affCone p c) = affCone (f p) (affMap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affCone_single, affMap_single, affMap_single, affCone_single]
    congr 1
    funext a
    cases a using Fin.cases <;> simp

/-! ### Part 4: Universal barycentric subdivision `subdiv` and chain homotopy `homotop` -/

private def subdiv : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain k m
  | 0, _, v => Finsupp.single v 1
  | k + 1, _, v =>
    affCone (bary v) (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove))

private def homotop : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain (k + 1) m
  | 0, _, _ => 0
  | k + 1, _, v =>
    affCone (bary v) (Finsupp.single v 1 - subdiv (k + 1) v -
      ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove))

private lemma affMap_subdiv {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (subdiv k w) = subdiv k (affSimplex f ∘ w)
  | 0, w => by simp [subdiv, affMap_single]
  | k + 1, w => by
    rw [subdiv, subdiv, affMap_affCone, affSimplex_bary, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_subdiv f k (w ∘ i.succAbove)]
    rfl

private lemma affMap_homotop {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (homotop k w) = homotop k (affSimplex f ∘ w)
  | 0, w => by simp [homotop]
  | k + 1, w => by
    rw [homotop, homotop, affMap_affCone, affSimplex_bary]
    congr 1
    rw [map_sub, map_sub, affMap_single, affMap_subdiv, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_homotop f k (w ∘ i.succAbove)]
    rfl

private lemma affBoundary_subdiv :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary k m (subdiv (k + 1) v) =
        ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [subdiv, affBoundary_affCone_zero]
    have haug : aug (∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove)) = 0 := by
      simp only [subdiv]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, aug_single, aug_single]
      norm_num
    rw [haug, zero_smul, sub_zero]
  | k + 1, m, v => by
    rw [subdiv, affBoundary_affCone_succ]
    have hzero : affBoundary k m
        (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary k m (((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • subdiv k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_subdiv k m (v ∘ i.succAbove)]
        rfl
      simp_rw [hterm]
      exact double_face_cancel (fun w => subdiv k w) v
    rw [hzero, map_zero, sub_zero]

private lemma affBoundary_homotop_zero (m : ℕ) (v : Fin 1 → BarySimplex m) :
    affBoundary 0 m (homotop 0 v) = Finsupp.single v 1 - subdiv 0 v := by
  simp [homotop, subdiv]

private lemma affBoundary_homotop_succ :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary (k + 1) m (homotop (k + 1) v) =
        Finsupp.single v 1 - subdiv (k + 1) v -
          ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have h0 : affBoundary 0 m (Finsupp.single v 1 - subdiv 1 v -
        ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • homotop 0 (v ∘ i.succAbove)) = 0 := by
      simp only [homotop, smul_zero, Finset.sum_const_zero, sub_zero, map_sub,
        affBoundary_single, affBoundary_subdiv, one_smul]
      have heq : (∑ i : Fin 2, Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) =
          ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [subdiv]
      rw [heq, sub_self]
    rw [h0, map_zero, sub_zero]
  | k + 1, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have hzero : affBoundary (k + 1) m (Finsupp.single v 1 - subdiv (k + 2) v -
        ∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sub, map_sub, affBoundary_single, one_smul, affBoundary_subdiv, map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary (k + 1) m (((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) 1 -
          ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove) -
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • homotop k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_homotop_succ k m (v ∘ i.succAbove), smul_sub, smul_sub]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        double_face_cancel (fun w => homotop k w) v, sub_zero]
      have h1 : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) (1 : ℚ)) =
          ∑ i : Fin (k + 3), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [h1, sub_sub_sub_cancel_right, sub_self]
    rw [hzero, map_zero, sub_zero]

/-! ### Part 5: Subdivision and homotopy operators on singular chains `Chain k E` -/

private def subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (subdiv k (stdVert k))))

private def homotopChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (homotop k (stdVert k))))

private lemma subdivChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    subdivChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (subdiv k (stdVert k))) := by
  simp [subdivChain]

private lemma homotopChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    homotopChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (homotop k (stdVert k))) := by
  simp [homotopChain]

private lemma boundary_subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary k (subdivChain (k + 1) c) = subdivChain k (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [subdivChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_subdiv, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subdivChain_single, map_smul, map_smul]
    congr 1
    unfold simplexFace
    rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
        stdVert (k + 1) ∘ i.succAbove := by
      funext a; exact affSimplex_stdVert_apply _ a
    rw [hcomp]

private lemma boundary_homotopChain_zero {E : Type*} [TopologicalSpace E] (c : Chain 0 E) :
    boundary 0 (homotopChain 0 c) = c - subdivChain 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single s q =>
    rw [homotopChain_single, subdivChain_single, map_smul, boundary_pushChain,
      ← evalAff_affBoundary, affBoundary_homotop_zero, map_sub, map_sub,
      evalAff_single, pushChain_single, affSimplex_stdVert, ContinuousMap.comp_id,
      smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma boundary_homotopChain_succ (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary (k + 1) (homotopChain (k + 1) c) + homotopChain k (boundary k c) =
      c - subdivChain (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    have h := congrArg₂ (· + ·) hx hy
    have hlhs : boundary (k + 1) (homotopChain (k + 1) x) +
        boundary (k + 1) (homotopChain (k + 1) y) +
        (homotopChain k (boundary k x) + homotopChain k (boundary k y)) =
        (boundary (k + 1) (homotopChain (k + 1) x) + homotopChain k (boundary k x)) +
        (boundary (k + 1) (homotopChain (k + 1) y) + homotopChain k (boundary k y)) := by abel
    rw [hlhs, h]
    abel
  | single s q =>
    rw [homotopChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_homotop_succ,
      map_sub, map_sub, map_sub, map_sub, evalAff_single, pushChain_single,
      affSimplex_stdVert, ContinuousMap.comp_id, map_sum, map_sum, subdivChain_single,
      smul_sub, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsum : (∑ i : Fin (k + 2), homotopChain k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))) =
        ∑ i : Fin (k + 2), pushChain s (evalAff (((-1 : ℚ) ^ i.val) • homotop k (stdVert (k + 1) ∘ i.succAbove))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [homotopChain_single, map_smul, map_smul]
      congr 1
      unfold simplexFace
      rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_homotop]
      have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
          stdVert (k + 1) ∘ i.succAbove := by
        funext a; exact affSimplex_stdVert_apply _ a
      rw [hcomp]
    rw [hsum]
    abel

private lemma chainIn_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (subdivChain k c) := by
  have hsum : subdivChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (subdiv k (stdVert k))) := by
    rw [subdivChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

private lemma chainIn_homotopChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (homotopChain k c) := by
  have hsum : homotopChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (homotop k (stdVert k))) := by
    rw [homotopChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

private lemma isCycle_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    IsCycle (subdivChain k c) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (subdivChain (j + 1) c) = 0
    rw [boundary_subdivChain, hc, map_zero]

private lemma boundary_homotopChain_of_isCycle {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    boundary k (homotopChain k c) = c - subdivChain k c := by
  cases k with
  | zero => exact boundary_homotopChain_zero c
  | succ j =>
    have h := boundary_homotopChain_succ j c
    have hc' : boundary j c = 0 := hc
    rw [hc', map_zero, add_zero] at h
    exact h

/-! ### Part 6: Iterated subdivision and mesh-diameter contraction -/

private lemma chainIn_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact chainIn_subdivChain ih

private lemma isCycle_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) {c : Chain k E} (hc : IsCycle c) :
    IsCycle ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact isCycle_subdivChain ih

private lemma exists_homotopy_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hY : ChainIn Y c) (hc : IsCycle c) :
    ∃ b : Chain (k + 1) E, ChainIn Y b ∧ boundary k b = c - (subdivChain k)^[r] c := by
  refine ⟨∑ t ∈ Finset.range r, homotopChain k ((subdivChain k)^[t] c), ?_, ?_⟩
  · refine chainIn_sum (Finset.range r) _ fun t _ => ?_
    exact chainIn_homotopChain (chainIn_subdivIter t hY)
  · rw [map_sum]
    have hterm : ∀ t ∈ Finset.range r,
        boundary k (homotopChain k ((subdivChain k)^[t] c)) =
          (subdivChain k)^[t] c - (subdivChain k)^[t + 1] c := by
      intro t _
      rw [boundary_homotopChain_of_isCycle (isCycle_subdivIter t hc), Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hterm]
    clear hterm
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      abel

/-- Affine-level iterated subdivision operator `AffChain k m →ₗ[ℚ] AffChain k m`. -/
private def subdivAff (k m : ℕ) : AffChain k m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v : Fin (k + 1) → BarySimplex m => subdiv k v)

private lemma subdivAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    subdivAff k m (Finsupp.single v q) = q • subdiv k v := by
  simp [subdivAff]

private lemma subdivChain_evalAff {k m : ℕ} (c : AffChain k m) :
    subdivChain k (evalAff c) = evalAff (subdivAff k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [evalAff_single, subdivChain_single, subdivAff_single, map_smul,
      ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex v ∘ stdVert k = v := by
      funext a; exact affSimplex_stdVert_apply v a
    rw [hcomp]

private lemma subdivChain_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain k A) :
    subdivChain k (pushChain f c) = pushChain f (subdivChain k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, subdivChain_single, subdivChain_single, map_smul, pushChain_comp]

private lemma subdivIter_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) (s : Simplex k E) :
    (subdivChain k)^[r] (Finsupp.single s (1 : ℚ)) =
      pushChain s (evalAff ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ)))) := by
  induction r with
  | zero =>
    simp [evalAff_single, pushChain_single, affSimplex_stdVert]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, subdivChain_pushChain, subdivChain_evalAff,
      Function.iterate_succ_apply']

/-! ### Part 7: Metric diameter contraction in `BarySimplex m` -/

private lemma dist_le_one_barySimplex {m : ℕ} (x y : BarySimplex m) :
    dist x y ≤ 1 := by
  rw [Subtype.dist_eq, dist_pi_le_iff zero_le_one]
  intro r
  rw [Real.dist_eq]
  have hx0 : 0 ≤ x.val r := x.property.1 r
  have hy0 : 0 ≤ y.val r := y.property.1 r
  have hx1 : x.val r ≤ 1 := by
    calc x.val r ≤ ∑ i : Fin (m + 1), x.val i :=
          Finset.single_le_sum (fun i _ => x.property.1 i) (Finset.mem_univ r)
      _ = 1 := x.property.2
  have hy1 : y.val r ≤ 1 := by
    calc y.val r ≤ ∑ i : Fin (m + 1), y.val i :=
          Finset.single_le_sum (fun i _ => y.property.1 i) (Finset.mem_univ r)
      _ = 1 := y.property.2
  rw [abs_le]
  constructor <;> linarith

private lemma dist_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (x y : BarySimplex k) :
    dist (affSimplex v x) (affSimplex v y) ≤ D := by
  rw [Subtype.dist_eq, dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq, affSimplex_apply, affSimplex_apply]
  have hdiff : (∑ i : Fin (k + 1), x.val i * (v i).val r) -
      (∑ j : Fin (k + 1), y.val j * (v j).val r) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r) := by
    have h1 : (∑ i : Fin (k + 1), x.val i * (v i).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc x.val i * (v i).val r = x.val i * (∑ j : Fin (k + 1), y.val j) * (v i).val r := by
            rw [y.property.2, mul_one]
        _ = (∑ j : Fin (k + 1), x.val i * y.val j) * (v i).val r := by rw [Finset.mul_sum]
        _ = ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := Finset.sum_mul _ _ _
    have h2 : (∑ j : Fin (k + 1), y.val j * (v j).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v j).val r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc y.val j * (v j).val r = (∑ i : Fin (k + 1), x.val i) * y.val j * (v j).val r := by
            rw [x.property.2, one_mul]
        _ = (∑ i : Fin (k + 1), x.val i * y.val j) * (v j).val r := by rw [Finset.sum_mul]
        _ = ∑ i : Fin (k + 1), x.val i * y.val j * (v j).val r := Finset.sum_mul _ _ _
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)|
      ≤ ∑ i : Fin (k + 1), |∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (x.property.1 i) (y.property.1 j))]
        have hcoord : |(v i).val r - (v j).val r| ≤ D := by
          have := dist_le_pi_dist (v i).val (v j).val r
          rw [Real.dist_eq] at this
          exact this.trans (hv i j)
        exact mul_le_mul_of_nonneg_left hcoord (mul_nonneg (x.property.1 i) (y.property.1 j))
    _ = D := by
        have : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D) =
            (∑ i : Fin (k + 1), x.val i) * (∑ j : Fin (k + 1), y.val j) * D := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [this, x.property.2, y.property.2, one_mul, one_mul]

private lemma dist_bary_vertex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (a : Fin (k + 1)) :
    dist (bary v) (v a) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq]
  change |(1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r| ≤ _
  have hdiff : (1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r =
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hsum_va : (∑ i : Fin (k + 1), (v a).val r) = ((k : ℝ) + 1) * (v a).val r := by
      simp
    have herase : (∑ i : Fin (k + 1), ((v i).val r - (v a).val r)) =
        ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), sub_self, zero_add]
    rw [← herase, Finset.sum_sub_distrib, hsum_va]
    field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
  have hcard : (Finset.univ.erase a).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    omega
  calc (1 / ((k : ℝ) + 1)) * |∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r)|
      ≤ (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, |(v i).val r - (v a).val r| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / ((k : ℝ) + 1)) * ∑ _i ∈ Finset.univ.erase a, D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        have := dist_le_pi_dist (v i).val (v a).val r
        rw [Real.dist_eq] at this
        exact this.trans (hv i a)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        ring

private lemma dist_bary_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (t : BarySimplex k) :
    dist (bary v) (affSimplex v t) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq, affSimplex_apply]
  have hdiff : (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r =
      ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
    calc (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r
        = (∑ i : Fin (k + 1), t.val i) * (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [t.property.2, one_mul]
      _ = (∑ i : Fin (k + 1), t.val i * (bary v).val r) - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [Finset.sum_mul]
      _ = ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r)|
      ≤ ∑ i : Fin (k + 1), |t.val i * ((bary v).val r - (v i).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), t.val i * (((k : ℝ) / ((k : ℝ) + 1)) * D) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (t.property.1 i)]
        have hcoord : |(bary v).val r - (v i).val r| ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
          have := dist_le_pi_dist (bary v).val (v i).val r
          rw [Real.dist_eq] at this
          exact this.trans (dist_bary_vertex_le hD v hv i)
        exact mul_le_mul_of_nonneg_left hcoord (t.property.1 i)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [← Finset.sum_mul, t.property.2, one_mul]

private lemma support_affCone_mem {k m : ℕ} (p : BarySimplex m) (c : AffChain k m)
    {w : Fin (k + 2) → BarySimplex m} (hw : affCone p c w ≠ 0) :
    ∃ w' : Fin (k + 1) → BarySimplex m, c w' ≠ 0 ∧ w = Fin.cons p w' := by
  have hsum : affCone p c = ∑ w' ∈ c.support, Finsupp.single (Fin.cons p w') (c w') := by
    rw [affCone, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun w' _ => by simp
  rw [hsum, Finsupp.finsetSum_apply] at hw
  obtain ⟨w', hw'mem, hw'ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  refine ⟨w', Finsupp.mem_support_iff.mp hw'mem, ?_⟩
  by_contra hne
  exact hw'ne (Finsupp.single_eq_of_ne hne)

private lemma subdiv_support_diam :
    ∀ (k m : ℕ) {D : ℝ}, 0 ≤ D →
      ∀ (v : Fin (k + 1) → BarySimplex m),
        (∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D) →
        ∀ w : Fin (k + 1) → BarySimplex m, subdiv k v w ≠ 0 →
          (∀ c : Fin (k + 1), ∃ t : BarySimplex k, w c = affSimplex v t) ∧
          (∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D)
  | 0, m, D, hD, v, _, w, hw => by
    have heq : w = v := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    refine ⟨fun c => ⟨stdVert 0 c, (affSimplex_stdVert_apply w c).symm⟩, fun a b => ?_⟩
    have : a = b := Fin.ext (by omega)
    subst this; simp
  | k + 1, m, D, hD, v, hv, w, hw => by
    simp only [subdiv] at hw
    obtain ⟨w', hw'ne, rfl⟩ := support_affCone_mem (bary v) _ hw
    rw [Finsupp.finsetSum_apply] at hw'ne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'ne
    have hsub_ne : subdiv k (v ∘ i.succAbove) w' ≠ 0 := by
      intro h0; exact hi (by simp [h0])
    have hv_i : ∀ a b : Fin (k + 1), dist ((v ∘ i.succAbove) a) ((v ∘ i.succAbove) b) ≤ D :=
      fun a b => hv (i.succAbove a) (i.succAbove b)
    obtain ⟨hconv', hdiam'⟩ := subdiv_support_diam k m hD (v ∘ i.succAbove) hv_i w' hsub_ne
    have hconv_v : ∀ c : Fin (k + 1), ∃ t : BarySimplex (k + 1), w' c = affSimplex v t := by
      intro c
      obtain ⟨t', ht'⟩ := hconv' c
      refine ⟨affSimplex (stdVert (k + 1) ∘ i.succAbove) t', ?_⟩
      rw [ht']
      have hface := simplexFace_affSimplex v i
      unfold simplexFace at hface
      rw [stdSimplex_map_eq_affSimplex] at hface
      exact (congrArg (fun (f : Simplex k (BarySimplex m)) => f t') hface).symm
    have hratio : ((k : ℝ) / ((k : ℝ) + 1)) ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine ⟨fun c => ?_, fun a b => ?_⟩
    · cases c using Fin.cases with
      | zero =>
        refine ⟨bary (stdVert (k + 1)), ?_⟩
        rw [Fin.cons_zero, affSimplex_bary]
        congr 1
        funext j; exact (affSimplex_stdVert_apply v j).symm
      | succ c' =>
        rw [Fin.cons_succ]
        exact hconv_v c'
    · cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp; positivity
        | succ b' =>
          rw [Fin.cons_zero, Fin.cons_succ]
          obtain ⟨t, ht⟩ := hconv_v b'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          rw [Fin.cons_succ, Fin.cons_zero, dist_comm]
          obtain ⟨t, ht⟩ := hconv_v a'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
        | succ b' =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact (hdiam' a' b').trans (mul_le_mul_of_nonneg_right hratio hD)

private lemma subdivAffIter_diam (k : ℕ) :
    ∀ r : ℕ, ∀ w : Fin (k + 1) → BarySimplex k,
      ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))) w ≠ 0 →
        ∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by
  intro r
  induction r with
  | zero =>
    intro w hw a b
    have heq : w = stdVert k := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    simpa using dist_le_one_barySimplex (stdVert k a) (stdVert k b)
  | succ r ih =>
    intro w hw a b
    rw [Function.iterate_succ_apply'] at hw
    set c := (subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))
    have hsum : subdivAff k k c = ∑ v ∈ c.support, c v • subdiv k v := by
      rw [subdivAff, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hsum, Finsupp.finsetSum_apply] at hw
    obtain ⟨v, hvmem, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hsub_ne : subdiv k v w ≠ 0 := by
      intro h0; exact hvne (by simp [h0])
    have hv_diam := ih v (Finsupp.mem_support_iff.mp hvmem)
    have hD0 : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by positivity
    have hstep := (subdiv_support_diam k k hD0 v hv_diam w hsub_ne).2 a b
    simpa [pow_succ'] using hstep

/-! ### Part 8: Compactness of `BarySimplex j` and Lebesgue number lemma -/

private lemma isCompact_barySimplex (j : ℕ) :
    IsCompact (Set.univ : Set (BarySimplex j)) := by
  have hsub : _root_.stdSimplex ℝ (Fin (j + 1)) ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ r : Fin (j + 1), x r := Finset.single_le_sum (fun r _ => hx.1 r) (Finset.mem_univ i)
      _ = 1 := hx.2
  have hclosed : IsClosed (_root_.stdSimplex ℝ (Fin (j + 1))) := by
    have heq : _root_.stdSimplex ℝ (Fin (j + 1)) =
        (⋂ i : Fin (j + 1), {x : Fin (j + 1) → ℝ | 0 ≤ x i}) ∩
        {x : Fin (j + 1) → ℝ | ∑ i : Fin (j + 1), x i = 1} := by
      ext x; simp [_root_.stdSimplex]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  have hcomp_box : IsCompact (Set.pi Set.univ (fun _ : Fin (j + 1) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have : CompactSpace (BarySimplex j) :=
    isCompact_iff_compactSpace.mp (hcomp_box.of_isClosed_subset hclosed hsub)
  exact isCompact_univ


/-- Version of the subdivision argument with a diameter target.
The Lebesgue-number step is replaced by uniform continuity. -/
lemma diameter_subdivision {E : Type} [MetricSpace E]
    {Y : Set E} {ε : ℝ} (pos : 0 < ε)
    {j : ℕ} (a : Chain j E) (haY : ChainIn Y a) (haCyc : IsCycle a) :
    ∃ u : Chain j E, ChainIn Y u ∧ IsCycle u ∧
      (∀ s, u s ≠ 0 → ∀ x y, dist (s x) (s y) < ε) ∧
      ∃ b : Chain (j+1) E, ChainIn Y b ∧ boundary j b = a - u := by
  classical
  have hex : ∀ s ∈ a.support,
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (w : Fin (j + 1) → BarySimplex j),
          (∀ p q : Fin (j + 1), dist (w p) (w q) < δ) →
          ∀ x y, dist (s (affSimplex w x)) (s (affSimplex w y)) < ε := by
    intro s _
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_barySimplex j).uniformContinuousOn_of_continuous s.continuous.continuousOn)
      ε pos
    refine ⟨δ, hδpos, fun w hw x y => hδ _ (Set.mem_univ _) _ (Set.mem_univ _) ?_⟩
    let D := Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
    have hD_lt : D < δ := by
      rw [Finset.sup'_lt_iff]
      intro p _
      exact hw p.1 p.2
    have hD_nonneg : 0 ≤ D := le_trans dist_nonneg
      (Finset.le_sup' (f := fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
        (Finset.mem_univ ((0 : Fin (j + 1)), (0 : Fin (j + 1)))))
    have hv : ∀ a c : Fin (j + 1), dist (w a) (w c) ≤ D := fun a c =>
      Finset.le_sup' (f := fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
        (Finset.mem_univ (a, c))
    exact lt_of_le_of_lt (dist_affSimplex_le hD_nonneg w hv x y) hD_lt
  choose δf hδpos hδsmall using hex
  -- Uniform positive lower bound δ across the finite support of `a`
  let δ : ℝ :=
    if hne : a.support.Nonempty then
      a.support.attach.inf' (Finset.attach_nonempty_iff.mpr hne) (fun s => δf s.1 s.2)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro s _
      exact hδpos s.1 s.2
    · exact one_pos
  have hδ_le : ∀ (s : Simplex j E) (hs : s ∈ a.support), δ ≤ δf s hs := by
    intro s hs
    have hne : a.support.Nonempty := ⟨s, hs⟩
    dsimp only [δ]
    rw [dif_pos hne]
    exact Finset.inf'_le (f := fun x : {x // x ∈ a.support} => δf x.1 x.2) (Finset.mem_attach _ ⟨s, hs⟩)
  -- Choose iteration count r with `(j / (j + 1))^r < δ`
  have hq_nonneg : (0 : ℝ) ≤ (j : ℝ) / ((j : ℝ) + 1) := by positivity
  have hq_lt_one : (j : ℝ) / ((j : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have htend : Filter.Tendsto (fun r : ℕ => ((j : ℝ) / ((j : ℝ) + 1)) ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp htend δ hδ_pos)
  have hpow_lt : ((j : ℝ) / ((j : ℝ) + 1)) ^ r < δ := by
    have h := hr r le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nonneg r)] at h
    exact h
  -- Set u = subdivChain^[r] a and extract b from telescoping homotopy
  refine ⟨(subdivChain j)^[r] a, chainIn_subdivIter r haY, isCycle_subdivIter r haCyc, ?_,
    exists_homotopy_subdivIter r haY haCyc⟩
  -- Verify the diameter bound for every simplex in the support of `u`
  intro σ hσ
  have ha_eq : a = ∑ s ∈ a.support, a s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single a]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => by simp
  have hu_eq : (subdivChain j)^[r] a =
      ∑ s ∈ a.support, a s • ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) := by
    have hlin : ∀ m : ℕ, ∀ (f : Simplex j E → Chain j E),
        (subdivChain j)^[m] (∑ s ∈ a.support, a s • f s) =
          ∑ s ∈ a.support, a s • (subdivChain j)^[m] (f s) := by
      intro m f
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, map_sum]
        refine Finset.sum_congr rfl fun s _ => by
          rw [map_smul, Function.iterate_succ_apply']
    conv_lhs => rw [ha_eq]
    exact hlin r (fun s => Finsupp.single s (1 : ℚ))
  rw [hu_eq, Finsupp.finsetSum_apply] at hσ
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  have hiter_ne : ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) σ ≠ 0 := by
    intro h0; exact hsne (by simp [h0])
  rw [subdivIter_single] at hiter_ne
  set c := (subdivAff j j)^[r] (Finsupp.single (stdVert j) (1 : ℚ))
  have hpush_eq : pushChain s (evalAff c) =
      ∑ w ∈ c.support, Finsupp.single (s.comp (affSimplex w)) (c w) := by
    have heval : evalAff c = ∑ w ∈ c.support, Finsupp.single (affSimplex w) (c w) := by
      rw [evalAff, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w _ => by simp
    rw [heval, map_sum]
    refine Finset.sum_congr rfl fun w _ => pushChain_single s (affSimplex w) (c w)
  rw [hpush_eq, Finsupp.finsetSum_apply] at hiter_ne
  obtain ⟨w, hwmem, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hiter_ne
  have hσ_eq : σ = s.comp (affSimplex w) := by
    by_contra hne
    exact hwne (Finsupp.single_eq_of_ne hne)
  subst hσ_eq
  have hw_diam : ∀ p q : Fin (j + 1), dist (w p) (w q) < δf s hs := fun p q =>
    lt_of_le_of_lt (subdivAffIter_diam j r w (Finsupp.mem_support_iff.mp hwmem) p q)
      (lt_of_lt_of_le hpow_lt (hδ_le s hs))
  exact hδsmall s hs w hw_diam


/-! ### Part 6: `∂ ∘ ∂ = 0`, Singular Homology `Homology q A`, and Mayer–Vietoris Finiteness -/

private lemma succAbove_comp_succAbove_comm {k : ℕ} {i : Fin (k + 3)} {j : Fin (k + 2)}
    (hij : j.castSucc < i) :
    i.succAbove ∘ j.succAbove =
      j.castSucc.succAbove ∘ (i.pred (fun h => by subst h; exact Fin.not_lt_zero _ hij)).succAbove := by
  funext a
  ext
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def] at hij ⊢
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_pred] at * <;> omega

private lemma boundary_boundary {k : ℕ} {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 2) E) : boundary k (boundary (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [boundary_single, map_smul, map_sum]
    suffices h : (∑ i : Fin (k + 3), boundary k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))) = 0 by
      rw [h, smul_zero]
    have hterm : ∀ i : Fin (k + 3),
        boundary k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val)) =
          ∑ j : Fin (k + 2),
            Finsupp.single (simplexFace (simplexFace s i) j) ((-1 : ℚ) ^ (i.val + j.val)) := by
      intro i
      rw [boundary_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, pow_add]
    simp_rw [hterm]
    let term (i : Fin (k + 3)) (j : Fin (k + 2)) : Chain k E :=
      Finsupp.single (simplexFace (simplexFace s i) j) ((-1 : ℚ) ^ (i.val + j.val))
    have hsplit : (∑ i : Fin (k + 3), ∑ j : Fin (k + 2), term i j) =
        (∑ p ∈ (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => p.2.castSucc < p.1),
          term p.1 p.2) +
        (∑ p ∈ (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => ¬ p.2.castSucc < p.1),
          term p.1 p.2) := by
      rw [Finset.sum_filter_add_sum_filter_not, Fintype.sum_prod_type]
    rw [hsplit]
    let S₁ := (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => p.2.castSucc < p.1)
    let S₂ := (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))).filter (fun p => ¬ p.2.castSucc < p.1)
    have hne0 : ∀ {i : Fin (k + 3)} {j : Fin (k + 2)}, j.castSucc < i → i ≠ 0 :=
      fun h h0 => by subst h0; exact Fin.not_lt_zero _ h
    have hneg : ∑ p ∈ S₁, term p.1 p.2 = -(∑ p ∈ S₂, term p.1 p.2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp => (p.2.castSucc, p.1.pred (hne0 (Finset.mem_filter.mp hp).2)))
        ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.le_def,
          Fin.val_castSucc, Fin.val_pred]
        have : p.2.val < p.1.val := hlt
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have hlt₁ : p₁.2.castSucc < p₁.1 := (Finset.mem_filter.mp hp₁).2
        have hlt₂ : p₂.2.castSucc < p₂.1 := (Finset.mem_filter.mp hp₂).2
        have h1 : p₁.2.castSucc = p₂.2.castSucc := congrArg Prod.fst heq
        have h2 : p₁.1.pred (hne0 hlt₁) = p₂.1.pred (hne0 hlt₂) := congrArg Prod.snd heq
        apply Prod.ext
        · ext; have := congrArg Fin.val h2; simp only [Fin.val_pred] at this
          have : p₁.2.val < p₁.1.val := hlt₁
          have : p₂.2.val < p₂.1.val := hlt₂
          omega
        · ext; simpa using congrArg Fin.val h1
      · intro q hq
        have hle : q.1 ≤ q.2.castSucc := not_lt.mp (Finset.mem_filter.mp hq).2
        have hq1_lt : q.1.val < k + 2 := by
          have h1 : q.1.val ≤ q.2.val := hle
          have h2 : q.2.val < k + 2 := q.2.isLt
          omega
        refine ⟨(q.2.succ, ⟨q.1.val, hq1_lt⟩), ?_, ?_⟩
        · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
            Fin.val_castSucc, Fin.val_succ]
          have : q.1.val ≤ q.2.val := hle
          omega
        · apply Prod.ext
          · ext; simp
          · ext; simp
      · intro p hp
        have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
        have hface : simplexFace (simplexFace s p.1) p.2 =
            simplexFace (simplexFace s p.2.castSucc) (p.1.pred (hne0 hlt)) := by
          have hcomp := succAbove_comp_succAbove_comm hlt
          have h1 := stdSimplex_map_eq_affSimplex p.1
          have h2 := stdSimplex_map_eq_affSimplex p.2
          have h3 := stdSimplex_map_eq_affSimplex p.2.castSucc
          have h4 := stdSimplex_map_eq_affSimplex (p.1.pred (hne0 hlt))
          have hl : (⟨_root_.stdSimplex.map p.1.succAbove, _root_.stdSimplex.continuous_map p.1.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map p.2.succAbove, _root_.stdSimplex.continuous_map p.2.succAbove⟩ =
              affSimplex (stdVert (k + 2) ∘ (p.1.succAbove ∘ p.2.succAbove)) := by
            rw [h1, h2, affSimplex_comp]
            congr 1; funext a; exact affSimplex_stdVert_apply _ _
          have hr : (⟨_root_.stdSimplex.map p.2.castSucc.succAbove,
                _root_.stdSimplex.continuous_map p.2.castSucc.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map (p.1.pred (hne0 hlt)).succAbove,
                _root_.stdSimplex.continuous_map (p.1.pred (hne0 hlt)).succAbove⟩ =
              affSimplex (stdVert (k + 2) ∘
                (p.2.castSucc.succAbove ∘ (p.1.pred (hne0 hlt)).succAbove)) := by
            rw [h3, h4, affSimplex_comp]
            congr 1; funext a; exact affSimplex_stdVert_apply _ _
          have hlr : (⟨_root_.stdSimplex.map p.1.succAbove, _root_.stdSimplex.continuous_map p.1.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map p.2.succAbove, _root_.stdSimplex.continuous_map p.2.succAbove⟩ =
              (⟨_root_.stdSimplex.map p.2.castSucc.succAbove,
                _root_.stdSimplex.continuous_map p.2.castSucc.succAbove⟩ :
              Simplex (k + 1) (BarySimplex (k + 2))).comp
              ⟨_root_.stdSimplex.map (p.1.pred (hne0 hlt)).succAbove,
                _root_.stdSimplex.continuous_map (p.1.pred (hne0 hlt)).succAbove⟩ := by
            rw [hl, hr, hcomp]
          ext t
          exact congrArg s (congrArg (fun f : Simplex k (BarySimplex (k + 2)) => f t) hlr)
        dsimp only [term]
        rw [hface, ← Finsupp.single_neg]
        congr 1
        have hp1 : 1 ≤ p.1.val := by have : p.2.val < p.1.val := hlt; omega
        have hexp : p.1.val + p.2.val = (p.2.castSucc.val + (p.1.pred (hne0 hlt)).val) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_pred]; omega
        rw [hexp, pow_succ]
        ring
    rw [hneg, neg_add_cancel]

lemma chainIn_neg {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (hc : ChainIn X c) : ChainIn X (-c) := by
  intro s hs t; exact hc s (by simpa using hs) t

lemma chainIn_sub {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c₁ c₂ : Chain k E} (h₁ : ChainIn X c₁) (h₂ : ChainIn X c₂) : ChainIn X (c₁ - c₂) := by
  rw [sub_eq_add_neg]; exact chainIn_add h₁ (chainIn_neg h₂)

lemma chainIn_mono {k : ℕ} {E : Type*} [TopologicalSpace E] {X Y : Set E}
    (hXY : X ⊆ Y) {c : Chain k E} (hc : ChainIn X c) : ChainIn Y c :=
  fun s hs t => hXY (hc s hs t)

lemma chainIn_boundary {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {b : Chain (k + 1) E} (hb : ChainIn X b) : ChainIn X (boundary k b) := by
  have hsum : boundary k b =
      ∑ s ∈ b.support, b s • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
    rw [boundary, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum b.support _ fun s hs => chainIn_smul _ (chainIn_sum Finset.univ _ fun i _ => ?_)
  exact chainIn_single _ _ fun t => hb s (Finsupp.mem_support_iff.mp hs) _

private lemma isCycle_zero {k : ℕ} {E : Type*} [TopologicalSpace E] : IsCycle (0 : Chain k E) := by
  cases k with
  | zero => trivial
  | succ j => simp [IsCycle]

private lemma isCycle_add {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c₁ c₂ : Chain k E} (h₁ : IsCycle c₁) (h₂ : IsCycle c₂) : IsCycle (c₁ + c₂) := by
  cases k with
  | zero => trivial
  | succ j => simp only [IsCycle] at h₁ h₂ ⊢; rw [map_add, h₁, h₂, add_zero]

private lemma isCycle_smul {k : ℕ} {E : Type*} [TopologicalSpace E]
    (q : ℚ) {c : Chain k E} (hc : IsCycle c) : IsCycle (q • c) := by
  cases k with
  | zero => trivial
  | succ j => simp only [IsCycle] at hc ⊢; rw [map_smul, hc, smul_zero]

lemma isCycle_boundary {k : ℕ} {E : Type*} [TopologicalSpace E]
    (b : Chain (k + 1) E) : IsCycle (boundary k b) := by
  cases k with
  | zero => trivial
  | succ j => exact boundary_boundary b

/-! #### Straight-line cone homotopy for convex sets -/

private lemma bary_coord_le_one {q : ℕ} (t : BarySimplex q) (i : Fin (q + 1)) :
    t.val i ≤ 1 := by
  have hle := Finset.single_le_sum (f := t.val) (fun j _ => t.property.1 j) (Finset.mem_univ i)
  linarith [t.property.2]

private lemma bary_tail_sum {q : ℕ} (t : BarySimplex (q + 1)) :
    ∑ i : Fin (q + 1), t.val i.succ = 1 - t.val 0 := by
  have h := t.property.2
  rw [Fin.sum_univ_succ] at h
  linarith

private def coneRescale {q : ℕ} (t : BarySimplex (q + 1)) (ht : t.val 0 ≠ 1) : BarySimplex q :=
  ⟨fun i => t.val i.succ / (1 - t.val 0), by
    have hpos : 0 < 1 - t.val 0 := lt_of_le_of_ne (sub_nonneg.mpr (bary_coord_le_one t 0))
      (sub_ne_zero.mpr (Ne.symm ht)).symm
    refine ⟨fun i => div_nonneg (t.property.1 i.succ) hpos.le, ?_⟩
    rw [← Finset.sum_div, bary_tail_sum, div_self hpos.ne']⟩

private def coneMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) : Simplex (q + 1) E where
  toFun t :=
    if h : t.val 0 = 1 then x₀
    else t.val 0 • x₀ + (1 - t.val 0) • s (coneRescale t h)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases h1 : t.val 0 = 1
    · -- Continuity at apex `t.val 0 = 1` via boundedness of `s` on compact `BarySimplex q`
      have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : BarySimplex q, ‖s u - x₀‖ ≤ M := by
        have hcomp : IsCompact (Set.range (fun u : BarySimplex q => ‖s u - x₀‖)) :=
          isCompact_range (s.continuous.sub continuous_const).norm
        obtain ⟨M, hM⟩ := hcomp.bddAbove
        exact ⟨max M 0, le_max_right _ _, fun u => le_trans (hM ⟨u, rfl⟩) (le_max_left _ _)⟩
      obtain ⟨M, hMnn, hM⟩ := hbdd
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hM1 : 0 < M + 1 := by linarith
      refine ⟨ε / (M + 1), div_pos hε hM1, fun t' ht' => ?_⟩
      simp only [dif_pos h1]
      by_cases h1' : t'.val 0 = 1
      · simp only [dif_pos h1', dist_self]; exact hε
      · simp only [dif_neg h1', dist_eq_norm]
        have hdiff : t'.val 0 • x₀ + (1 - t'.val 0) • s (coneRescale t' h1') - x₀ =
            (1 - t'.val 0) • (s (coneRescale t' h1') - x₀) := by
          rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]; abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (bary_coord_le_one t' 0))]
        have hdist0 : 1 - t'.val 0 < ε / (M + 1) := by
          have h0 : dist (t'.val 0) (t.val 0) ≤ dist t' t := dist_le_pi_dist t'.val t.val 0
          rw [h1, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (bary_coord_le_one t' 0))] at h0
          exact lt_of_le_of_lt h0 ht'
        have hlt : (1 - t'.val 0) * M < ε := by
          calc (1 - t'.val 0) * M ≤ (1 - t'.val 0) * (M + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr (bary_coord_le_one t' 0))
            _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hdist0 hM1
            _ = ε := div_mul_cancel₀ ε hM1.ne'
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM _) (sub_nonneg.mpr (bary_coord_le_one t' 0))) hlt
    · -- Continuity away from `t.val 0 = 1`
      let g : BarySimplex (q + 1) → E := fun u =>
        if hu : u.val 0 = 1 then x₀
        else u.val 0 • x₀ + (1 - u.val 0) • s (coneRescale u hu)
      have hopen : IsOpen {u : BarySimplex (q + 1) | u.val 0 ≠ 1} :=
        isOpen_ne.preimage ((continuous_apply 0).comp continuous_subtype_val)
      have hcont_res : ContinuousOn (fun u : BarySimplex (q + 1) =>
          (fun i : Fin (q + 1) => u.val i.succ / (1 - u.val 0)))
          {u | u.val 0 ≠ 1} := by
        refine continuousOn_pi.mpr fun i => ContinuousOn.div
          (((continuous_apply i.succ).comp continuous_subtype_val).continuousOn)
          (continuousOn_const.sub ((continuous_apply 0).comp continuous_subtype_val).continuousOn)
          (fun u hu => sub_ne_zero.mpr (Ne.symm hu))
      have hcont_sub : ContinuousOn (fun u : BarySimplex (q + 1) =>
          if hu : u.val 0 = 1 then stdVert q 0 else coneRescale u hu)
          {u | u.val 0 ≠ 1} := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.subtype_mk ?_ _
        refine (continuousOn_iff_continuous_domRestrict.mp hcont_res).congr fun ⟨u, hu⟩ => ?_
        have hu' : u.val 0 ≠ 1 := hu
        change (fun i : Fin (q + 1) => u.val i.succ / (1 - u.val 0)) =
          (if hu : u.val 0 = 1 then stdVert q 0 else coneRescale u hu).val
        rw [dif_neg hu']; rfl
      have hcont_f : ContinuousAt (fun u : BarySimplex (q + 1) =>
          u.val 0 • x₀ + (1 - u.val 0) •
            s (if hu : u.val 0 = 1 then stdVert q 0 else coneRescale u hu)) t := by
        refine ContinuousAt.add
          ((((continuous_apply 0).comp continuous_subtype_val).continuousAt).smul continuousAt_const)
          ((continuousAt_const.sub ((continuous_apply 0).comp continuous_subtype_val).continuousAt).smul
            (s.continuous.continuousAt.comp (hcont_sub.continuousAt (hopen.mem_nhds h1))))
      refine hcont_f.congr ?_
      filter_upwards [hopen.mem_nhds h1] with u hu
      simp [hu]

private lemma coneMap_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {x₀ : E} (hconv : StarConvex ℝ x₀ A) (hx₀ : x₀ ∈ A)
    {q : ℕ} {s : Simplex q E} (hs : ∀ u, s u ∈ A) (t : BarySimplex (q + 1)) :
    coneMap x₀ s t ∈ A := by
  dsimp only [coneMap, ContinuousMap.coe_mk]
  split_ifs with h
  · exact hx₀
  · exact hconv (hs _) (t.property.1 0) (sub_nonneg.mpr (bary_coord_le_one t 0)) (by ring)

private lemma simplexFace_coneMap_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) :
    simplexFace (coneMap x₀ s) 0 = s := by
  ext u
  have hmap : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0 = 0 := by
    have h : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0 =
        (affSimplex (stdVert (q + 1) ∘ (0 : Fin (q + 2)).succAbove) u).val 0 :=
      congrArg (fun f : Simplex q (BarySimplex (q + 1)) => (f u).val 0)
        (stdSimplex_map_eq_affSimplex (0 : Fin (q + 2)))
    rw [h, affSimplex_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [stdVert, (Fin.succ_ne_zero i).symm]
  have hmap_succ : ∀ i : Fin (q + 1),
      (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val i.succ = u.val i := by
    intro i
    have h : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val i.succ =
        (affSimplex (stdVert (q + 1) ∘ (0 : Fin (q + 2)).succAbove) u).val i.succ :=
      congrArg (fun f : Simplex q (BarySimplex (q + 1)) => (f u).val i.succ)
        (stdSimplex_map_eq_affSimplex (0 : Fin (q + 2)))
    rw [h, affSimplex_apply]
    simp only [Function.comp_apply]
    have hsum : (∑ a : Fin (q + 1), u.val a * (stdVert (q + 1) ((0 : Fin (q + 2)).succAbove a)).val i.succ) =
        ∑ a : Fin (q + 1), if a = i then u.val a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [stdVert, Fin.succAbove_zero]
      by_cases ha : a = i
      · subst ha; simp
      · have hne : i.succ ≠ a.succ := fun heq => ha (Fin.succ_injective _ heq).symm
        simp [ha, hne]
    rw [hsum]; simp
  change (coneMap x₀ s) (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u) = s u
  dsimp only [coneMap, ContinuousMap.coe_mk]
  have hne : (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0 ≠ 1 := by rw [hmap]; norm_num
  rw [dif_neg hne, hmap, zero_smul, zero_add, sub_zero, one_smul]
  congr 1
  ext i
  change (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val i.succ /
      (1 - (_root_.stdSimplex.map (0 : Fin (q + 2)).succAbove u).val 0) = u.val i
  rw [hmap, hmap_succ, sub_zero, div_one]

private lemma simplexFace_coneMap_zero_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (s : Simplex 0 E) :
    simplexFace (coneMap x₀ s) 1 = ContinuousMap.const (BarySimplex 0) x₀ := by
  ext u
  have hmap : (_root_.stdSimplex.map (1 : Fin 2).succAbove u).val 0 = 1 := by
    have h : (_root_.stdSimplex.map (1 : Fin 2).succAbove u).val 0 =
        (affSimplex (stdVert 1 ∘ (1 : Fin 2).succAbove) u).val 0 :=
      congrArg (fun f : Simplex 0 (BarySimplex 1) => (f u).val 0)
        (stdSimplex_map_eq_affSimplex (1 : Fin 2))
    rw [h, affSimplex_apply, Fin.sum_univ_one]
    have hu0 : u.val 0 = 1 := by simpa using u.property.2
    simp [stdVert, hu0]
  change (coneMap x₀ s) (_root_.stdSimplex.map (1 : Fin 2).succAbove u) = x₀
  dsimp only [coneMap, ContinuousMap.coe_mk]
  rw [dif_pos hmap]

private lemma simplexFace_coneMap_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex (q + 1) E) (j : Fin (q + 2)) :
    simplexFace (coneMap x₀ s) j.succ = coneMap x₀ (simplexFace s j) := by
  have hidx_zero : j.succ.succAbove 0 = 0 := by
    ext; simp only [Fin.succAbove, Fin.lt_def]; split_ifs <;> simp_all
  have hidx_succ : ∀ i : Fin (q + 1), j.succ.succAbove i.succ = (j.succAbove i).succ := by
    intro i
    ext
    simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  ext u
  have hmap0 : (_root_.stdSimplex.map j.succ.succAbove u).val 0 = u.val 0 := by
    have h : (_root_.stdSimplex.map j.succ.succAbove u).val 0 =
        (affSimplex (stdVert (q + 2) ∘ j.succ.succAbove) u).val 0 :=
      congrArg (fun f : Simplex (q + 1) (BarySimplex (q + 2)) => (f u).val 0)
        (stdSimplex_map_eq_affSimplex j.succ)
    rw [h, affSimplex_apply, Fin.sum_univ_succ]
    simp only [Function.comp_apply, hidx_zero, hidx_succ]
    have h0 : (stdVert (q + 2) 0).val 0 = 1 := by simp [stdVert]
    have hrest : ∀ i : Fin (q + 1), (stdVert (q + 2) (j.succAbove i).succ).val 0 = 0 := fun i => by
      simp [stdVert, (Fin.succ_ne_zero (j.succAbove i)).symm]
    simp [h0, hrest]
  change (coneMap x₀ s) (_root_.stdSimplex.map j.succ.succAbove u) =
    (coneMap x₀ (simplexFace s j)) u
  dsimp only [coneMap, ContinuousMap.coe_mk]
  by_cases hu0 : u.val 0 = 1
  · have hm1 : (_root_.stdSimplex.map j.succ.succAbove u).val 0 = 1 := hmap0.trans hu0
    rw [dif_pos hm1, dif_pos hu0]
  · have hm1 : (_root_.stdSimplex.map j.succ.succAbove u).val 0 ≠ 1 := by rw [hmap0]; exact hu0
    rw [dif_neg hm1, dif_neg hu0, hmap0]
    congr 2
    change s (coneRescale (_root_.stdSimplex.map j.succ.succAbove u) hm1) =
      s (_root_.stdSimplex.map j.succAbove (coneRescale u hu0))
    congr 1
    ext r
    have hl : (_root_.stdSimplex.map j.succ.succAbove u).val r.succ =
        ∑ i : Fin (q + 1), u.val i.succ * (stdVert (q + 1) (j.succAbove i)).val r := by
      have h : (_root_.stdSimplex.map j.succ.succAbove u).val r.succ =
          (affSimplex (stdVert (q + 2) ∘ j.succ.succAbove) u).val r.succ :=
        congrArg (fun f : Simplex (q + 1) (BarySimplex (q + 2)) => (f u).val r.succ)
          (stdSimplex_map_eq_affSimplex j.succ)
      rw [h, affSimplex_apply, Fin.sum_univ_succ]
      simp only [Function.comp_apply, hidx_zero, hidx_succ]
      have h0 : (stdVert (q + 2) 0).val r.succ = 0 := by simp [stdVert, Fin.succ_ne_zero]
      rw [h0, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [stdVert, Fin.succ_inj]
    have hr : (_root_.stdSimplex.map j.succAbove (coneRescale u hu0)).val r =
        ∑ i : Fin (q + 1), (u.val i.succ / (1 - u.val 0)) * (stdVert (q + 1) (j.succAbove i)).val r := by
      have h : (_root_.stdSimplex.map j.succAbove (coneRescale u hu0)).val r =
          (affSimplex (stdVert (q + 1) ∘ j.succAbove) (coneRescale u hu0)).val r :=
        congrArg (fun f : Simplex q (BarySimplex (q + 1)) => (f (coneRescale u hu0)).val r)
          (stdSimplex_map_eq_affSimplex j)
      rw [h, affSimplex_apply]
      rfl
    change (_root_.stdSimplex.map j.succ.succAbove u).val r.succ /
        (1 - (_root_.stdSimplex.map j.succ.succAbove u).val 0) =
      (_root_.stdSimplex.map j.succAbove (coneRescale u hu0)).val r
    rw [hmap0, hl, hr, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring

def coneChain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain (q + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex q E => Finsupp.single (coneMap x₀ s) (1 : ℚ))

private lemma coneChain_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) {q : ℕ} (s : Simplex q E) (r : ℚ) :
    coneChain x₀ q (Finsupp.single s r) = Finsupp.single (coneMap x₀ s) r := by
  simp [coneChain]

lemma chainIn_coneChain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {x₀ : E} (hconv : StarConvex ℝ x₀ A) (hx₀ : x₀ ∈ A)
    {q : ℕ} {c : Chain q E} (hc : ChainIn A c) :
    ChainIn A (coneChain x₀ q c) := by
  have hsum : coneChain x₀ q c = ∑ s ∈ c.support, Finsupp.single (coneMap x₀ s) (c s) := by
    rw [coneChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => by simp
  rw [hsum]
  exact chainIn_sum c.support _ fun s hs =>
    chainIn_single _ _ (coneMap_mem hconv hx₀ (hc s (Finsupp.mem_support_iff.mp hs)))

lemma boundary_coneChain_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (c : Chain 0 E) :
    boundary 0 (coneChain x₀ 0 c) =
      c - (c.sum fun _ r => r) • Finsupp.single (ContinuousMap.const (BarySimplex 0) x₀) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), add_smul]
    abel
  | single s r =>
    rw [coneChain_single, boundary_single, Fin.sum_univ_two, simplexFace_coneMap_zero,
      simplexFace_coneMap_zero_const, Finsupp.sum_single_index rfl]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      smul_eq_mul, mul_one, sub_eq_add_neg, smul_neg, Finsupp.single_neg]

lemma boundary_coneChain_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) (j : ℕ) (c : Chain (j + 1) E) :
    boundary (j + 1) (coneChain x₀ (j + 1) c) = c - coneChain x₀ j (boundary j c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single s r =>
    rw [coneChain_single, boundary_single, boundary_single, Fin.sum_univ_succ,
      simplexFace_coneMap_zero, map_smul, map_sum, smul_add, Finsupp.smul_single,
      Fin.val_zero, pow_zero, smul_eq_mul, mul_one, sub_eq_add_neg, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [simplexFace_coneMap_succ, coneChain_single, Fin.val_succ, pow_succ, ← Finsupp.single_neg]
    congr 1; ring

lemma split_chain_two_sets {q : ℕ} {E : Type*} [TopologicalSpace E] {U V : Set E}
    (u : Chain q E) (hu : ∀ s, u s ≠ 0 → (∀ t, s t ∈ U) ∨ (∀ t, s t ∈ V)) :
    ∃ a b : Chain q E, ChainIn U a ∧ ChainIn V b ∧ u = a + b := by
  classical
  let a : Chain q E := u.filter (fun s => ∀ t, s t ∈ U)
  let b : Chain q E := u.filter (fun s => ¬ ∀ t, s t ∈ U)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro s hs t
    rw [Finsupp.filter_apply] at hs
    split_ifs at hs with hU
    · exact hU t
    · exact absurd rfl hs
  · intro s hs t
    rw [Finsupp.filter_apply] at hs
    split_ifs at hs with hU
    · exact absurd rfl hs
    · exact (hu s hs).resolve_left hU t
  · ext s
    simp only [a, b, Finsupp.add_apply, Finsupp.filter_apply]
    split_ifs <;> simp



/-- The chain map of a continuous retraction on its natural domain. -/
lemma chain_retract {E : Type} [TopologicalSpace E]
    {X U : Set E} (hXU : X ⊆ U) (r : E → E) (hr_cont : ContinuousOn r U)
    (hr_mem : ∀ z ∈ U, r z ∈ X) (hr_fix : ∀ x ∈ X, r x = x) :
    ∃ P : ∀ k : ℕ, Chain k E →ₗ[ℚ] Chain k E,
      (∀ {k} {c : Chain k E}, ChainIn U c → ChainIn X (P k c)) ∧
      (∀ {k} {c : Chain k E}, ChainIn X c → P k c = c) ∧
      (∀ {k} {c : Chain (k+1) E}, ChainIn U c → boundary k (P (k+1) c) = P k (boundary k c)) ∧
      ∀ {k} (s : Simplex k E), (∀ t, s t ∈ U) →
        ∃ u : Simplex k E, (∀ t, u t = r (s t)) ∧
          P k (Finsupp.single s (1 : ℚ)) = Finsupp.single u 1 := by
  classical
  let pushSimplex : ∀ {k : ℕ}, Simplex k E → Simplex k E := fun s =>
    if h : ∀ t, s t ∈ U then
      ⟨fun t => r (s t), hr_cont.comp_continuous s.continuous h⟩
    else s
  let pushR (k : ℕ) : Chain k E →ₗ[ℚ] Chain k E :=
    Finsupp.linearCombination ℚ (fun s : Simplex k E => Finsupp.single (pushSimplex s) (1 : ℚ))
  have hpushR_single : ∀ {k : ℕ} (s : Simplex k E) (c : ℚ),
      pushR k (Finsupp.single s c) = Finsupp.single (pushSimplex s) c := fun s c => by
    simp [pushR]
  have hpushSimplex_mem : ∀ {k : ℕ} (s : Simplex k E), (∀ t, s t ∈ U) →
      ∀ t, pushSimplex s t ∈ X := by
    intro k s hs t
    dsimp only [pushSimplex]
    rw [dif_pos hs]
    exact hr_mem _ (hs t)
  have hpushSimplex_fix : ∀ {k : ℕ} (s : Simplex k E), (∀ t, s t ∈ X) →
      pushSimplex s = s := by
    intro k s hs
    have hsU : ∀ t, s t ∈ U := fun t => hXU (hs t)
    ext t
    dsimp only [pushSimplex]
    rw [dif_pos hsU]
    exact hr_fix _ (hs t)
  have hpushSimplex_face : ∀ {k : ℕ} (s : Simplex (k + 1) E), (∀ t, s t ∈ U) →
      ∀ i : Fin (k + 2), simplexFace (pushSimplex s) i = pushSimplex (simplexFace s i) := by
    intro k s hs i
    have hsi : ∀ t, simplexFace s i t ∈ U := fun t => hs _
    ext t
    change (pushSimplex s) (_root_.stdSimplex.map i.succAbove t) = (pushSimplex (simplexFace s i)) t
    dsimp only [pushSimplex]
    rw [dif_pos hs, dif_pos hsi]
    rfl
  have hpushR_chainIn : ∀ {k : ℕ} {c : Chain k E}, ChainIn U c → ChainIn X (pushR k c) := by
    intro k c hc
    have hsum : pushR k c = ∑ s ∈ c.support, Finsupp.single (pushSimplex s) (c s) := by
      dsimp only [pushR]; rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => by simp
    rw [hsum]
    exact chainIn_sum c.support _ fun s hs =>
      chainIn_single _ _ (hpushSimplex_mem s (hc s (Finsupp.mem_support_iff.mp hs)))
  have hpushR_fix : ∀ {k : ℕ} {c : Chain k E}, ChainIn X c → pushR k c = c := by
    intro k c hc
    have hsum : pushR k c = ∑ s ∈ c.support, Finsupp.single (pushSimplex s) (c s) := by
      dsimp only [pushR]; rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => by simp
    rw [hsum]
    conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hpushSimplex_fix s (hc s (Finsupp.mem_support_iff.mp hs))]
  have hpushR_bdry : ∀ {k : ℕ} {c : Chain (k + 1) E}, ChainIn U c →
      boundary k (pushR (k + 1) c) = pushR k (boundary k c) := by
    intro k c hc
    have hsum : c = ∑ s ∈ c.support, Finsupp.single s (c s) := by
      conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsU : ∀ t, s t ∈ U := hc s (Finsupp.mem_support_iff.mp hs)
    rw [hpushR_single, boundary_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpushR_single, hpushSimplex_face s hsU i]


  refine ⟨pushR, hpushR_chainIn, hpushR_fix, hpushR_bdry, ?_⟩
  intro k s hs
  refine ⟨pushSimplex s, ?_, hpushR_single s _⟩
  intro t
  dsimp only [pushSimplex]
  rw [dif_pos hs]
  rfl

/-- A filling in the retraction domain projects to a filling of any chain
in the retract. The map need only be continuous on its domain. -/
lemma project_filling {E : Type} [TopologicalSpace E]
    {X U : Set E} (hXU : X ⊆ U) (r : E → E) (hr_cont : ContinuousOn r U)
    (hr_mem : ∀ z ∈ U, r z ∈ X) (hr_fix : ∀ x ∈ X, r x = x)
    {q : ℕ} (a : Chain q E) (ha : ChainIn X a)
    (b : Chain (q+1) E) (hb : ChainIn U b) (e : boundary q b = a) :
    ∃ t : Chain (q+1) E, ChainIn X t ∧ boundary q t = a := by
  obtain ⟨pushR,hpushR_chainIn,hpushR_fix,hpushR_bdry,_⟩ :=
    chain_retract hXU r hr_cont hr_mem hr_fix
  refine ⟨pushR (q+1) b, hpushR_chainIn hb, ?_⟩
  rw [hpushR_bdry hb, e, hpushR_fix ha]

end
end SmallLocal
end

-- LocalHomotopy
section
/-!
An acyclic-carrier construction in the ambient vector space. At each
degree choose the first vertex as a cone point. The resulting homotopy
preserves every convex set containing both images of a simplex.
-/

noncomputable section
namespace SmallLocal
open Set Metric OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j l : ℕ} {U : Set E}

def gen (s : Simplex j E) : Chain j E := Finsupp.single s 1

omit [NormedSpace ℝ E] in
lemma expand_gen (a : Chain j E) : a = ∑ s ∈ a.support, a s • gen s := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [Finsupp.sum]
  exact Finset.sum_congr rfl fun s _ => by simp [gen]

omit [NormedSpace ℝ E] in
lemma linear_carrier (F : Chain j E →ₗ[ℚ] Chain l E)
    {a : Chain j E} {S : Set E}
    (h : ∀ s, a s ≠ 0 → ChainIn S (F (gen s))) :
    ChainIn S (F a) := by
  rw [expand_gen a, map_sum]
  apply chainIn_sum
  intro s hs
  rw [map_smul]
  exact chainIn_smul _ (h s (Finsupp.mem_support_iff.mp hs))

/-- A generator-wise cone gives a linear filling whenever the cone
identity has no error on the specified generators. -/
lemma cone_operator (D : Chain j E →ₗ[ℚ] Chain j E)
    (h : ∀ s : Simplex j E, (∀ t, s t ∈ U) →
      boundary j (coneChain (s (stdVert j 0)) j (D (gen s))) = D (gen s)) :
    ∃ H : Chain j E →ₗ[ℚ] Chain (j+1) E,
      (∀ a, ChainIn U a → boundary j (H a) = D a) ∧
      ∀ s : Simplex j E, H (gen s) = coneChain (s (stdVert j 0)) j (D (gen s)) := by
  let H : Chain j E →ₗ[ℚ] Chain (j+1) E :=
    Finsupp.linearCombination ℚ fun s => coneChain (s (stdVert j 0)) j (D (gen s))
  have g (s : Simplex j E) :
      H (gen s) = coneChain (s (stdVert j 0)) j (D (gen s)) := by
    simp [H, gen]
  refine ⟨H, ?_, g⟩
  intro a ha
  rw [expand_gen a, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [map_smul, map_smul, map_smul, g, h s (ha s (Finsupp.mem_support_iff.mp hs))]

lemma cone_carrier (D : Chain j E →ₗ[ℚ] Chain j E)
    {H : Chain j E →ₗ[ℚ] Chain (j+1) E}
    (he : ∀ s : Simplex j E, H (gen s) = coneChain (s (stdVert j 0)) j (D (gen s)))
    {r : E → E} {S : Set E} (conv : Convex ℝ S)
    (hD : ∀ s, (∀ t, s t ∈ U ∩ S ∩ r ⁻¹' S) → ChainIn S (D (gen s)))
    (a : Chain j E) (ha : ChainIn (U ∩ S ∩ r ⁻¹' S) a) :
    ChainIn S (H a) := by
  refine linear_carrier H ?_
  intro s hs
  rw [he]
  have v : s (stdVert j 0) ∈ S := (ha s hs _).1.2
  exact chainIn_coneChain (conv.starConvex v) v (hD s (ha s hs))

lemma local_homotopy (r : E → E) (P : ∀ q, Chain q E →ₗ[ℚ] Chain q E)
    (comm : ∀ {q} {a : Chain (q+1) E}, ChainIn U a →
      boundary q (P (q+1) a) = P q (boundary q a))
    (simplex : ∀ {q} (s : Simplex q E), (∀ t, s t ∈ U) →
      ∃ u : Simplex q E, (∀ t, u t = r (s t)) ∧ P q (gen s) = gen u)
    (j : ℕ) :
    ∃ H : Chain j E →ₗ[ℚ] Chain (j+1) E,
      (∀ a, ChainIn U a → IsCycle a → boundary j (H a) = a - P j a) ∧
      ∀ S, Convex ℝ S → ∀ a, ChainIn (U ∩ S ∩ r ⁻¹' S) a → ChainIn S (H a) := by
  have stay {q} (s : Simplex q E) {S : Set E} (hs : ∀ t, s t ∈ U ∩ S ∩ r ⁻¹' S) :
      ChainIn S (gen s - P q (gen s)) := by
    obtain ⟨u,hu,eq⟩ := simplex s (fun t => (hs t).1.1)
    rw [eq]
    exact chainIn_sub (chainIn_single _ _ fun t => (hs t).1.2)
      (chainIn_single _ _ fun t => (hu t).symm ▸ (hs t).2)
  induction j with
  | zero =>
    let D := LinearMap.id - P 0
    have cond (s : Simplex 0 E) (hs : ∀ t, s t ∈ U) :
        boundary 0 (coneChain (s (stdVert 0 0)) 0 (D (gen s))) = D (gen s) := by
      obtain ⟨u,hu,e⟩ := simplex s hs
      change boundary 0 (coneChain _ 0 (gen s - P 0 (gen s))) = gen s - P 0 (gen s)
      rw [e, map_sub, map_sub, boundary_coneChain_zero, boundary_coneChain_zero]
      simp only [gen]
      rw [Finsupp.sum_single_index rfl,Finsupp.sum_single_index rfl]
      abel
    obtain ⟨H,hH,g⟩ := cone_operator D cond
    refine ⟨H, fun a ha _ => hH a ha, ?_⟩
    intro S conv a ha
    exact cone_carrier D g conv (fun s hs => stay s hs) a ha
  | succ j ih =>
    obtain ⟨K,hK,car⟩ := ih
    let D := LinearMap.id - P (j+1) - K.comp (boundary j)
    have cond (s : Simplex (j+1) E) (hs : ∀ t, s t ∈ U) :
        boundary (j+1) (coneChain (s (stdVert (j+1) 0)) (j+1) (D (gen s))) = D (gen s) := by
      have h : ChainIn U (gen s) := chainIn_single _ _ hs
      have cycle : boundary j (D (gen s)) = 0 := by
        change boundary j (gen s - P (j+1) (gen s) - K (boundary j (gen s))) = 0
        rw [map_sub, map_sub, comm h, hK _ (chainIn_boundary h) (isCycle_boundary _), sub_self]
      rw [boundary_coneChain_succ, cycle, map_zero, sub_zero]
    obtain ⟨H,hH,g⟩ := cone_operator D cond
    refine ⟨H, ?_, ?_⟩
    · intro a ha za
      rw [hH a ha]
      change a - P (j+1) a - K (boundary j a) = _
      change boundary j a = 0 at za
      rw [za, map_zero, sub_zero]
    · intro S conv a ha
      refine cone_carrier D g conv ?_ a ha
      intro s hs
      exact chainIn_sub (stay s hs)
        (car S conv _ (chainIn_boundary (chainIn_single s 1 hs)))

/-- For a compact pair of ambient neighborhood retracts, nearby cycles
move onto the smaller retract in all degrees. -/
theorem move_to_retract {X Y W V : Set E} (yx : Y ⊆ X) (cx : IsCompact X)
    (ow : IsOpen W) (xw : X ⊆ W)
    (p : E → E) (cp : ContinuousOn p W) (pm : ∀ z ∈ W, p z ∈ X)
    (pf : ∀ x ∈ X, p x = x) (ov : IsOpen V) (yv : Y ⊆ V)
    (r : E → E) (cr : ContinuousOn r V) (rm : MapsTo r V Y)
    (rf : ∀ y ∈ Y, r y = y) :
    ∃ O, IsOpen O ∧ Y ⊆ O ∧
      ∀ (j : ℕ) (a : Chain j E), ChainIn (X ∩ O) a → IsCycle a →
        ∃ u, ChainIn Y u ∧ IsCycle u ∧ ∃ b, ChainIn X b ∧ boundary j b = a - u := by
  obtain ⟨δ, pos, near⟩ := cx.exists_thickening_subset_open ow xw
  let O := V ∩ {z | dist (r z) z < δ / 2}
  have cdist : ContinuousOn (fun z => dist (r z) z) V :=
    continuous_dist.comp_continuousOn (cr.prodMk continuousOn_id)
  have openO : IsOpen O := cdist.isOpen_inter_preimage ov isOpen_Iio
  have yo : Y ⊆ O := fun y hy => ⟨yv hy, by change dist (r y) y < δ / 2; rw [rf y hy,dist_self]; linarith⟩
  obtain ⟨P,pi,_,comm,simplex⟩ := chain_retract yv r cr (fun _ h => rm h) rf
  refine ⟨O,openO,yo,?_⟩
  intro q a ha za
  obtain ⟨u,hu,zu,small,b,hb,eb⟩ := diameter_subdivision (half_pos pos) a ha za
  have hv : ChainIn V u := fun s hs t => (hu s hs t).2.1
  have hx : ChainIn X u := chainIn_mono inter_subset_left hu
  have pu := pi hv
  have zp : IsCycle (P q u) := by
    cases q with
    | zero => trivial
    | succ j =>
      change boundary j _ = 0
      change boundary j u = 0 at zu
      rw [comm hv,zu,map_zero]
  obtain ⟨H,eH,stay⟩ := local_homotopy r P comm simplex q
  have inside : ChainIn W (H u) := by
    refine linear_carrier H ?_
    intro s hs
    let x := s (stdVert q 0)
    have xX : x ∈ X := hx s hs _
    have sub : ball x δ ⊆ W := fun z hz => near (mem_thickening_iff.mpr ⟨x,xX,hz⟩)
    refine chainIn_mono sub (stay _ (convex_ball x δ) _ (chainIn_single s 1 ?_))
    intro t
    have st : dist (s t) x < δ/2 := small s hs _ _
    have rs : dist (r (s t)) (s t) < δ/2 := (hu s hs t).2.2
    exact ⟨⟨hv s hs t, mem_ball.mpr (by linarith)⟩,
      mem_ball.mpr ((dist_triangle _ (s t) _).trans_lt (by linarith))⟩
  obtain ⟨t,ht,et⟩ := project_filling xw p cp pm pf _
    (chainIn_sub hx (chainIn_mono yx pu)) (H u) inside (eH u hv zu)
  refine ⟨P q u,pu,zp,b+t,chainIn_add (chainIn_mono inter_subset_left hb) ht,?_⟩
  rw [map_add,eb,et]
  abel

end SmallLocal
end
end

-- VertexChain
section
/-!
The point labels need not vary continuously. Only the resulting
affine simplex is used as a generator of the singular chain group.
-/
noncomputable section
namespace SmallHodge
open Set SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

def vertexChain (p : E → E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain q E :=
  Finsupp.linearCombination ℚ fun s => gen (vertexModel p s)

theorem vertex_single (p : E → E) (s : Simplex q E) (r : ℚ) :
    vertexChain p q (Finsupp.single s r) = Finsupp.single (vertexModel p s) r := by
  simp [vertexChain,gen]

theorem vertex_gen (p : E → E) (s : Simplex q E) :
    vertexChain p q (gen s) = gen (vertexModel p s) := vertex_single _ _ _

theorem vertex_boundary (p : E → E) (a : Chain (q+1) E) :
    boundary q (vertexChain p (q+1) a) = vertexChain p q (boundary q a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s r =>
    simp only [vertex_single,boundary,Finsupp.linearCombination_single,map_smul,
      map_sum,vertexModel_face]

theorem vertex_cycle (p : E → E) {a : Chain q E} (za : IsCycle a) :
    IsCycle (vertexChain p q a) := by
  cases q with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at za
    change boundary j _ = 0
    rw [vertex_boundary,za,map_zero]

theorem vertex_convex (p : E → E) {S : Set E} (conv : Convex ℝ S)
    (s : Simplex q E) (hs : ∀ t, p (s t) ∈ S) : ChainIn S (vertexChain p q (gen s)) := by
  rw [vertex_gen]
  exact chainIn_single _ _ (affineModel_sub conv (fun _ => hs _))

end SmallHodge
end
end

-- RetractModel
section
/-!
A finite cover by extrinsic balls in a neighborhood retract. No
convexity of their traces and no continuous partition of the labels
is needed. Faces of a tuple with common intersection give the
boundary of an actual supported chain, after applying the retraction.
-/
noncomputable section
namespace SmallHodge
open Set Metric SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {X : Set E} {q : ℕ}

structure RetractModel (X : Set E) (I : Type) where
  V : Set E
  radius : ℝ
  pos : 0 < radius
  ball_sub : ∀ x ∈ X, ball x (radius + radius) ⊆ V
  center : I → E
  cover : ∀ x ∈ X, ∃ i, dist (center i) x < radius
  Q : ∀ q, Chain q E →ₗ[ℚ] Chain q E
  inside : ∀ {q} {a : Chain q E}, ChainIn V a → ChainIn X (Q q a)
  fixed : ∀ {q} {a : Chain q E}, ChainIn X a → Q q a = a
  comm : ∀ {q} {a : Chain (q+1) E}, ChainIn V a → boundary q (Q (q+1) a) = Q q (boundary q a)

omit [NormedSpace ℝ E] in
theorem exists_model (cx : IsCompact X) {V : Set E} (op : IsOpen V) (sub : X ⊆ V)
    (r : E → E) (cont : ContinuousOn r V) (mem : MapsTo r V X) (fix : ∀ x ∈ X, r x = x) :
    ∃ m : ℕ, Nonempty (RetractModel X (Fin (m+1))) := by
  obtain ⟨δ,pos,near⟩ := cx.exists_thickening_subset_open op sub
  obtain ⟨s,_,sf,cov⟩ := finite_cover_balls_of_compact cx (half_pos pos)
  let := sf.fintype
  let m := Fintype.card ↥s
  let e : Fin m ≃ ↥s := (Fintype.equivFin ↥s).symm
  let a : Fin (m+1) → E := Fin.cases 0 (fun j => (e j).val)
  obtain ⟨Q,hQ,fQ,bQ,_⟩ := chain_retract sub r cont (fun _ hx => mem hx) fix
  refine ⟨m, ⟨⟨V,δ/2,half_pos pos,?_,a,?_,Q,hQ,fQ,bQ⟩⟩⟩
  · intro x hx
    rw [add_halves]
    exact fun z hz => near (mem_thickening_iff.mpr ⟨x,hx,hz⟩)
  · intro x hx
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (cov hx)
    obtain ⟨j,hj⟩ := e.surjective ⟨z,hz⟩
    exact ⟨j.succ,by simpa [a,hj,dist_comm] using mem_ball.mp h⟩

variable (M : RetractModel X I)

def RetractModel.U (i : I) : Set ↥X := {x | dist (M.center i) x.val < M.radius}

omit [NormedSpace ℝ E] in
theorem RetractModel.isOpen (i : I) : IsOpen (M.U i) :=
  isOpen_lt (continuous_const.dist continuous_subtype_val) continuous_const

def RetractModel.model (v : Fin (q+1) → I) : Chain q E :=
  M.Q q (gen (affineModel (M.center ∘ v)))

theorem RetractModel.in_V (v : Fin (q+1) → I) (x : ↥X) (h : ∀ i, x ∈ M.U (v i)) :
    ChainIn M.V (gen (affineModel (M.center ∘ v))) := by
  refine chainIn_mono (M.ball_sub x x.property) (chainIn_single _ _ (affineModel_sub (convex_ball _ _) ?_))
  exact fun i => mem_ball.mpr (lt_of_lt_of_le (h i) (le_add_of_nonneg_right M.pos.le))

theorem RetractModel.supported (v : Fin (q+1) → I) (x : ↥X) (h : ∀ i, x ∈ M.U (v i)) :
    ChainIn X (M.model v) :=
  M.inside (M.in_V v x h)

theorem RetractModel.faces (v : Fin (q+2) → I) (x : ↥X) (h : ∀ i, x ∈ M.U (v i)) :
    boundary q (M.model v) = ∑ i : Fin (q+2), weight i • M.model (v ∘ i.succAbove) := by
  rw [RetractModel.model,M.comm (M.in_V v x h)]
  simp only [gen,boundary,Finsupp.linearCombination_single,one_smul,map_sum,affineModel_face]
  apply Finset.sum_congr rfl
  intro i _
  rw [RetractModel.model,← map_smul]
  simp [gen,weight,Function.comp_assoc]

end SmallHodge
end
end

-- SmoothNet
section
/-!
A global smooth ambient map that retracts on a neighborhood gives
a finite model in which all projected affine simplices have global
smooth extensions. The same map is used in every degree.
-/
noncomputable section
namespace SmallHodge
open Set Metric SmallLocal OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {X : Set E} {q : ℕ}

structure SmoothNet (M : RetractModel X I) where
  r : E → E
  reg : ContDiff ℝ ∞ r
  fix : ∀ x ∈ X, r x = x
  maps : MapsTo r M.V X
  equation : ∀ {j} (s : Simplex j E), lands M.V s →
    M.Q j (gen s) = gen (smoothProjection r reg s)

theorem smooth_net (cx : IsCompact X) {V : Set E} (op : IsOpen V) (sub : X ⊆ V)
    (r : E → E) (reg : ContDiff ℝ ∞ r) (mem : MapsTo r V X) (fix : ∀ x ∈ X, r x = x) :
    ∃ (m : ℕ) (M : RetractModel X (Fin (m+1))), Nonempty (SmoothNet M) := by
  obtain ⟨δ,pos,near⟩ := cx.exists_thickening_subset_open op sub
  obtain ⟨s,_,sf,cov⟩ := finite_cover_balls_of_compact cx (half_pos pos)
  let := sf.fintype
  let m := Fintype.card ↥s
  let e : Fin m ≃ ↥s := (Fintype.equivFin ↥s).symm
  let a : Fin (m+1) → E := Fin.cases 0 (fun j => (e j).val)
  obtain ⟨Q,hQ,fQ,bQ,sQ⟩ := chain_retract sub r reg.continuous.continuousOn
    (fun _ hx => mem hx) fix
  have balls : ∀ x ∈ X, ball x (δ/2+δ/2) ⊆ V := by
    intro x hx
    rw [add_halves]
    exact fun z hz => near (mem_thickening_iff.mpr ⟨x,hx,hz⟩)
  have labels : ∀ x ∈ X, ∃ i, dist (a i) x < δ/2 := by
    intro x hx
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (cov hx)
    obtain ⟨j,hj⟩ := e.surjective ⟨z,hz⟩
    exact ⟨j.succ,by simpa [a,hj,dist_comm] using mem_ball.mp h⟩
  let M : RetractModel X (Fin (m+1)) := ⟨V,δ/2,half_pos pos,balls,a,labels,Q,hQ,fQ,bQ⟩
  refine ⟨m,M,⟨⟨r,reg,fix,mem,?_⟩⟩⟩
  intro j t ht
  obtain ⟨u,hu,eq⟩ := sQ t ht
  have same : u = smoothProjection r reg t := ContinuousMap.ext hu
  rw [same] at eq
  exact eq

variable {M : RetractModel X I} (G : SmoothNet M)

include G in
theorem SmoothNet.smooth_chain {v : Fin (q+1) → E} (h : lands M.V (affineModel v)) :
    IsSmoothChain (M.Q q (gen (affineModel v))) := by
  rw [G.equation _ h]
  intro s hs
  by_cases e : s = smoothProjection G.r G.reg (affineModel v)
  · rw [e]
    exact smoothProjection_affine _ _ _
  exact (hs (Finsupp.single_eq_of_ne e)).elim

end SmallHodge
end
end

-- VertexHomotopy
section
/-!
The homotopy between a chain and its labeled affine model stays
inside any convex set containing the simplex and the point labels.
-/
noncomputable section
namespace SmallHodge
open Set SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

theorem vertex_homotopy (r : E → E) (j : ℕ) :
    ∃ H : Chain j E →ₗ[ℚ] Chain (j+1) E,
      (∀ a, ChainIn U a → IsCycle a → boundary j (H a) = a - vertexChain r j a) ∧
      ∀ S, Convex ℝ S → ∀ a, ChainIn (U ∩ S ∩ r ⁻¹' S) a → ChainIn S (H a) := by
  have stay {q} (s : Simplex q E) {S : Set E} (conv : Convex ℝ S)
      (hs : ∀ t, s t ∈ U ∩ S ∩ r ⁻¹' S) :
      ChainIn S (gen s - vertexChain r q (gen s)) :=
    chainIn_sub (chainIn_single _ _ fun t => (hs t).1.2)
      (vertex_convex r conv s fun t => (hs t).2)
  induction j with
  | zero =>
    let D := LinearMap.id - vertexChain r 0
    have cond (s : Simplex 0 E) (hs : ∀ t, s t ∈ U) :
        boundary 0 (coneChain (s (stdVert 0 0)) 0 (D (gen s))) = D (gen s) := by
      have e := vertex_gen r s
      change boundary 0 (coneChain _ 0 (gen s - vertexChain r 0 (gen s))) = gen s - vertexChain r 0 (gen s)
      rw [e, map_sub, map_sub, boundary_coneChain_zero, boundary_coneChain_zero]
      simp only [gen]
      rw [Finsupp.sum_single_index rfl,Finsupp.sum_single_index rfl]
      abel
    obtain ⟨H,hH,g⟩ := cone_operator D cond
    refine ⟨H, fun a ha _ => hH a ha, ?_⟩
    intro S conv a ha
    exact cone_carrier D g conv (fun s hs => stay s conv hs) a ha
  | succ j ih =>
    obtain ⟨K,hK,car⟩ := ih
    let D := LinearMap.id - vertexChain r (j+1) - K.comp (boundary j)
    have cond (s : Simplex (j+1) E) (hs : ∀ t, s t ∈ U) :
        boundary (j+1) (coneChain (s (stdVert (j+1) 0)) (j+1) (D (gen s))) = D (gen s) := by
      have h : ChainIn U (gen s) := chainIn_single _ _ hs
      have cycle : boundary j (D (gen s)) = 0 := by
        change boundary j (gen s - vertexChain r (j+1) (gen s) - K (boundary j (gen s))) = 0
        rw [map_sub, map_sub, vertex_boundary, hK _ (chainIn_boundary h) (isCycle_boundary _), sub_self]
      rw [boundary_coneChain_succ, cycle, map_zero, sub_zero]
    obtain ⟨H,hH,g⟩ := cone_operator D cond
    refine ⟨H, ?_, ?_⟩
    · intro a ha za
      rw [hH a ha]
      change a - vertexChain r (j+1) a - K (boundary j a) = _
      change boundary j a = 0 at za
      rw [za, map_zero, sub_zero]
    · intro S conv a ha
      refine cone_carrier D g conv ?_ a ha
      intro s hs
      exact chainIn_sub (stay s conv hs)
        (car S conv _ (chainIn_boundary (chainIn_single s 1 hs)))

end SmallHodge
end
end

-- SnapModel
section
/-!
Given any choice of a label containing each point, every sufficiently
small supported cycle agrees in homology with the sum of the model
chains obtained by replacing its vertices by their labels.
-/
noncomputable section
namespace SmallHodge
open Set Metric SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {X : Set E} {q : ℕ}

def tiny (δ : ℝ) (a : Chain q E) :=
  ∀ s, a s ≠ 0 → ∀ x y, dist (s x) (s y) < δ

omit [NormedSpace ℝ E] in
theorem tiny.mono {δ ε : ℝ} {a : Chain q E} (h : tiny δ a) (le : δ ≤ ε) :
    tiny ε a := fun s hs x y => (h s hs x y).trans_le le

variable (M : RetractModel X I) (κ : E → I)

def RetractModel.snap (q : ℕ) : Chain q E →ₗ[ℚ] Chain q E :=
  (M.Q q).comp (vertexChain (M.center ∘ κ) q)

def simplexLabels (s : Simplex q E) (κ : E → I) := fun i => κ (s (vert q i))

theorem RetractModel.snap_gen (s : Simplex q E) :
    M.snap κ q (gen s) = M.model (simplexLabels s κ) := by
  rw [RetractModel.snap,LinearMap.comp_apply,vertex_gen]
  rfl

def RetractModel.labels := ∀ x ∈ X, dist (M.center (κ x)) x < M.radius

theorem RetractModel.nearby (hκ : M.labels κ)
    {a : Chain q E} (ha : ChainIn X a) (sm : tiny M.radius a) (s) (hs : a s ≠ 0) :
    ∃ B, Convex ℝ B ∧ B ⊆ M.V ∧
      ∀ t, s t ∈ X ∩ B ∩ (M.center ∘ κ) ⁻¹' B := by
  let x := s (vert q 0)
  refine ⟨ball x (M.radius + M.radius),convex_ball _ _,M.ball_sub _ (ha s hs _),?_⟩
  intro t
  have d : dist (s t) x < M.radius := sm s hs _ _
  exact ⟨⟨ha s hs t,mem_ball.mpr (d.trans_le (le_add_of_nonneg_right M.pos.le))⟩,
    mem_ball.mpr ((dist_triangle _ (s t) x).trans_lt (add_lt_add (hκ _ (ha s hs t)) d))⟩

theorem RetractModel.snap_cycle (hκ : M.labels κ)
    {a : Chain q E} (ha : ChainIn X a) (za : IsCycle a) (sm : tiny M.radius a) :
    ChainIn X (M.snap κ q a) ∧ IsCycle (M.snap κ q a) ∧
    ∃ b, ChainIn X b ∧ boundary q b = a - M.snap κ q a := by
  let p := M.center ∘ κ
  have inV : ChainIn M.V (vertexChain p q a) := by
    refine linear_carrier _ ?_
    intro s hs
    obtain ⟨B,conv,sub,h⟩ := M.nearby κ hκ ha sm s hs
    exact chainIn_mono sub (vertex_convex p conv s (fun t => (h t).2))
  refine ⟨M.inside inV,?_,?_⟩
  · have cyc := vertex_cycle p za
    cases q with
    | zero => trivial
    | succ j =>
      change boundary j (vertexChain p (j+1) a) = 0 at cyc
      change boundary j (M.Q (j+1) (vertexChain p (j+1) a)) = 0
      rw [M.comm inV,cyc,map_zero]
  obtain ⟨H,hH,stay⟩ := vertex_homotopy (U := X) p q
  have inH : ChainIn M.V (H a) := by
    refine linear_carrier _ ?_
    intro s hs
    obtain ⟨B,conv,sub,h⟩ := M.nearby κ hκ ha sm s hs
    exact chainIn_mono sub (stay B conv _ (chainIn_single _ _ h))
  refine ⟨M.Q (q+1) (H a),M.inside inH,?_⟩
  rw [M.comm inH,hH a ha za,map_sub,M.fixed ha]
  rfl

end SmallHodge
end
end

-- FiniteModel
section
/-!
Finite-dimensional rational homology of a compact neighborhood
retract. In every degree all cycles have representatives in one
bounded-dimensional space of actual chains, even if X is singular.
-/
noncomputable section
namespace SmallHodge
open Set Metric SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {X : Set E} {q : ℕ} (M : RetractModel X I)

omit [NormedSpace ℝ E] in
theorem RetractModel.choose [Nonempty I] : ∃ κ, M.labels κ := by
  classical
  let κ : E → I := fun x => if hx : x ∈ X then Classical.choose (M.cover x hx)
    else Classical.arbitrary I
  exact ⟨κ,fun x hx => by simpa only [κ,dif_pos hx] using Classical.choose_spec (M.cover x hx)⟩
end SmallHodge
end
end

-- SmoothCycles
section
/-!
Every singular homology class on a compact smooth neighborhood
retract has a representative smooth in the exact global sense
specified in the original problem. Singular input need not be smooth.
-/
noncomputable section
namespace SmallHodge
open Set Metric SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {X : Set E} {q : ℕ} {M : RetractModel X I}

def regularChains (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :
    Submodule ℚ (Chain q E) where
  carrier := {a | IsSmoothChain a}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro a b ha hb s nz
    by_cases h : a s = 0
    · exact hb s (by simpa only [Finsupp.add_apply,h,zero_add] using nz)
    · exact ha s h
  smul_mem' := by
    intro c a ha s nz
    exact ha s (fun z => nz (by simp [z]))

variable (G : SmoothNet M)
include G

theorem SmoothNet.tiny_smooth {κ : E → I} (hκ : M.labels κ)
    {a : Chain q E} (ha : ChainIn X a) (sm : tiny M.radius a) :
    IsSmoothChain (M.snap κ q a) := by
  change M.snap κ q a ∈ regularChains E q
  rw [expand_gen a,map_sum]
  apply Submodule.sum_mem
  intro s hs
  obtain ⟨B,conv,sub,h⟩ := M.nearby κ hκ ha sm s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,M.snap_gen]
  apply Submodule.smul_mem
  exact G.smooth_chain (v := M.center ∘ simplexLabels s κ)
    (fun t => sub (affineModel_sub conv (fun i => (h (vert q i)).2) t))

theorem SmoothNet.representative [Nonempty I] (a : Chain q E)
    (ha : ChainIn X a) (za : IsCycle a) :
    ∃ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b, ChainIn X b ∧ boundary q b = a - u := by
  obtain ⟨κ,hκ⟩ := M.choose
  obtain ⟨c,hc,zc,sm,b,hb,eb⟩ := diameter_subdivision M.pos a ha za
  obtain ⟨hu,zu,g,hg,eg⟩ := M.snap_cycle κ hκ hc zc sm
  refine ⟨M.snap κ q c,hu,G.tiny_smooth hκ hc sm,zu,b+g,chainIn_add hb hg,?_⟩
  rw [map_add,eb,eg,sub_add_sub_cancel]

end SmallHodge
end
end

-- SingularQuotient
section
/-!
Homology realized as the image of supported cycles in ambient chains
modulo supported boundaries. All definitions are linear. This avoids
any arbitrary extension of the Hodge action away from the cycle space.
-/
noncomputable section
namespace SmallHodge

variable {C D : Type} [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]

def homology (bdrop : D →ₗ[ℚ] C) (cycles : Submodule ℚ C) (allowed : Submodule ℚ D) :
    Submodule ℚ (C ⧸ allowed.map bdrop) :=
  LinearMap.range ((allowed.map bdrop).mkQ.comp cycles.subtype)

def homologyClass (bdrop : D →ₗ[ℚ] C) (cycles : Submodule ℚ C) (allowed : Submodule ℚ D) :
    cycles →ₗ[ℚ] homology bdrop cycles allowed :=
  ((allowed.map bdrop).mkQ.comp cycles.subtype).rangeRestrict

lemma class_eq_iff (bdrop : D →ₗ[ℚ] C) (cycles : Submodule ℚ C) (allowed : Submodule ℚ D)
    (x y : cycles) :
    homologyClass bdrop cycles allowed x = homologyClass bdrop cycles allowed y ↔
      ∃ b ∈ allowed, bdrop b = x.val - y.val := by
  rw [← Subtype.val_inj]
  exact Submodule.Quotient.eq (allowed.map bdrop)

lemma class_surjective (bdrop : D →ₗ[ℚ] C) (cycles : Submodule ℚ C) (allowed : Submodule ℚ D) :
    Function.Surjective (homologyClass bdrop cycles allowed) :=
  LinearMap.surjective_rangeRestrict _

end SmallHodge
end
end

-- ChainHomology
section
/-!
Homology of any subspace using exactly the supported, unnormalized
singular chains in the problem. The ambient simplices are unchanged.
-/
noncomputable section
namespace SmallHodge
open OMA.S_wp_hodge_conjecture SmallLocal
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Y : Set E}

def restricted (U : Set E) (j : ℕ) : Submodule ℚ (Chain j E) where
  carrier := {x | ChainIn U x}
  zero_mem' := chainIn_zero U
  add_mem' := fun a b => chainIn_add a b
  smul_mem' := by
    intro q x hx s hs t
    exact hx s (fun h => hs (by simp [h])) t
private lemma zero_cycle : IsCycle (0 : Chain j E) := by
  cases j with
  | zero => trivial
  | succ i => exact map_zero (boundary i)

private lemma sum_cycles {a b : Chain j E} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a+b) := by
  cases j with
  | zero => trivial
  | succ i =>
    change boundary i a = 0 at ha
    change boundary i b = 0 at hb
    change boundary i (a+b) = 0
    rw [map_add,ha,hb,add_zero]

private lemma smul_cycle (q : ℚ) {a : Chain j E} (ha : IsCycle a) :
    IsCycle (q • a) := by
  cases j with
  | zero => trivial
  | succ i =>
    change boundary i a = 0 at ha
    change boundary i (q • a) = 0
    rw [map_smul,ha,smul_zero]

abbrev allowedChains (X : Set E) (j : ℕ) := restricted X j

def supportedCycles (X : Set E) (j : ℕ) : Submodule ℚ (Chain j E) where
  carrier := {a | ChainIn X a ∧ IsCycle a}
  zero_mem' := ⟨chainIn_zero X,zero_cycle⟩
  add_mem' := fun ha hb => ⟨chainIn_add ha.1 hb.1,sum_cycles ha.2 hb.2⟩
  smul_mem' := fun q _ ha => ⟨(restricted X j).smul_mem q ha.1,smul_cycle q ha.2⟩

abbrev XHom (X : Set E) (j : ℕ) :=
  ↥(homology (boundary j) (supportedCycles X j) (allowedChains X (j+1)))

abbrev XClass (X : Set E) (j : ℕ) :
    supportedCycles X j →ₗ[ℚ] XHom X j :=
  homologyClass (boundary j) (supportedCycles X j) (allowedChains X (j+1))

end SmallHodge
end
end

section
noncomputable section
namespace SmallHodge
open Set Metric SmallLocal OMA.S_wp_hodge_conjecture
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {X : Set E} {q : ℕ} (M : RetractModel X I)

def RetractModel.span (q : ℕ) : Submodule ℚ (Chain q E) :=
  Submodule.span ℚ (range (fun v : Fin (q+1) → I => M.model v))

theorem RetractModel.snap_mem (κ : E → I) (a : Chain q E) : M.snap κ q a ∈ M.span q := by
  rw [expand_gen a,map_sum]
  apply Submodule.sum_mem
  intro s _
  rw [map_smul,M.snap_gen]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))

theorem RetractModel.representative [Nonempty I] (a : supportedCycles X q) :
    ∃ u : supportedCycles X q, u.val ∈ M.span q ∧ XClass X q a = XClass X q u := by
  obtain ⟨κ,hκ⟩ := M.choose
  obtain ⟨c,hc,zc,tiny,b,hb,eb⟩ := diameter_subdivision M.pos a.val a.property.1 a.property.2
  obtain ⟨hu,zu,g,hg,eg⟩ := M.snap_cycle κ hκ hc zc tiny
  refine ⟨⟨M.snap κ q c,hu,zu⟩,M.snap_mem κ c,(class_eq_iff _ _ _ _ _).mpr ?_⟩
  refine ⟨b+g,chainIn_add hb hg,?_⟩
  rw [map_add,eb,eg]
  exact sub_add_sub_cancel _ _ _

include M in
theorem RetractModel.finite [Finite I] [Nonempty I] (q : ℕ) :
    FiniteDimensional ℚ (XHom X q) := by
  let W := M.span q ⊓ supportedCycles X q
  have left : W ≤ M.span q := inf_le_left
  have right : W ≤ supportedCycles X q := inf_le_right
  let : FiniteDimensional ℚ (M.span q) :=
    FiniteDimensional.span_of_finite ℚ (finite_range _)
  let : FiniteDimensional ℚ W :=
    FiniteDimensional.of_injective (Submodule.inclusion left) (Submodule.inclusion_injective left)
  apply FiniteDimensional.of_surjective ((XClass X q).comp (Submodule.inclusion right))
  intro x
  obtain ⟨a,rfl⟩ := class_surjective (boundary q) (supportedCycles X q) (allowedChains X (q+1)) x
  obtain ⟨u,hu,eq⟩ := M.representative a
  exact ⟨⟨u.val,hu,u.property⟩,eq.symm⟩

end SmallHodge
end
end
-- SmoothProjective
section
/-!
The smoothness hypothesis in the question supplies a smooth global
ambient map which is a retraction on a neighborhood. This yields
smooth representatives in all degrees of the original chain complex.
-/
noncomputable section
namespace SmallHodge
open Set SmallLocal SupportDimension OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {n d q : ℕ} {X : Set (HSpace n)}

theorem projective_smooth_retract (sm : SmoothProj n d X) :
    ∃ (V : Set (HSpace n)) (g : HSpace n → HSpace n),
      IsOpen V ∧ X ⊆ V ∧ ContDiff ℝ ∞ g ∧ MapsTo g V X ∧ ∀ x ∈ X, g x = x := by
  refine compose_retractions (SmallNerve.isCompact_of_projAlg sm.1) ?_
  intro x hx
  obtain ⟨A,hA⟩ := smooth_charts sm x hx
  exact A.retract ⟨hx,hA⟩

theorem projective_smooth_net (sm : SmoothProj n d X) :
    ∃ (m : ℕ) (M : RetractModel X (Fin (m+1))), Nonempty (SmoothNet M) := by
  obtain ⟨V,g,op,sub,reg,mem,fix⟩ := projective_smooth_retract sm
  exact smooth_net (SmallNerve.isCompact_of_projAlg sm.1) op sub g reg mem fix

theorem smooth_representative (sm : SmoothProj n d X) (a : Chain q (HSpace n))
    (ha : ChainIn X a) (za : IsCycle a) :
    ∃ u, ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b, ChainIn X b ∧ boundary q b = a - u := by
  obtain ⟨m,M,⟨G⟩⟩ := projective_smooth_net sm
  exact G.representative a ha za

theorem smooth_homology (sm : SmoothProj n d X) (x : XHom X q) :
    ∃ a : supportedCycles X q, IsSmoothChain a.val ∧ XClass X q a = x := by
  obtain ⟨u,rfl⟩ := class_surjective (boundary q) (supportedCycles X q) (allowedChains X (q+1)) x
  obtain ⟨a,ha,sa,za,b,hb,eb⟩ := smooth_representative sm u.val u.property.1 u.property.2
  let v : supportedCycles X q := ⟨a,ha,za⟩
  exact ⟨v,sa,((class_eq_iff _ _ _ u v).mpr ⟨b,hb,eb⟩).symm⟩

end SmallHodge
end
end
namespace SmallHodge
open OMA.S_wp_hodge_conjecture

theorem frame_basis : OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H3_R1.H1 := by
  intro m h Z sm k _ _
  obtain ⟨r,M,_⟩ := projective_smooth_net sm
  let q := 2*k
  let _ := M.finite q
  let C := regularChains (HSpace m) q ⊓ supportedCycles Z q
  let A : C →ₗ[ℚ] supportedCycles Z q := Submodule.inclusion inf_le_right
  let L := (XClass Z q).comp A
  have sur : Function.Surjective L := by
    intro x
    obtain ⟨a,sa,ha⟩ := smooth_homology sm x
    exact ⟨⟨a.val,sa,a.property⟩,ha⟩
  obtain ⟨s,hs⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let N := Module.finrank ℚ (XHom Z q)
  let e : XHom Z q ≃ₗ[ℚ] (Fin N → ℚ) := (Module.finBasis ℚ (XHom Z q)).equivFun
  let W := s.comp e.symm.toLinearMap
  let U := C.subtype.comp W
  have ev (v : Fin N → ℚ) : XClass Z q (A (W v)) = e.symm v :=
    LinearMap.congr_fun hs (e.symm v)
  let B := Pi.basisFun ℚ (Fin N)
  refine ⟨N, fun i => U (B i), fun i => ⟨(W (B i)).property.2.1,
    (W (B i)).property.1, (W (B i)).property.2.2⟩, ?_⟩
  intro u hu zu
  let c : supportedCycles Z q := ⟨u,hu,zu⟩
  let v := e (XClass Z q c)
  have expansion : ∑ i, B.repr v i • U (B i) = U v := by
    simpa only [map_sum, map_smul] using congrArg U (B.sum_repr v)
  refine ⟨fun i => B.repr v i, ?_⟩
  rw [expansion]
  apply (class_eq_iff (boundary q) (supportedCycles Z q) (allowedChains Z (q+1))
    c (A (W v))).mp
  change XClass Z q c = XClass Z q (A (W v))
  rw [ev]
  exact (e.symm_apply_apply _).symm

end SmallHodge

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R2_H1_R1_H3_R1.H1 := SmallHodge.frame_basis
