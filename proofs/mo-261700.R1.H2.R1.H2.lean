import OMAReductions.R_mo_261700_R1_H2_R1
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.RiemannMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Convex.Contractible

/-!
# Outer polygonal approximation of rectifiable Jordan regions (`mo-261700.R1.H2.R1.H2`)

Question: https://mathoverflow.net/questions/261700

Every compact plane region bounded by a rectifiable Jordan curve is the intersection of a decreasing
sequence of regions bounded by simple closed polygons with rational vertices, and the perimeters of
the polygons converge to the perimeter of the region. No novelty is claimed. M. Baur, arXiv:2612.01944,
Lemma 7.1, proves the corresponding statement for analytic outer curves, with the same exterior conformal map
`z0 + 1 / h`; that the curves can be taken to be rational polygons is an elementary addition made here. Lengths are
controlled there by convergence of the derivatives in `L¹`, and here by the maximum principle (point 3).
The step does not settle the question: the inequality for rational polygons (`H1` of the same reduction) is separate.

Proof, in the complex plane.
1. By the planar Schoenflies theorem the region is `Φ (closed disc)` for a homeomorphism `Φ` of the plane.
   In the coordinate `1 / (w - Φ 0)` the exterior becomes a bounded simply connected domain.
2. The Riemann mapping theorem gives a conformal map `G` of the disc onto it. A length-area estimate
   and the homeomorphism show that `G` extends continuously to the closed disc, injectively on the circle
   (Carathéodory). So `E = Φ 0 + 1 / G` is an exterior conformal map with boundary values on the curve.
3. For a root of unity `ω`, `z * (E (z ω^(k+1)) - E (z ω^k))`, over all `k`, is holomorphic with values in `ℓ¹`.
   By the maximum principle the inscribed polygon at radius `r < 1` has length at most `L / r`.
4. `t ↦ E (r exp (2 π i t))` is smooth and bi-Lipschitz on the circle, so the piecewise linear interpolation on a
   fine grid is still injective, even after the vertices are moved to nearby rational points.
5. A winding argument shows that the polygon encloses the region. Lower semicontinuity of the length
   gives the other inequality for the perimeters.

Reused, with links at the place: the planar Schoenflies theorem. The proofs of the Riemann mapping theorem, of the
boundary extension and of the approximation itself were written for this file, on top of Mathlib.
-/

section
/-! ## Planar Schoenflies theorem -/
/-! Planar Schoenflies theorem, copied from the proof of step mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3 on main.
That file adapts PaperLib (Google DeepMind and contributors, Apache-2.0) and the proof of mo-509638; its source lines are kept. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-424953.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-509638.lean (via LTS Wiki)
noncomputable section
noncomputable section

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Defs.lean line 81
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology unitInterval Graph
universe u v w

noncomputable def componentsIn {S : Type u} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
  (connectedComponentIn F) '' F

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/TopologyStatements.lean line 80
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology
universe u

def IsJordanSplit {S : Type u} [TopologicalSpace S] (F A B : Set S) : Prop :=
  A ≠ B ∧ componentsIn (univ \ F) = {A, B} ∧ frontier A = F ∧ frontier B = F

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/PlaneLog.lean line 30
namespace OMA.PlanarSchoenfliesSource

open Set Topology Complex


universe u

/-- The function `f` has a continuous logarithm on the set `X`. -/
def HasLogOn {T : Type u} [TopologicalSpace T] (X : Set T) (f : T → ℂ) : Prop :=
  ∃ g : T → ℂ, ContinuousOn g X ∧ ∀ x ∈ X, f x = exp (g x)

section Basic

variable {T : Type u} [TopologicalSpace T] {X Y : Set T} {f f₁ f₂ : T → ℂ}

theorem HasLogOn.mono (h : HasLogOn Y f) (hX : X ⊆ Y) : HasLogOn X f := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨g, hg.mono hX, fun x hx => hf x (hX hx)⟩

theorem HasLogOn.congr (h : HasLogOn X f₁) (hf : ∀ x ∈ X, f₂ x = f₁ x) : HasLogOn X f₂ := by
  obtain ⟨g, hg, hf'⟩ := h
  exact ⟨g, hg, fun x hx => (hf x hx).trans (hf' x hx)⟩

theorem HasLogOn.mul (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x * f₂ x := by
  obtain ⟨g₁, hg₁, hf₁⟩ := h₁
  obtain ⟨g₂, hg₂, hf₂⟩ := h₂
  exact ⟨fun x => g₁ x + g₂ x, hg₁.add hg₂, fun x hx => by
    simp only [hf₁ x hx, hf₂ x hx, exp_add]⟩

theorem HasLogOn.inv (h : HasLogOn X f) : HasLogOn X fun x => (f x)⁻¹ := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨fun x => - g x, hg.neg, fun x hx => by
    simp only [hf x hx, exp_neg]⟩

theorem HasLogOn.div (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x / f₂ x := by
  simpa [div_eq_mul_inv] using h₁.mul h₂.inv

theorem hasLogOn_const {c : ℂ} (hc : c ≠ 0) : HasLogOn X fun _ => c :=
  ⟨fun _ => log c, continuousOn_const, fun _ _ => (exp_log hc).symm⟩

/-- A function with values in the slit plane has a logarithm: the principal one. -/
theorem hasLogOn_of_slitPlane (hf : ContinuousOn f X) (h : ∀ x ∈ X, f x ∈ slitPlane) :
    HasLogOn X f :=
  ⟨fun x => log (f x), hf.clog h, fun x hx => (exp_log (slitPlane_ne_zero (h x hx))).symm⟩

/-- A continuous function on a preconnected set with values in $2 \pi i \mathbb{Z}$ is constant. -/
theorem eq_of_exp_eq_one {g : T → ℂ} (hX : IsPreconnected X) (hg : ContinuousOn g X)
    (h : ∀ x ∈ X, exp (g x) = 1) {x y : T} (hx : x ∈ X) (hy : y ∈ X) : g x = g y := by
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hint : ∀ x ∈ X, ∃ n : ℤ, g x = n * (2 * Real.pi * I) := fun x hx =>
    Complex.exp_eq_one_iff.mp (h x hx)
  have hre : ContinuousOn (fun x => (g x / (2 * Real.pi * I)).re) X :=
    Complex.continuous_re.comp_continuousOn (hg.div_const _)
  have himg : (fun x => (g x / (2 * Real.pi * I)).re) '' X ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hint x hx
    refine ⟨n, ?_⟩
    change _ = (g x / (2 * Real.pi * I)).re
    rw [hn, mul_div_assoc, div_self hpi, mul_one]
    simp
  have htd : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  have hsub := htd _ himg (hX.image _ hre)
  have heq := hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  obtain ⟨n, hn⟩ := hint x hx
  obtain ⟨k, hk⟩ := hint y hy
  have hdiv : ∀ n : ℤ, ((n : ℂ) * (2 * Real.pi * I) / (2 * Real.pi * I)).re = n := fun n => by
    rw [mul_div_assoc, div_self hpi, mul_one]
    simp
  have heq' : (g x / (2 * Real.pi * I)).re = (g y / (2 * Real.pi * I)).re := heq
  rw [hn, hk, hdiv, hdiv, Int.cast_inj] at heq'
  have heq := heq'
  rw [hn, hk, heq]

theorem hasLogOn_iff_subtype {K : Set T} {f : T → ℂ} :
    HasLogOn K f ↔ ∃ g : C(K, ℂ), ∀ x : K, f x = exp (g x) := by
  classical
  constructor
  · rintro ⟨g, hg, hf⟩
    exact ⟨⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩, fun x => hf x x.2⟩
  · rintro ⟨g, hf⟩
    refine ⟨fun x => if h : x ∈ K then g ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert g.continuous using 1
      ext x
      simp [Set.domRestrict, x.2]
    · simp only [hx, dite_true]
      exact hf ⟨x, hx⟩

end Basic

section Homotopy

/-- A homotopy of nonvanishing functions that starts at the constant `1` has a continuous
logarithm that starts at `0`. Route: the homotopy lifting property of the covering
`Complex.isCoveringMap_exp`. -/
theorem exists_log_of_homotopy {A : Type u} [TopologicalSpace A] (H : C(unitInterval × A, ℂ))
    (h0 : ∀ a, H (0, a) = 1) (hne : ∀ p, H p ≠ 0) :
    ∃ g : C(unitInterval × A, ℂ), (∀ p, exp (g p) = H p) ∧ ∀ a, g (0, a) = 0 := by
  let H' : C(unitInterval × A, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p, hne p⟩, by fun_prop⟩
  have hH0 : ∀ a, H' (0, a) = (fun z : ℂ => (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0}))
      ((ContinuousMap.const A (0 : ℂ)) a) := by
    intro a
    apply Subtype.ext
    simp [H', h0]
  let G := isCoveringMap_exp.liftHomotopy H' (ContinuousMap.const A (0 : ℂ)) hH0
  refine ⟨G, fun p => ?_, fun a => ?_⟩
  · have := congr_fun (isCoveringMap_exp.liftHomotopy_lifts H' (ContinuousMap.const A (0 : ℂ)) hH0)
        p
    exact congr_arg Subtype.val this
  · exact isCoveringMap_exp.liftHomotopy_zero H' (ContinuousMap.const A (0 : ℂ)) hH0 a

variable {T : Type u} [TopologicalSpace T]

/-- If `H` is a homotopy of nonvanishing functions on `K` from the constant `1` to `f`, then `f`
has a logarithm on `K`. -/
theorem hasLogOn_of_homotopy {K : Set T} (H : unitInterval → T → ℂ)
    (hc : ContinuousOn (fun p : unitInterval × T => H p.1 p.2) (univ ×ˢ K))
    (h0 : ∀ x ∈ K, H 0 x = 1) (hne : ∀ t, ∀ x ∈ K, H t x ≠ 0) :
    HasLogOn K (H 1) := by
  rw [hasLogOn_iff_subtype]
  let H' : C(unitInterval × K, ℂ) := ⟨fun p => H p.1 p.2.1, by
    have : Continuous (fun p : unitInterval × K => ((p.1, p.2.1) : unitInterval × T)) := by fun_prop
    exact hc.comp_continuous this fun p => ⟨mem_univ _, p.2.2⟩⟩
  obtain ⟨g, hg, -⟩ := exists_log_of_homotopy H' (fun a => h0 a a.2)
    (fun p => hne p.1 p.2 p.2.2)
  exact ⟨⟨fun x => g (1, x), by fun_prop⟩, fun x => (hg (1, x)).symm⟩

/-- A nonvanishing continuous function on a real vector space has a logarithm: contract the space
to the origin. -/
theorem hasLogOn_univ_of_ne_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : HasLogOn univ f := by
  have h := hasLogOn_of_homotopy (K := (univ : Set E))
    (fun t x => f ((t : ℝ) • x) / f 0)
    (by apply Continuous.continuousOn; fun_prop)
    (fun x _ => by simp [hne 0]) (fun t x _ => div_ne_zero (hne _) (hne 0))
  have h2 := h.mul (hasLogOn_const (hne 0))
  refine h2.congr fun x _ => ?_
  simp [hne 0]

/-- A logarithm of `f ∘ g` on a compact set `K`, with `g` injective on `K`, gives a logarithm of `f`
on the image of `K`. -/
theorem hasLogOn_image {T' : Type*} [TopologicalSpace T'] [T2Space T'] {K : Set T}
    (hK : IsCompact K)
    {g : T → T'} (hg : ContinuousOn g K) (hinj : InjOn g K) {f : T' → ℂ}
    (h : HasLogOn K fun x => f (g x)) : HasLogOn (g '' K) f := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e₀ : K ≃ g '' K := Equiv.Set.imageOfInjOn g K hinj
  have he₀ : Continuous e₀ :=
    (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  let e : K ≃ₜ g '' K := he₀.homeoOfEquivCompactToT2
  obtain ⟨l, hl⟩ := hasLogOn_iff_subtype.mp h
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (e.symm y), by fun_prop⟩, fun y => ?_⟩
  have h1 := hl (e.symm y)
  have h2 : g (e.symm y).1 = y.1 := congr_arg Subtype.val (e.apply_symm_apply y)
  rw [← h2]
  exact h1

end Homotopy

section Circle

/-- The function $(z - a)^m$ has no logarithm on a circle around `a`, unless `m = 0`. Going once
around the circle would change the logarithm by $2 \pi i m$. -/
theorem eq_zero_of_hasLogOn_sphere {a : ℂ} {R : ℝ} (hR : 0 < R) {m : ℤ}
    (h : HasLogOn (Metric.sphere a R) fun z => (z - a) ^ m) : m = 0 := by
  obtain ⟨g, hg, hf⟩ := h
  let c : ℝ → ℂ := fun t => a + R * exp (t * I)
  have hc : Continuous c := by fun_prop
  have hmem : ∀ t, c t ∈ Metric.sphere a R := fun t => by
    simp only [Metric.mem_sphere, dist_eq_norm, c, add_sub_cancel_left, norm_mul, norm_real,
      norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  let k : ℝ → ℂ := fun t => g (c t) - m * (t * I) - m * log R
  have hk : Continuous k := by
    have : Continuous fun t => g (c t) := hg.comp_continuous hc hmem
    exact (this.sub (continuous_const.mul (continuous_ofReal.mul continuous_const))).sub
      continuous_const
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hexp : ∀ t ∈ (univ : Set ℝ), exp (k t) = 1 := by
    intro t _
    have h1 : (c t - a) ^ m = _ := hf (c t) (hmem t)
    have h2 : c t - a = R * exp (t * I) := by simp [c]
    rw [h2, mul_zpow] at h1
    have h3 : exp (m * (t * I)) = exp (t * I) ^ m := exp_int_mul _ _
    have h4 : exp (m * log R) = (R : ℂ) ^ m := by rw [exp_int_mul, exp_log hR']
    simp only [k]
    rw [exp_sub, exp_sub, ← h1, h3, h4]
    have h5 : exp (t * I) ≠ 0 := exp_ne_zero _
    have h6 : (R : ℂ) ^ m ≠ 0 := zpow_ne_zero _ hR'
    have h7 : exp (t * I) ^ m ≠ 0 := zpow_ne_zero _ h5
    field_simp
  have heq := eq_of_exp_eq_one isPreconnected_univ hk.continuousOn hexp
    (mem_univ (2 * Real.pi)) (mem_univ 0)
  have hc2 : c (2 * Real.pi) = c 0 := by
    simp only [c]
    push_cast
    rw [exp_two_pi_mul_I]
    simp
  simp only [k, hc2] at heq
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : (m : ℂ) * (2 * Real.pi * I) = 0 := by
    push_cast at heq
    linear_combination -heq
  have hm : (m : ℂ) = 0 := (mul_eq_zero.mp this).resolve_right hpi
  exact_mod_cast hm

end Circle

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/PlaneSeparation.lean line 33
namespace OMA.PlanarSchoenfliesSource

open Set Topology Complex Metric


/-- A component of the complement of a closed set is open. -/
theorem isOpen_component {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    IsOpen (connectedComponentIn Kᶜ a) :=
  hK.isOpen_compl.connectedComponentIn

/-- A component of the complement of a closed set has its frontier in the set. -/
theorem frontier_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    frontier (connectedComponentIn Kᶜ a) ⊆ K := by
  intro x hx
  by_contra hxK
  have hU := isOpen_component hK a
  rw [hU.frontier_eq] at hx
  have hV := isOpen_component hK x
  have hxV : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx.1 _ hV hxV
  have h1 := connectedComponentIn_eq hyU
  have h2 := connectedComponentIn_eq hyV
  exact hx.2 (by rw [h1, ← h2]; exact hxV)

/-- The closure of a component lies in the component and the closed set. -/
theorem closure_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    closure (connectedComponentIn Kᶜ a) ⊆ connectedComponentIn Kᶜ a ∪ K := by
  intro x hx
  by_cases h : x ∈ connectedComponentIn Kᶜ a
  · exact Or.inl h
  · refine Or.inr (frontier_component_subset hK a ⟨hx, fun hi => h ?_⟩)
    exact interior_subset hi

/-- If `a, b` lie in one component of the complement of `K`, then $(z - a)/(z - b)$ has a
logarithm on `K`: move `b` to `a` along a path in the complement. -/
theorem hasLogOn_div_of_same_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∈ connectedComponentIn Kᶜ a) :
    HasLogOn K fun z => (z - b) / (z - a) := by
  have hU := isOpen_component hK a
  have hconn : IsPathConnected (connectedComponentIn Kᶜ a) :=
    (hU.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr ha)
  obtain ⟨γ, hγ⟩ := hconn.joinedIn a (mem_connectedComponentIn ha) b hb
  have hγK : ∀ t, γ t ∉ K := fun t h => connectedComponentIn_subset _ _ (hγ t) h
  have hne : ∀ z ∈ K, z - a ≠ 0 := fun z hz h => ha (by rwa [sub_eq_zero.mp h] at hz)
  have h := hasLogOn_of_homotopy (K := K) (fun t z => (z - γ t) / (z - a))
    (by
      apply ContinuousOn.div
      · exact (continuous_snd.continuousOn).sub
          (γ.continuous.comp continuous_fst).continuousOn
      · exact (continuous_snd.continuousOn).sub continuousOn_const
      · rintro ⟨t, z⟩ ⟨-, hz⟩
        exact hne z hz)
    (fun z hz => by
      simp only [γ.source]
      exact div_self (hne z hz))
    (fun t z hz => div_ne_zero (fun h => hγK t (by rwa [sub_eq_zero.mp h] at hz)) (hne z hz))
  simpa using h

/-- **The obstruction.** Let `U` be a bounded open set containing `a`. Let `h` be continuous and
without zeros on the closure of `U`. If $(z - a)^m / h(z)$ has a logarithm on the frontier of `U`,
then `m = 0`. Extend the logarithm to the plane by the Tietze theorem. Then $h$ times the
exponential of the extension, on `U`, and $(z - a)^m$, off `U`, paste to a function without zeros
on the plane. It has a logarithm, which contradicts `eq_zero_of_hasLogOn_sphere` on a big circle
around `a`. -/
theorem eq_zero_of_hasLogOn_frontier {U : Set ℂ} {a : ℂ} {m : ℤ} {h : ℂ → ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : a ∈ U)
    (hh : ContinuousOn h (closure U)) (hne : ∀ z ∈ closure U, h z ≠ 0)
    (hlog : HasLogOn (frontier U) fun z => (z - a) ^ m / h z) : m = 0 := by
  classical
  obtain ⟨g₀, hg₀⟩ := hasLogOn_iff_subtype.mp hlog
  obtain ⟨G, hG⟩ := g₀.exists_restrict_eq isClosed_frontier
  have hGeq : ∀ z (hz : z ∈ frontier U), G z = g₀ ⟨z, hz⟩ := fun z hz => by
    rw [← hG]; rfl
  let F : ℂ → ℂ := fun z => if z ∈ U then h z * exp (G z) else (z - a) ^ m
  have haU : ∀ z ∈ closure Uᶜ, z - a ≠ 0 := by
    intro z hz hza
    rw [closure_compl] at hz
    apply hz
    rw [hU.interior_eq, sub_eq_zero.mp hza]
    exact ha
  have hF : Continuous F := by
    refine continuous_if ?_ ?_ ?_
    · intro z hz
      have hz' : z ∈ frontier U := hz
      have h1 := hg₀ ⟨z, hz'⟩
      have h2 : z ∈ closure U := hz'.1
      rw [hGeq z hz']
      change _ = (z - a) ^ m
      have h3 : (z - a) ^ m / h z = exp (g₀ ⟨z, hz'⟩) := h1
      rw [← h3]
      field_simp [hne z h2]
    · exact hh.mul (G.continuous.comp continuous_id |>.cexp).continuousOn
    · refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m ?_
      intro z hz
      exact Or.inl (haU z hz)
  have hFne : ∀ z, F z ≠ 0 := by
    intro z
    by_cases hz : z ∈ U
    · simp only [F, hz, ite_true]
      exact mul_ne_zero (hne z (subset_closure hz)) (exp_ne_zero _)
    · simp only [F, hz, ite_false]
      exact zpow_ne_zero _ (haU z (subset_closure hz))
  obtain ⟨R, hR⟩ := hb.subset_ball a
  have hRpos : 0 < R := by
    have := hR ha
    exact pos_of_mem_ball this
  refine eq_zero_of_hasLogOn_sphere (a := a) hRpos ?_
  refine ((hasLogOn_univ_of_ne_zero hF hFne).mono (subset_univ _)).congr fun z hz => ?_
  have hzU : z ∉ U := fun h' => by
    have h1 := hR h'
    rw [mem_ball] at h1
    rw [mem_sphere] at hz
    linarith
  simp [F, hzU]

/-- The complement of a closed disc around the origin is preconnected: it is the image of a
product of an interval and a line under polar coordinates. -/
theorem isPreconnected_compl_closedBall (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected (closedBall (0 : ℂ) R)ᶜ := by
  have h : (closedBall (0 : ℂ) R)ᶜ =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ioi R ×ˢ univ) := by
    ext z
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mem_image, mem_prod,
      mem_Ioi, mem_univ, and_true, Prod.exists]
    constructor
    · intro hz
      exact ⟨‖z‖, arg z, hz, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨r, θ, hr, rfl⟩
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (hR.trans_lt hr)]
      exact hr
  rw [h]
  refine ((isPreconnected_Ioi).prod isPreconnected_univ).image _ ?_
  apply Continuous.continuousOn
  fun_prop

/-- At most one component of the complement of a compact set is unbounded. -/
theorem component_bounded_or {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    Bornology.IsBounded (connectedComponentIn Kᶜ a) ∨
      Bornology.IsBounded (connectedComponentIn Kᶜ b) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R', hR'pos, hR'⟩ : ∃ R' : ℝ, 0 ≤ R' ∧ K ⊆ closedBall (0 : ℂ) R' :=
    ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hE := isPreconnected_compl_closedBall R' hR'pos
  have hEK : (closedBall (0 : ℂ) R')ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hR'
  by_contra hcon
  push Not at hcon
  have key : ∀ c, c ∉ K → ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c) →
      (closedBall (0 : ℂ) R')ᶜ ⊆ connectedComponentIn Kᶜ c := by
    intro c hc hunb
    have : ∃ x ∈ connectedComponentIn Kᶜ c, x ∈ (closedBall (0 : ℂ) R')ᶜ := by
      by_contra hno
      push Not at hno
      exact hunb ((isBounded_closedBall (x := (0 : ℂ)) (r := R')).subset fun x hx => by
        simpa using hno x hx)
    obtain ⟨x, hxc, hxE⟩ := this
    have h1 := hE.subset_connectedComponentIn hxE hEK
    rw [← connectedComponentIn_eq hxc] at h1
    exact h1
  have h1 := key a ha hcon.1
  have h2 := key b hb hcon.2
  obtain ⟨y, hy⟩ : ((closedBall (0 : ℂ) R')ᶜ).Nonempty := by
    refine ⟨((R' + 1 : ℝ) : ℂ), ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs,
      not_le]
    rw [abs_of_pos (by linarith)]
    linarith
  exact hab ((connectedComponentIn_eq (h1 hy)).trans (connectedComponentIn_eq (h2 hy)).symm)

/-- `b` does not lie in the closure of the component of `a`, when `b` lies in another component. -/
theorem notMem_closure_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    b ∉ closure (connectedComponentIn Kᶜ a) := by
  intro h
  rcases closure_component_subset hK a h with h | h
  · exact hab (connectedComponentIn_eq h)
  · exact hb h

/-- Eilenberg's criterion, the hard direction: if $(z - a)/(z - b)$ has a logarithm on the compact
set `K`, then `a` and `b` lie in the same component of the complement of `K`. -/
theorem component_eq_of_hasLogOn {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∉ K) (hlog : HasLogOn K fun z => (z - a) / (z - b)) :
    connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b := by
  by_contra hab
  have main : ∀ {a b : ℂ}, a ∉ K → b ∉ K →
      connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b →
      Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      HasLogOn K (fun z => (z - a) / (z - b)) → False := by
    intro a b ha hb hab hbd hlog
    have hne : ∀ z ∈ closure (connectedComponentIn Kᶜ a), z - b ≠ 0 := fun z hz h => by
      rw [sub_eq_zero] at h
      exact notMem_closure_component hK.isClosed hb hab (h ▸ hz)
    have := eq_zero_of_hasLogOn_frontier (m := 1) (isOpen_component hK.isClosed a) hbd
      (mem_connectedComponentIn ha)
      (h := fun z => z - b) (continuousOn_id.sub continuousOn_const) hne
      ((hlog.mono (frontier_component_subset hK.isClosed a)).congr fun z _ => by simp)
    exact one_ne_zero this
  rcases component_bounded_or hK ha hb hab with h | h
  · exact main ha hb hab h hlog
  · refine main hb ha (Ne.symm hab) h (hlog.inv.congr fun z _ => ?_)
    rw [inv_div]

/-- A preconnected set that meets a set and its complement meets the frontier of the set. -/
theorem inter_frontier_nonempty_of_isPreconnected {T : Type*} [TopologicalSpace T] {C U : Set T}
    (hC : IsPreconnected C) (hin : (C ∩ U).Nonempty) (hout : (C ∩ Uᶜ).Nonempty) :
    (C ∩ frontier U).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  obtain ⟨x, hxC, hxU⟩ := hin
  obtain ⟨y, hyC, hyU⟩ := hout
  have hin' : x ∈ interior U := by
    by_contra h
    have : x ∈ C ∩ frontier U := ⟨hxC, subset_closure hxU, h⟩
    rw [hcon] at this
    exact this
  have hout' : y ∉ closure U := fun h => by
    have : y ∈ C ∩ frontier U := ⟨hyC, h, fun h' => hyU (interior_subset h')⟩
    rw [hcon] at this
    exact this
  have hdisj : Disjoint (interior U) (closure U)ᶜ :=
    Set.disjoint_left.mpr fun z hz hz' => hz' (subset_closure (interior_subset hz))
  have hsub : C ⊆ interior U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases h : z ∈ interior U
    · exact Or.inl h
    · refine Or.inr fun h' => ?_
      have : z ∈ C ∩ frontier U := ⟨hz, h', h⟩
      rw [hcon] at this
      exact this
  have := hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdisj hsub
    ⟨x, hxC, hin'⟩ hyC
  exact hout' (subset_closure (interior_subset this))

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 393
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem isCompact_of_oArc (φ : Circle ≃ₜ F) : IsCompact F := by
  have : CompactSpace F := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr this

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 547
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem componentsIn_eq_pair {T : Type u} [TopologicalSpace T] {X U V : Set T} (hU : IsOpen U)
    (hV : IsOpen V) (hUc : IsPreconnected U) (hVc : IsPreconnected V) (hUn : U.Nonempty)
    (hVn : V.Nonempty) (hdisj : Disjoint U V) (hX : X = U ∪ V) :
    componentsIn X = {U, V} := by
  have key : ∀ {U V : Set T}, IsOpen U → IsOpen V → IsPreconnected U → Disjoint U V →
      ∀ x ∈ U, connectedComponentIn (U ∪ V) x = U := by
    intro U V hU hV hUc hdisj x hx
    refine Subset.antisymm ?_ (hUc.subset_connectedComponentIn hx subset_union_left)
    have hC := isPreconnected_connectedComponentIn (F := U ∪ V) (x := x)
    have hsub := connectedComponentIn_subset (U ∪ V) x
    have := hC.subset_left_of_subset_union hU hV hdisj hsub
      ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
    exact this
  subst hX
  ext C
  simp only [componentsIn, mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl (key hU hV hUc hdisj x hx)
    · right
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hUn
      exact ⟨x, Or.inl hx, key hU hV hUc hdisj x hx⟩
    · obtain ⟨x, hx⟩ := hVn
      refine ⟨x, Or.inr hx, ?_⟩
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 331
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

noncomputable def upperArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (Real.pi * t))).1, by fun_prop⟩

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 380
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem upperArc_zero_ne_one (φ : Circle ≃ₜ F) : upperArc φ 0 ≠ upperArc φ 1 := by
  intro h
  have h1 : Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    φ.injective (Subtype.ext h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
  simp only [Icc.coe_zero, mul_zero, Icc.coe_one, mul_one] at hm
  have hpi := Real.pi_pos
  have h2 : (2 * m + 1 : ℝ) = 0 := by
    have : Real.pi * (2 * m + 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hpi.ne'
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 428
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem div_sub_continuousOn {K : Set ℂ} {a b : ℂ} (hb : b ∉ K) :
    ContinuousOn (fun z => (z - a) / (z - b)) K := by
  refine (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_
  intro z hz h
  exact hb (by rwa [sub_eq_zero.mp h] at hz)

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 335
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

noncomputable def lowerArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (-(Real.pi * t)))).1, by fun_prop⟩

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 338
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem lowerArc_zero (φ : Circle ≃ₜ F) : lowerArc φ 0 = upperArc φ 0 := by
  change (φ (Circle.exp (-(Real.pi * ((0 : unitInterval) : ℝ))))).1 =
      (φ (Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)))).1
  simp

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 306
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem semicircle_inter {s t : unitInterval} (h : Circle.exp (Real.pi * s) =
    Circle.exp (-(Real.pi * t))) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hpi := Real.pi_pos
  have hs := s.2
  have ht := t.2
  have hst : (s : ℝ) + t = 2 * m := by
    have : Real.pi * ((s : ℝ) + t) = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hm0 : (0 : ℝ) ≤ m := by linarith [hs.1, ht.1]
  have hm1 : (m : ℝ) ≤ 1 := by linarith [hs.2, ht.2]
  have hm0' : 0 ≤ m := by exact_mod_cast hm0
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · left
    simp only [Int.cast_zero, mul_zero] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [ht.1, hs.1]),
      Subtype.ext (show (t : ℝ) = 0 by linarith [ht.1, hs.1])⟩
  · right
    simp only [Int.cast_one, mul_one] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [ht.2, hs.2]),
      Subtype.ext (show (t : ℝ) = 1 by linarith [ht.2, hs.2])⟩

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 343
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem lowerArc_one (φ : Circle ≃ₜ F) : lowerArc φ 1 = upperArc φ 1 := by
  have h3 : Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
  change (φ (Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))))).1 =
      (φ (Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)))).1
  rw [h3]

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 364
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem range_upper_inter_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∩ range (lowerArc φ) = {upperArc φ 0, upperArc φ 1} := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have h : Circle.exp (Real.pi * s) = Circle.exp (-(Real.pi * t)) :=
      φ.injective (Subtype.ext ht.symm)
    rcases semicircle_inter h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h1 := lowerArc_zero φ
    have h2 := lowerArc_one φ
    rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨0, h1⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨1, h2⟩⟩

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 443
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem exponent_eq_zero (hF : IsClosed F) {a b c : ℂ} (hb : b ∉ F) (hc : c ∉ F)
    (ha : a ∉ F) (hbdd : Bornology.IsBounded (connectedComponentIn Fᶜ a))
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c) {m₁ m₂ : ℤ}
    (hlog : HasLogOn F fun z => ((z - a) / (z - c)) ^ m₁ * ((z - b) / (z - c)) ^ m₂) : m₁ = 0 := by
  have hbU := notMem_closure_component hF hb hab
  have hcU := notMem_closure_component hF hc hac
  have hbne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - b ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hbU (h ▸ hz)
  have hcne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - c ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hcU (h ▸ hz)
  refine eq_zero_of_hasLogOn_frontier (isOpen_component hF a) hbdd (mem_connectedComponentIn ha)
    (h := fun z => (z - c) ^ m₁ * (z - b) ^ (-m₂) * (z - c) ^ m₂) ?_ ?_
    ((hlog.mono (frontier_component_subset hF a)).congr fun z hz => ?_)
  · refine ((ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₁
      fun z hz => Or.inl (hcne z hz)).mul (ContinuousOn.zpow₀
      (continuousOn_id.sub continuousOn_const) (-m₂) fun z hz => Or.inl (hbne z hz))).mul
      (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₂
      fun z hz => Or.inl (hcne z hz))
  · intro z hz
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hcne z hz)) (zpow_ne_zero _ (hbne z hz)))
      (zpow_ne_zero _ (hcne z hz))
  · have hzcl : z ∈ closure (connectedComponentIn Fᶜ a) := by
      exact (frontier_subset_closure hz)
    have h1 := hcne z hzcl
    have h2 := hbne z hzcl
    rw [div_zpow, div_zpow, zpow_neg]
    have h3 := zpow_ne_zero m₁ h1
    have h4 := zpow_ne_zero m₂ h1
    have h5 := zpow_ne_zero m₂ h2
    field_simp

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 162
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem hasLogOn_union {T : Type u} [TopologicalSpace T] {A B : Set T} (hA : IsClosed A)
    (hB : IsClosed B) {f gA gB : T → ℂ} (hgA : ContinuousOn gA A) (hgB : ContinuousOn gB B)
    (hfA : ∀ x ∈ A, f x = exp (gA x)) (hfB : ∀ x ∈ B, f x = exp (gB x))
    (hag : ∀ x ∈ A ∩ B, gA x = gB x) : HasLogOn (A ∪ B) f := by
  classical
  let g : T → ℂ := fun x => if x ∈ A then gA x else gB x
  have h1 : ContinuousOn g A := hgA.congr fun x hx => by simp [g, hx]
  have h2 : ContinuousOn g B := hgB.congr fun x hx => by
    by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hag x ⟨h, hx⟩
    · simp [g, h]
  refine ⟨g, h1.union_of_isClosed h2 hA hB, ?_⟩
  rintro x (hx | hx)
  · simp only [g, hx, ite_true]
    exact hfA x hx
  · by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hfA x h
    · simp only [g, h, ite_false]
      exact hfB x hx

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 187
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem exists_zpow_mul_zpow_hasLogOn {T : Type u} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) {p q : T} (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B)
    (hinter : A ∩ B = {p, q}) {f₁ f₂ : T → ℂ}
    (h1A : HasLogOn A f₁) (h1B : HasLogOn B f₁) (h2A : HasLogOn A f₂) (h2B : HasLogOn B f₂) :
    ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ HasLogOn (A ∪ B) fun x => f₁ x ^ m₁ * f₂ x ^ m₂ := by
  obtain ⟨g1A, c1A, e1A⟩ := h1A
  obtain ⟨g1B, c1B, e1B⟩ := h1B
  obtain ⟨g2A, c2A, e2A⟩ := h2A
  obtain ⟨g2B, c2B, e2B⟩ := h2B
  have hint : ∀ {f gA gB : T → ℂ}, (∀ x ∈ A, f x = exp (gA x)) → (∀ x ∈ B, f x = exp (gB x)) →
      ∀ x ∈ A ∩ B, ∃ n : ℤ, gA x - gB x = n * (2 * Real.pi * I) := by
    intro f gA gB hA hB x hx
    refine Complex.exp_eq_one_iff.mp ?_
    rw [exp_sub, ← hA x hx.1, ← hB x hx.2]
    have : exp (gB x) ≠ 0 := exp_ne_zero _
    rw [← hB x hx.2] at this
    exact div_self this
  obtain ⟨n1p, h1p⟩ := hint e1A e1B p hp
  obtain ⟨n1q, h1q⟩ := hint e1A e1B q hq
  obtain ⟨n2p, h2p⟩ := hint e2A e2B p hp
  obtain ⟨n2q, h2q⟩ := hint e2A e2B q hq
  -- The obstructions of the two functions.
  set n₁ := n1q - n1p
  set n₂ := n2q - n2p
  obtain ⟨m₁, m₂, hm, hzero⟩ : ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ m₁ * n₁ + m₂ * n₂ = 0 := by
    by_cases h : n₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨n₂, -n₁, Or.inr (neg_ne_zero.mpr h), by ring⟩
  let c : ℂ := ((m₁ * n1p + m₂ * n2p : ℤ) : ℂ) * (2 * Real.pi * I)
  have hexpc : exp c = 1 := Complex.exp_eq_one_iff.mpr ⟨_, rfl⟩
  have hzero' : (m₁ : ℂ) * ((n1q : ℂ) - n1p) + (m₂ : ℂ) * ((n2q : ℂ) - n2p) = 0 := by
    have : ((m₁ * n₁ + m₂ * n₂ : ℤ) : ℂ) = 0 := by rw [hzero]; simp
    simpa [n₁, n₂] using this
  refine ⟨m₁, m₂, hm, ?_⟩
  refine hasLogOn_union (gA := fun x => (m₁ : ℂ) * g1A x + (m₂ : ℂ) * g2A x)
    (gB := fun x => (m₁ : ℂ) * g1B x + (m₂ : ℂ) * g2B x + c) hA hB
    ((continuousOn_const.mul c1A).add (continuousOn_const.mul c2A))
    (((continuousOn_const.mul c1B).add (continuousOn_const.mul c2B)).add continuousOn_const)
    (fun x hx => by
      simp only [e1A x hx, e2A x hx, exp_add, exp_int_mul])
    (fun x hx => by
      simp only [e1B x hx, e2B x hx, exp_add, exp_int_mul, hexpc, mul_one]) ?_
  rw [hinter]
  rintro x (rfl | rfl)
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1p + (m₂ : ℂ) * h2p
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1q + (m₂ : ℂ) * h2q +
      (2 * Real.pi * I) * hzero'

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 240
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem circle_mem_slitPlane {z : Circle} (hz : (z : ℂ) ≠ -1) : (z : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : normSq (z : ℂ) = 1 := Circle.normSq_coe z
  rw [normSq_apply, h2] at h3
  have h4 : (z : ℂ).re = -1 := by nlinarith
  exact hz (Complex.ext (by simp [h4]) (by simp [h2]))

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 252
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem hasLogOn_diff_point {T : Type u} [TopologicalSpace T] {F : Set T} (φ : Circle ≃ₜ F)
    {f : T → ℂ} (hf : ContinuousOn f F) (hne : ∀ x ∈ F, f x ≠ 0) {x : T} (hx : x ∈ F) :
    HasLogOn (F \ {x}) f := by
  set w : Circle := φ.symm ⟨x, hx⟩ * Circle.exp Real.pi with hw
  let u : ℝ → ℂ := fun t => f (φ (w * Circle.exp t) : T)
  have hu : Continuous u := hf.comp_continuous (by fun_prop) fun t => (φ _).2
  obtain ⟨l, hl, hul⟩ := hasLogOn_univ_of_ne_zero hu fun t => hne _ (φ _).2
  have hlc : Continuous l := continuousOn_univ.mp hl
  let c : (F \ {x} : Set T) → Circle := fun y => φ.symm ⟨y.1, y.2.1⟩ * w⁻¹
  have hc : Continuous c := by fun_prop
  have hsl : ∀ y, ((c y : Circle) : ℂ) ∈ slitPlane := by
    intro y
    refine circle_mem_slitPlane fun h => y.2.2 ?_
    have h1 : c y = Circle.exp Real.pi := by
      apply Circle.ext
      rw [h, Circle.coe_exp, exp_pi_mul_I]
    have h2 : φ.symm ⟨y.1, y.2.1⟩ = φ.symm ⟨x, hx⟩ := by
      have h3 : φ.symm ⟨y.1, y.2.1⟩ = c y * w := by simp [c]
      rw [h3, h1, hw, mul_comm, mul_assoc]
      have h4 : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
        rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
      rw [h4, mul_one]
    have h5 := φ.symm.injective h2
    exact congr_arg Subtype.val h5
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (arg (c y)), ?_⟩, fun y => ?_⟩
  · refine hlc.comp (continuous_iff_continuousAt.mpr fun y => ?_)
    have hcc : Continuous fun y => ((c y : Circle) : ℂ) := by fun_prop
    exact ContinuousAt.comp (f := fun y => ((c y : Circle) : ℂ)) (g := arg)
      (continuousAt_arg (hsl y)) hcc.continuousAt
  · have h1 := hul (arg (c y)) (mem_univ _)
    have h2 : w * Circle.exp (arg (c y)) = φ.symm ⟨y.1, y.2.1⟩ := by
      rw [Circle.exp_arg]
      simp [c]
    simp only [u, h2, Homeomorph.apply_symm_apply] at h1
    exact h1



end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 399
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem hasLogOn_semicircles (φ : Circle ≃ₜ F) {f : ℂ → ℂ} (hf : ContinuousOn f F)
    (hne : ∀ x ∈ F, f x ≠ 0) :
    HasLogOn (range (upperArc φ)) f ∧ HasLogOn (range (lowerArc φ)) f := by
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm0 : m ≠ 0 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  have hm1 : m ≠ 1 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  constructor
  · refine (hasLogOn_diff_point φ hf hne (x := lowerArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * t) = Circle.exp (-(Real.pi * m)) :=
      φ.injective (Subtype.ext h)
    rcases semicircle_inter h' with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hm0 h2
    · exact hm1 h2
  · refine (hasLogOn_diff_point φ hf hne (x := upperArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * m) = Circle.exp (-(Real.pi * t)) :=
      (φ.injective (Subtype.ext h)).symm
    rcases semicircle_inter h' with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact hm0 h2
    · exact hm1 h2

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 292
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem exists_semicircle (w : Circle) :
    ∃ t : unitInterval, w = Circle.exp (Real.pi * t) ∨ w = Circle.exp (-(Real.pi * t)) := by
  have hpi := Real.pi_pos
  have hdiv : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ Real.pi → θ / Real.pi ∈ unitInterval := fun h0 h1 =>
    ⟨div_nonneg h0 hpi.le, (div_le_one hpi).mpr h1⟩
  rcases le_total 0 (arg (w : ℂ)) with h | h
  · refine ⟨⟨_, hdiv h (arg_le_pi _)⟩, Or.inl ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', Circle.exp_arg]
  · refine ⟨⟨_, hdiv (neg_nonneg.mpr h) (by linarith [neg_pi_lt_arg (w : ℂ)])⟩, Or.inr ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', neg_neg, Circle.exp_arg]

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 350
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem range_upper_union_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∪ range (lowerArc φ) = F := by
  ext x
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact (φ _).2
  · intro hx
    obtain ⟨t, ht | ht⟩ := exists_semicircle (φ.symm ⟨x, hx⟩)
    · refine Or.inl ⟨t, ?_⟩
      change (φ (Circle.exp (Real.pi * t))).1 = x
      rw [← ht]; simp
    · refine Or.inr ⟨t, ?_⟩
      change (φ (Circle.exp (-(Real.pi * t)))).1 = x
      rw [← ht]; simp

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 434
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

private theorem div_sub_ne_zero {K : Set ℂ} {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K) :
    ∀ z ∈ K, (z - a) / (z - b) ≠ 0 := by
  intro z hz
  refine div_ne_zero (fun h => ha ?_) (fun h => hb ?_)
  · rwa [sub_eq_zero.mp h] at hz
  · rwa [sub_eq_zero.mp h] at hz

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 479
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem component_eq_or_eq (φ : Circle ≃ₜ F) {a b c : ℂ} (ha : a ∉ F) (hb : b ∉ F) (hc : c ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c)
    (hbc : connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c) : False := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have main : ∀ {a b c : ℂ}, a ∉ F → b ∉ F → c ∉ F →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c →
      connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c →
      Bornology.IsBounded (connectedComponentIn Fᶜ a) →
      Bornology.IsBounded (connectedComponentIn Fᶜ b) → False := by
    intro a b c ha hb hc hab hac hbc hba hbb
    obtain ⟨h1A, h1B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := a) hc)
      (div_sub_ne_zero ha hc)
    obtain ⟨h2A, h2B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := b) hc)
      (div_sub_ne_zero hb hc)
    have hA : IsClosed (range (upperArc φ)) := (isCompact_range (upperArc φ).continuous).isClosed
    have hB : IsClosed (range (lowerArc φ)) := (isCompact_range (lowerArc φ).continuous).isClosed
    have hinter := range_upper_inter_lower φ
    have hp : upperArc φ 0 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    have hq : upperArc φ 1 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    obtain ⟨m₁, m₂, hm, hlog⟩ := exists_zpow_mul_zpow_hasLogOn hA hB hp hq hinter h1A h1B h2A h2B
    rw [range_upper_union_lower] at hlog
    rcases hm with hm | hm
    · exact hm (exponent_eq_zero hF hb hc ha hba hab hac hlog)
    · refine hm (exponent_eq_zero (m₂ := m₁) hF ha hc hb hbb hab.symm hbc ?_)
      exact hlog.congr fun z _ => mul_comm _ _
  rcases component_bounded_or hcomp ha hb hab with h1 | h1
  · rcases component_bounded_or hcomp hb hc hbc with h2 | h2
    · exact main ha hb hc hab hac hbc h1 h2
    · exact main ha hc hb hac hab hbc.symm h1 h2
  · rcases component_bounded_or hcomp ha hc hac with h2 | h2
    · exact main ha hb hc hab hac hbc h2 h1
    · exact main hb hc ha hbc hab.symm hac.symm h1 h2

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 58
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem hasLogOn_sub_sphere {p q : ℂ} {ρ : ℝ} (hpq : ρ < ‖p - q‖) (hρ : 0 < ρ) :
    HasLogOn (sphere p ρ) fun z => z - q := by
  have hne : p - q ≠ 0 := norm_pos_iff.mp (hρ.trans hpq)
  have h : HasLogOn (sphere p ρ) fun z => (z - q) / (p - q) := by
    refine hasLogOn_of_slitPlane (by fun_prop) fun z hz => ?_
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 : (z - q) / (p - q) = 1 + (z - p) / (p - q) := by field_simp; ring
    rw [h1]
    have h2 : ‖(z - p) / (p - q)‖ < 1 := by
      rw [norm_div, hz, div_lt_one (hρ.trans hpq)]
      exact hpq
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have h3 := abs_lt.mp ((abs_re_le_norm _).trans_lt h2)
    simp only [add_re, one_re]
    linarith [h3.1]
  refine (h.mul (hasLogOn_const hne)).congr fun z _ => ?_
  field_simp

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 45
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem hasLogOn_compl_range (α : C(unitInterval, ℂ)) :
    HasLogOn (range α)ᶜ fun z => (z - α 1) / (z - α 0) := by
  have hne : ∀ t, ∀ z ∈ (range α)ᶜ, z - α t ≠ 0 := fun t z hz h =>
    hz ⟨t, (sub_eq_zero.mp h).symm⟩
  refine hasLogOn_of_homotopy (K := (range α)ᶜ) (fun t z => (z - α t) / (z - α 0)) ?_
    (fun z hz => div_self (hne 0 z hz)) (fun t z hz => div_ne_zero (hne t z hz) (hne 0 z hz))
  apply ContinuousOn.div
  · exact continuous_snd.continuousOn.sub (α.continuous.comp continuous_fst).continuousOn
  · exact continuous_snd.continuousOn.sub continuousOn_const
  · rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hne 0 z hz

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 78
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u

theorem not_isPreconnected_compl_union {α β : C(unitInterval, ℂ)} {p q : ℂ} (hα0 : α 0 = p) (hα1 : α 1 = q)
    (hβ0 : β 0 = p) (hβ1 : β 1 = q) (hpq : p ≠ q) (hinter : range α ∩ range β = {p, q}) :
    ¬ IsPreconnected (range α ∪ range β)ᶜ := by
  classical
  intro hconn
  have hAc : IsClosed (range α) := (isCompact_range α.continuous).isClosed
  have hBc : IsClosed (range β) := (isCompact_range β.continuous).isClosed
  obtain ⟨gA, hgA, hfA⟩ := hasLogOn_compl_range α
  obtain ⟨gB, hgB, hfB⟩ := hasLogOn_compl_range β
  simp only [hα0, hα1] at hfA
  simp only [hβ0, hβ1] at hfB
  have hbdd : Bornology.IsBounded (range α ∪ range β) :=
    (isCompact_range α.continuous).isBounded.union (isCompact_range β.continuous).isBounded
  obtain ⟨z₀, hz₀⟩ : ((range α ∪ range β)ᶜ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp] at hbdd
    exact NormedSpace.unbounded_univ ℝ ℂ hbdd
  have hsplit : ∀ {z}, z ∈ (range α ∪ range β)ᶜ → z ∈ (range α)ᶜ ∧ z ∈ (range β)ᶜ := fun hz =>
    ⟨fun h => hz (Or.inl h), fun h => hz (Or.inr h)⟩
  have hratio : ∀ z ∈ (range α ∪ range β)ᶜ, exp (gA z) = exp (gB z) := fun z hz => by
    rw [← hfA z (hsplit hz).1, ← hfB z (hsplit hz).2]
  set c := gA z₀ - gB z₀ with hc
  have hexpc : exp c = 1 := by
    rw [hc, exp_sub, hratio z₀ hz₀, div_self (exp_ne_zero _)]
  have hUo : IsOpen (range α ∪ range β)ᶜ := (hAc.union hBc).isOpen_compl
  have hdiff : ∀ z ∈ (range α ∪ range β)ᶜ, gA z = gB z + c := by
    intro z hz
    have hcontA : ContinuousOn gA (range α ∪ range β)ᶜ := hgA.mono fun w hw => (hsplit hw).1
    have hcontB : ContinuousOn gB (range α ∪ range β)ᶜ := hgB.mono fun w hw => (hsplit hw).2
    have h := eq_of_exp_eq_one (g := fun w => gA w - gB w) hconn (hcontA.sub hcontB)
      (fun w hw => by simp only [exp_sub, hratio w hw]; exact div_self (exp_ne_zero _)) hz hz₀
    rw [hc]
    linear_combination h
  let L : ℂ → ℂ := fun z => if z ∈ range α then gB z + c else gA z
  set ρ := ‖p - q‖ / 2 with hρdef
  have hpqpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hρ : 0 < ρ := by positivity
  have hρlt : ρ < ‖p - q‖ := by rw [hρdef]; linarith
  have hnotp : ∀ z ∈ sphere p ρ, z ≠ p := fun z hz h => by
    rw [mem_sphere, h, dist_self] at hz
    exact hρ.ne hz
  have hnotq : ∀ z ∈ sphere p ρ, z ≠ q := fun z hz h => by
    rw [mem_sphere, h, dist_eq_norm, norm_sub_rev] at hz
    exact hρlt.ne hz.symm
  have hLA : ∀ z ∈ (range α)ᶜ, L =ᶠ[𝓝 z] gA := fun z hz => by
    filter_upwards [hAc.isOpen_compl.mem_nhds hz] with w hw
    have hw' : w ∉ range α := hw
    simp only [L, hw', ite_false]
  have hLB : ∀ z ∈ (range β)ᶜ, L =ᶠ[𝓝 z] fun w => gB w + c := fun z hz => by
    filter_upwards [hBc.isOpen_compl.mem_nhds hz] with w hw
    by_cases h : w ∈ range α
    · simp only [L, h, ite_true]
    · simp only [L, h, ite_false]
      exact hdiff w fun h' => h'.elim h hw
  have hnotB : ∀ z ∈ sphere p ρ, z ∈ range α → z ∈ (range β)ᶜ := fun z hz hza hzb => by
    have : z ∈ ({p, q} : Set ℂ) := hinter ▸ ⟨hza, hzb⟩
    rcases this with h | h
    · exact hnotp z hz h
    · exact hnotq z hz h
  have hLcont : ContinuousOn L (sphere p ρ) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hza : z ∈ range α
    · have hzb := hnotB z hz hza
      exact (((hgB.continuousAt (hBc.isOpen_compl.mem_nhds hzb)).add continuousAt_const)).congr
        (hLB z hzb).symm
    · exact (hgA.continuousAt (hAc.isOpen_compl.mem_nhds hza)).congr (hLA z hza).symm
  have hlogr : HasLogOn (sphere p ρ) fun z => (z - q) / (z - p) := by
    refine ⟨L, hLcont, fun z hz => ?_⟩
    by_cases hza : z ∈ range α
    · simp only [L, hza, ite_true]
      rw [exp_add, hexpc, mul_one]
      exact hfB z (hnotB z hz hza)
    · simp only [L, hza, ite_false]
      exact hfA z hza
  have hfinal : HasLogOn (sphere p ρ) fun z => (z - p) ^ (1 : ℤ) := by
    refine ((hasLogOn_sub_sphere hρlt hρ).div hlogr).congr fun z hz => ?_
    have h1 : z - p ≠ 0 := sub_ne_zero.mpr (hnotp z hz)
    have h2 : z - q ≠ 0 := sub_ne_zero.mpr (hnotq z hz)
    field_simp
  exact one_ne_zero (eq_zero_of_hasLogOn_sphere hρ hfinal)

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 519
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem subset_frontier_component (φ : Circle ≃ₜ F) {a b : ℂ} (ha : a ∉ F) (hb : b ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b) :
    F ⊆ frontier (connectedComponentIn Fᶜ a) := by
  intro x hx
  by_contra hxU
  have hF := (isCompact_of_oArc φ).isClosed
  set U := connectedComponentIn Fᶜ a with hUdef
  have hUo : IsOpen U := isOpen_component hF a
  have hsub : frontier U ⊆ F := frontier_component_subset hF a
  have hK : IsCompact (frontier U) := (isCompact_of_oArc φ).of_isClosed_subset isClosed_frontier
      hsub
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hbU : b ∉ U := fun h => hab (connectedComponentIn_eq h)
  have hlog : HasLogOn (frontier U) fun z => (z - a) / (z - b) :=
    (hasLogOn_diff_point φ (div_sub_continuousOn hb) (div_sub_ne_zero ha hb) hx).mono
      fun y hy => ⟨hsub hy, fun h => hxU (h ▸ hy)⟩
  have haK : a ∉ frontier U := fun h => ha (hsub h)
  have hbK : b ∉ frontier U := fun h => hb (hsub h)
  have heq := component_eq_of_hasLogOn hK haK hbK hlog
  have hbC : b ∈ connectedComponentIn (frontier U)ᶜ a := by
    rw [heq]; exact mem_connectedComponentIn hbK
  have hC := isPreconnected_connectedComponentIn (F := (frontier U)ᶜ) (x := a)
  obtain ⟨y, hy1, hy2⟩ := inter_frontier_nonempty_of_isPreconnected hC
    ⟨a, mem_connectedComponentIn haK, haU⟩ ⟨b, hbC, hbU⟩
  exact connectedComponentIn_subset _ _ hy1 hy2

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanPlane.lean line 578
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}

theorem jordan_complex (φ : Circle ≃ₜ F) :
    ∃ A B, IsJordanSplit F A B ∧ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have hnotconn : ¬ IsPreconnected Fᶜ := by
    have h := not_isPreconnected_compl_union (α := upperArc φ) (β := lowerArc φ) rfl rfl
      (lowerArc_zero φ) (lowerArc_one φ) (upperArc_zero_ne_one φ) (range_upper_inter_lower φ)
    rwa [range_upper_union_lower] at h
  -- Two points in different components.
  have hne : ∃ a b, a ∉ F ∧ b ∉ F ∧ connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b := by
    by_contra hcon
    push Not at hcon
    apply hnotconn
    by_cases hemp : (Fᶜ).Nonempty
    · obtain ⟨x, hx⟩ := hemp
      have : Fᶜ = connectedComponentIn Fᶜ x := by
        refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_subset _ _)
        rw [hcon x y hx hy]
        exact mem_connectedComponentIn hy
      rw [this]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      exact isPreconnected_empty
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := hne
  -- Choose `a` in a bounded component.
  obtain ⟨a, b, ha, hb, hab, hbdd⟩ : ∃ a b, a ∉ F ∧ b ∉ F ∧
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b ∧
      Bornology.IsBounded (connectedComponentIn Fᶜ a) := by
    rcases component_bounded_or hcomp ha₀ hb₀ hab₀ with h | h
    · exact ⟨a₀, b₀, ha₀, hb₀, hab₀, h⟩
    · exact ⟨b₀, a₀, hb₀, ha₀, hab₀.symm, h⟩
  have hcover : ∀ c, c ∉ F → c ∈ connectedComponentIn Fᶜ a ∨ c ∈ connectedComponentIn Fᶜ b := by
    intro c hc
    by_contra hcon
    push Not at hcon
    refine component_eq_or_eq φ ha hb hc hab (fun h => hcon.1 ?_) (fun h => hcon.2 ?_)
    · rw [h]; exact mem_connectedComponentIn hc
    · rw [h]; exact mem_connectedComponentIn hc
  have hunion : Fᶜ = connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b := by
    refine Subset.antisymm (fun c hc => hcover c hc) (union_subset ?_ ?_) <;>
      exact connectedComponentIn_subset _ _
  have hdisj : Disjoint (connectedComponentIn Fᶜ a) (connectedComponentIn Fᶜ b) := by
    refine Set.disjoint_left.mpr fun x hxa hxb => hab ?_
    rw [connectedComponentIn_eq hxa, connectedComponentIn_eq hxb]
  refine ⟨_, _, ⟨hab, ?_, ?_, ?_⟩, hbdd, ?_⟩
  · rw [← compl_eq_univ_sdiff]
    exact componentsIn_eq_pair (isOpen_component hF a) (isOpen_component hF b)
      isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn
      ⟨a, mem_connectedComponentIn ha⟩ ⟨b, mem_connectedComponentIn hb⟩ hdisj hunion
  · exact Subset.antisymm (frontier_component_subset hF a) (subset_frontier_component φ ha hb hab)
  · exact Subset.antisymm (frontier_component_subset hF b)
      (subset_frontier_component φ hb ha hab.symm)
  · intro hbddb
    have huniv : (univ : Set ℂ) = F ∪ (connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b) := by
      rw [← hunion, union_compl_self]
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [huniv]
      exact hcomp.isBounded.union (hbdd.union hbddb)
    exact NormedSpace.unbounded_univ ℝ ℂ this



end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean line 40
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
universe u v

theorem hasLogOn_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall c r)) (hne : ∀ z ∈ closedBall c r, f z ≠ 0) :
    HasLogOn (closedBall c r) f := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hmem : ∀ (t : unitInterval), ∀ z ∈ closedBall c r, c + (t : ℝ) • (z - c) ∈ closedBall c r := by
    intro t z hz
    have := (convex_closedBall c r).add_smul_sub_mem hc hz t.2
    exact this
  have h := hasLogOn_of_homotopy (K := closedBall c r)
    (fun t z => f (c + (t : ℝ) • (z - c)) / f c) ?_ (fun z _ => by simp [hne c hc])
    (fun t z hz => div_ne_zero (hne _ (hmem t z hz)) (hne c hc))
  · refine (h.mul (hasLogOn_const (hne c hc))).congr fun z _ => ?_
    simp [hne c hc]
  · refine ContinuousOn.div_const (hf.comp (by fun_prop) ?_) _
    rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hmem t z hz

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean line 58
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
universe u v

theorem component_eq_of_image_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {g : ℂ → ℂ}
    (hg : ContinuousOn g (closedBall c r)) (hinj : InjOn g (closedBall c r)) {a b : ℂ}
    (ha : a ∉ g '' closedBall c r) (hb : b ∉ g '' closedBall c r) :
    connectedComponentIn (g '' closedBall c r)ᶜ a = connectedComponentIn (g '' closedBall c r)ᶜ b :=
        by
  have hcomp : IsCompact (g '' closedBall c r) := (isCompact_closedBall c r).image_of_continuousOn
      hg
  refine component_eq_of_hasLogOn hcomp ha hb ?_
  have hsne : ∀ z ∈ closedBall c r, g z - a ≠ 0 ∧ g z - b ≠ 0 := fun z hz =>
    ⟨fun h => ha ⟨z, hz, sub_eq_zero.mp h⟩, fun h => hb ⟨z, hz, sub_eq_zero.mp h⟩⟩
  refine hasLogOn_image (isCompact_closedBall c r) hg hinj (hasLogOn_closedBall hr ?_ ?_)
  · exact (hg.sub continuousOn_const).div (hg.sub continuousOn_const) fun z hz => (hsne z hz).2
  · exact fun z hz => div_ne_zero (hsne z hz).1 (hsne z hz).2

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/InvarianceOfDomain.lean line 74
noncomputable section
namespace OMA.PlanarSchoenfliesSource
open Set Topology Metric Complex
universe u v

theorem isOpen_image_of_injOn {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : ContinuousOn g U)
    (hinj : InjOn g U) : IsOpen (g '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  have hgB : ContinuousOn g (closedBall p r) := hg.mono hball
  have hiB : InjOn g (closedBall p r) := hinj.mono hball
  have hK : IsCompact (g '' closedBall p r) := (isCompact_closedBall p r).image_of_continuousOn hgB
  -- The image `J` of the circle, as an `O`-arc.
  let c : Circle → ℂ := fun w => p + r * (w : ℂ)
  have hcm : ∀ w, c w ∈ sphere p r := fun w => by
    simp [c, abs_of_pos hr, Circle.norm_coe]
  have hcB : ∀ w, c w ∈ closedBall p r := fun w => sphere_subset_closedBall (hcm w)
  have hcsurj : ∀ z ∈ sphere p r, ∃ w, c w = z := by
    intro z hz
    have hz' : ‖z - p‖ = r := by simpa [dist_eq_norm] using hz
    have hne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hn : ‖(z - p) / r‖ = 1 := by
      rw [norm_div, hz', norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']
    refine ⟨⟨(z - p) / r, mem_sphere_zero_iff_norm.mpr hn⟩, ?_⟩
    change p + r * ((z - p) / r) = z
    field_simp
    ring
  have hccont : Continuous c := by fun_prop
  have hcinj : Function.Injective c := by
    intro x y hxy
    have hne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have : (x : ℂ) = y := mul_left_cancel₀ hne (add_left_cancel hxy)
    exact Circle.ext this
  let γ : Circle → ℂ := fun w => g (c w)
  have hγc : Continuous γ := hgB.comp_continuous hccont hcB
  have hγi : Function.Injective γ := fun x y hxy => hcinj (hiB (hcB x) (hcB y) hxy)
  have hemb := hγc.isClosedEmbedding hγi
  obtain ⟨A, B, ⟨hne, hcomp, hAf, hBf⟩, hAb, hBb⟩ :=
    jordan_complex (F := range γ) hemb.isEmbedding.toHomeomorph
  have hJc : IsClosed (range γ) := hemb.isClosed_range
  have hset : (univ : Set ℂ) \ range γ = (range γ)ᶜ := (compl_eq_univ_sdiff _).symm
  rw [hset] at hcomp
  have hAmem : A ∈ componentsIn (range γ)ᶜ := by rw [hcomp]; simp
  have hBmem : B ∈ componentsIn (range γ)ᶜ := by rw [hcomp]; simp
  obtain ⟨xa, hxa, rfl⟩ := hAmem
  obtain ⟨xb, hxb, rfl⟩ := hBmem
  set A := connectedComponentIn (range γ)ᶜ xa with hAdef
  set B := connectedComponentIn (range γ)ᶜ xb with hBdef
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun y h1 h2 => hne (by
    rw [hAdef, hBdef, connectedComponentIn_eq h1, connectedComponentIn_eq h2])
  have hcover : ∀ y, y ∉ range γ → y ∈ A ∨ y ∈ B := by
    intro y hy
    have h1 : connectedComponentIn (range γ)ᶜ y ∈ ({A, B} : Set (Set ℂ)) :=
      hcomp ▸ mem_image_of_mem _ hy
    rcases h1 with h1 | h1
    · exact Or.inl (h1 ▸ mem_connectedComponentIn hy)
    · exact Or.inr (h1 ▸ mem_connectedComponentIn hy)
  have hJsub : range γ ⊆ g '' closedBall p r := by
    rintro _ ⟨w, rfl⟩
    exact ⟨_, hcB w, rfl⟩
  -- The complement `W` of the image of the closed disc lies in `B`.
  set W := (g '' closedBall p r)ᶜ with hW
  have hWsub : W ⊆ (range γ)ᶜ := compl_subset_compl.mpr hJsub
  have hWpre : IsPreconnected W := by
    by_cases hemp : W.Nonempty
    · obtain ⟨y, hy⟩ := hemp
      have : W = connectedComponentIn W y := by
        refine Subset.antisymm (fun z hz => ?_) (connectedComponentIn_subset _ _)
        rw [hW, component_eq_of_image_closedBall hr.le hgB hiB hy hz]
        exact mem_connectedComponentIn hz
      rw [this]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      exact isPreconnected_empty
  have hWbdd : ¬ Bornology.IsBounded W := fun h => by
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self (g '' closedBall p r)]
      exact hK.isBounded.union h
    exact NormedSpace.unbounded_univ ℝ ℂ this
  have hAo : IsOpen A := isOpen_component hJc xa
  have hBo : IsOpen B := isOpen_component hJc xb
  have hWB : W ⊆ B := by
    have hsub : W ⊆ A ∪ B := fun y hy => hcover y (hWsub hy)
    by_cases hcase : (W ∩ A).Nonempty
    · have := hWpre.subset_left_of_subset_union hAo hBo hdisj hsub hcase
      exact absurd (hAb.subset this) hWbdd
    · have hWne : W.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        exact hWbdd (hemp ▸ Bornology.isBounded_empty)
      obtain ⟨y, hy⟩ := hWne
      refine hWpre.subset_right_of_subset_union hAo hBo hdisj hsub ⟨y, hy, ?_⟩
      exact (hcover y (hWsub hy)).resolve_left fun h => hcase ⟨y, hy, h⟩
  -- The image of the open disc is `A`.
  have hball2 : ∀ z ∈ ball p r, g z ∉ range γ := by
    rintro z hz ⟨w, hw⟩
    have h1 := hiB (hcB w) (ball_subset_closedBall hz) hw
    have h2 := hcm w
    rw [h1, mem_sphere] at h2
    rw [mem_ball] at hz
    exact hz.ne h2
  have hgball : IsPreconnected (g '' ball p r) :=
    (convex_ball p r).isPreconnected.image _ (hgB.mono ball_subset_closedBall)
  have hgsub : g '' ball p r ⊆ A ∪ B := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcover _ (hball2 z hz)
  have hcl : ∀ z ∈ closedBall p r, z ∈ ball p r ∨ z ∈ sphere p r := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hAsub : A ⊆ g '' ball p r := by
    intro y hy
    have hyJ : y ∉ range γ := connectedComponentIn_subset _ _ hy
    have hyW : y ∉ W := fun h => Set.disjoint_left.mp hdisj hy (hWB h)
    obtain ⟨z, hz, rfl⟩ : y ∈ g '' closedBall p r := by simpa [hW] using hyW
    rcases hcl z hz with h | h
    · exact ⟨z, h, rfl⟩
    · obtain ⟨w, rfl⟩ := hcsurj z h
      exact absurd ⟨w, rfl⟩ hyJ
  have hgA : g '' ball p r ⊆ A := by
    have hnA : A.Nonempty := ⟨xa, mem_connectedComponentIn hxa⟩
    obtain ⟨y, hy⟩ := hnA
    obtain ⟨z, hz, rfl⟩ := hAsub hy
    exact hgball.subset_left_of_subset_union hAo hBo hdisj hgsub ⟨_, ⟨z, hz, rfl⟩, hy⟩
  have hAeq : A = g '' ball p r := Subset.antisymm hAsub hgA
  refine Filter.mem_of_superset (hAo.mem_nhds (hgA ⟨p, mem_ball_self hr, rfl⟩)) ?_
  rw [hAeq]
  exact image_mono (ball_subset_closedBall.trans hball)

end OMA.PlanarSchoenfliesSource
end


-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/ArcInPath.lean line 37
namespace OMA.PlanarSchoenfliesSource

open Set Topology


variable {X : Type*} [TopologicalSpace X]

/-- The closed set `T` contains the ends of `[0, 1]`, and `γ` agrees at the two ends of each gap. -/
def IsAdmissible (γ : unitInterval → X) (T : Set unitInterval) : Prop :=
  IsClosed T ∧ (0 : unitInterval) ∈ T ∧ (1 : unitInterval) ∈ T ∧
    ∀ a ∈ T, ∀ b ∈ T, a < b → Ioo a b ∩ T = ∅ → γ a = γ b

/-- The intersection of a chain of admissible sets is admissible. -/
private theorem isAdmissible_sInter [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) {c : Set (Set unitInterval)}
    (hc : ∀ T ∈ c, IsAdmissible γ T) (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    IsAdmissible γ (⋂₀ c) := by
  refine ⟨isClosed_sInter fun T hT => (hc T hT).1, fun T hT => (hc T hT).2.1,
    fun T hT => (hc T hT).2.2.1, fun a ha b hb hab hgap => ?_⟩
  by_contra hne'
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hne'
  have hUn : γ ⁻¹' U ∈ 𝓝[>] a := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hU.mem_nhds haU))
  have hVn : γ ⁻¹' V ∈ 𝓝[<] b := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hV.mem_nhds hbV))
  obtain ⟨a', ha', hUsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hab).mp hUn
  obtain ⟨b', hb', hVsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hab).mp hVn
  -- Choose points `p ≤ q` strictly inside the gap, near `a` and near `b`.
  have ha'' : a < a' := ha'
  have hb'' : b' < b := hb'
  obtain ⟨p, hp⟩ := exists_between (lt_min ha'' hab)
  have hpa' : p < a' := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hpb : p < b := lt_of_lt_of_le hp.2 (min_le_right _ _)
  obtain ⟨q, hq⟩ := exists_between (max_lt hb'' hpb)
  have hqb' : b' < q := lt_of_le_of_lt (le_max_left _ _) hq.1
  have hpq : p < q := lt_of_le_of_lt (le_max_right _ _) hq.1
  -- One member of the chain misses `[p, q]`.
  have hmiss : ∃ T ∈ c, Icc p q ∩ T = ∅ := by
    by_contra hall
    push Not at hall
    have hcomp : IsCompact (Icc p q) := isCompact_Icc
    have hnon := hcomp.inter_iInter_nonempty (fun T : c => T.1) (fun T => (hc T.1 T.2).1) ?_
    · obtain ⟨z, hz1, hz2⟩ := hnon
      have hz : z ∈ ⋂₀ c := mem_sInter.mpr fun T hT => mem_iInter.mp hz2 ⟨T, hT⟩
      have hzgap : z ∈ Ioo a b := ⟨lt_of_lt_of_le hp.1 hz1.1, lt_of_le_of_lt hz1.2 hq.2⟩
      have : z ∈ Ioo a b ∩ ⋂₀ c := ⟨hzgap, hz⟩
      rw [hgap] at this
      exact this
    · intro s
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨T, hT⟩ := hne
        obtain ⟨z, hz⟩ := hall T hT
        exact ⟨z, hz.1, by simp⟩
      | insert T s hTs ih =>
        obtain ⟨z, hz1, hz2⟩ := ih
        by_cases hs : s = ∅
        · subst hs
          obtain ⟨z', hz'⟩ := hall T.1 T.2
          exact ⟨z', hz'.1, by simpa using hz'.2⟩
        · -- The smallest set in `s ∪ {T}` lies in all of them.
          have hmin : ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
            have : ∀ s : Finset c, ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact ⟨T.1, T.2, Subset.rfl, by simp⟩
              | insert W s _ ih =>
                obtain ⟨T', hT', h1, h2⟩ := ih
                rcases hchain.total hT' W.2 with h | h
                · refine ⟨T', hT', h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact h
                  · exact h2 W' hW'
                · refine ⟨W.1, W.2, h.trans h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact Subset.rfl
                  · exact h.trans (h2 W' hW')
            exact this s
          obtain ⟨T', hT', h1, h2⟩ := hmin
          obtain ⟨z', hz'⟩ := hall T' hT'
          refine ⟨z', hz'.1, ?_⟩
          simp only [Finset.set_biInter_insert]
          refine ⟨h1 hz'.2, ?_⟩
          simp only [mem_iInter]
          exact fun W hW => h2 W hW hz'.2
  obtain ⟨T, hT, hmissT⟩ := hmiss
  have haT : a ∈ T := mem_sInter.mp ha T hT
  have hbT : b ∈ T := mem_sInter.mp hb T hT
  have hTc : IsClosed T := (hc T hT).1
  -- The last point of `T` below `p` and the first point of `T` above `q`.
  have hL : IsCompact (T ∩ Iic p) := hTc.isCompact.inter_right isClosed_Iic
  have hR : IsCompact (T ∩ Ici q) := hTc.isCompact.inter_right isClosed_Ici
  obtain ⟨l, hl, hlmax⟩ := hL.exists_isGreatest ⟨a, haT, hp.1.le⟩
  obtain ⟨r, hr, hrmin⟩ := hR.exists_isLeast ⟨b, hbT, hq.2.le⟩
  have hal : a ≤ l := hlmax ⟨haT, hp.1.le⟩
  have hrb : r ≤ b := hrmin ⟨hbT, hq.2.le⟩
  have hlr : l < r := lt_of_le_of_lt hl.2 (lt_of_lt_of_le hpq hr.2)
  have hgapT : Ioo l r ∩ T = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz1, hzT⟩
    rcases le_total z p with h | h
    · exact absurd (hlmax ⟨hzT, h⟩) (not_le.mpr hz1.1)
    · rcases le_total z q with h' | h'
      · have : z ∈ Icc p q ∩ T := ⟨⟨h, h'⟩, hzT⟩
        rw [hmissT] at this
        exact this
      · exact absurd (hrmin ⟨hzT, h'⟩) (not_le.mpr hz1.2)
  have heq := (hc T hT).2.2.2 l hl.1 r hr.1 hlr hgapT
  have hlU : γ l ∈ U := by
    rcases eq_or_lt_of_le hal with h | h
    · rw [← h]; exact haU
    · exact hUsub ⟨h, lt_of_le_of_lt hl.2 hpa'⟩
  have hrV : γ r ∈ V := by
    rcases eq_or_lt_of_le hrb with h | h
    · rw [h]; exact hbV
    · exact hVsub ⟨lt_of_lt_of_le hqb' hr.2, h⟩
  exact Set.disjoint_left.mp hUV hlU (heq ▸ hrV)

/-- There is a minimal admissible set. -/
theorem exists_minimal_admissible [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) :
    ∃ T, Minimal (IsAdmissible γ) T := by
  have hS : IsAdmissible γ (univ : Set unitInterval) :=
    ⟨isClosed_univ, mem_univ _, mem_univ _, fun a _ b _ hab h => by
      obtain ⟨z, hz⟩ := exists_between hab
      have : z ∈ Ioo a b ∩ univ := ⟨hz, mem_univ _⟩
      rw [h] at this
      exact absurd this (notMem_empty z)⟩
  obtain ⟨T, -, hT⟩ := zorn_superset_nonempty {T | IsAdmissible γ T}
    (fun c hc hchain hne => ⟨⋂₀ c, isAdmissible_sInter hγ hc hchain hne,
      fun T hT => sInter_subset_of_mem hT⟩) univ hS
  exact ⟨T, hT⟩

/-- A monotone continuous surjection of `[0, 1]` that is strictly increasing on a given dense-in-
itself order `Z`, and that closes every interval free of `Z`. This is where Cantor's isomorphism
theorem enters. -/
private theorem exists_collapse (Z : Set unitInterval) (hne : Z.Nonempty)
    (hdense : ∀ y ∈ Z, ∀ y' ∈ Z, y < y' → ∃ z ∈ Z, y < z ∧ z < y')
    (hmax : ∀ y ∈ Z, ∃ z ∈ Z, y < z) (hmin : ∀ y ∈ Z, ∃ z ∈ Z, z < y) :
    ∃ c : unitInterval → unitInterval, Monotone c ∧ Continuous c ∧ Dense (c '' Z) ∧ c 0 = 0 ∧ c 1 = 1 ∧
      (∀ y ∈ Z, ∀ y' ∈ Z, y < y' → c y < c y') ∧
      (∀ s t : unitInterval, s < t → Ioc s t ∩ Z = ∅ → c s = c t) := by
  obtain ⟨S, hScount, hSdense⟩ := TopologicalSpace.exists_countable_dense Z
  -- Between two points of `Z` lies a point of `S`.
  have hbetween : ∀ y y' : Z, y < y' → ∃ d ∈ S, y < d ∧ d < y' := by
    intro y y' hyy
    obtain ⟨z, hz, h1, h2⟩ := hdense y.1 y.2 y'.1 y'.2 hyy
    have hopen : IsOpen {w : Z | y < w ∧ w < y'} :=
      isOpen_Ioo.preimage continuous_subtype_val
    obtain ⟨d, hd1, hd2⟩ := hSdense.inter_open_nonempty _ hopen ⟨⟨z, hz⟩, h1, h2⟩
    exact ⟨d, hd2, hd1.1, hd1.2⟩
  let D := S
  have : Countable D := hScount.to_subtype
  have hDne : Nonempty D := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨z, hz, hyz⟩ := hmax y hy
    obtain ⟨d, hd, -⟩ := hbetween ⟨y, hy⟩ ⟨z, hz⟩ hyz
    exact ⟨⟨d, hd⟩⟩
  have : DenselyOrdered D := ⟨fun a b hab => by
    obtain ⟨d, hd, h1, h2⟩ := hbetween a.1 b.1 hab
    exact ⟨⟨d, hd⟩, h1, h2⟩⟩
  have : NoMaxOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmax a.1.1 a.1.2
    obtain ⟨d, hd, h1, -⟩ := hbetween a.1 ⟨z, hz⟩ h
    exact ⟨⟨d, hd⟩, h1⟩⟩
  have : NoMinOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmin a.1.1 a.1.2
    obtain ⟨d, hd, -, h2⟩ := hbetween ⟨z, hz⟩ a.1 h
    exact ⟨⟨d, hd⟩, h2⟩⟩
  let E := Ioo (0 : ℚ) 1
  have : Countable E := Subtype.countable
  have hEne : Nonempty E := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : DenselyOrdered E := ⟨fun a b hab => by
    obtain ⟨q, h1, h2⟩ := exists_between (show (a : ℚ) < b from hab)
    exact ⟨⟨q, a.2.1.trans h1, h2.trans b.2.2⟩, h1, h2⟩⟩
  have : NoMaxOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.2
    exact ⟨⟨q, a.2.1.trans h1, h2⟩, h1⟩⟩
  have : NoMinOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.1
    exact ⟨⟨q, h1, h2.trans a.2.2⟩, h2⟩⟩
  obtain ⟨e⟩ : Nonempty (D ≃o E) := Order.iso_of_countable_dense D E
  -- The real value attached to a point of `D`.
  let v : D → ℝ := fun d => ((e d : ℚ) : ℝ)
  have hv0 : ∀ d, 0 ≤ v d := fun d => by
    have := (e d).2.1
    simp only [v]
    exact_mod_cast this.le
  have hv1 : ∀ d, v d ≤ 1 := fun d => by
    have := (e d).2.2
    simp only [v]
    exact_mod_cast this.le
  have hvmono : ∀ {a b : D}, a ≤ b → v a ≤ v b := fun {a b} h => by
    have : (e a : ℚ) ≤ e b := e.monotone h
    simp only [v]
    exact_mod_cast this
  have hvstrict : ∀ {a b : D}, a < b → v a < v b := fun {a b} h => by
    have : (e a : ℚ) < e b := e.strictMono h
    simp only [v]
    exact_mod_cast this
  let W : unitInterval → Set ℝ := fun t => insert 0 (v '' {d : D | ((d : Z) : unitInterval) ≤ t})
  have hWbdd : ∀ t, BddAbove (W t) := fun t => ⟨1, by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d⟩
  have hWne : ∀ t, (W t).Nonempty := fun t => ⟨0, mem_insert _ _⟩
  let r : unitInterval → ℝ := fun t => sSup (W t)
  have hr0 : ∀ t, 0 ≤ r t := fun t => le_csSup (hWbdd t) (mem_insert _ _)
  have hr1 : ∀ t, r t ≤ 1 := fun t => csSup_le (hWne t) (by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d)
  let c : unitInterval → unitInterval := fun t => ⟨r t, hr0 t, hr1 t⟩
  have hcmono : Monotone c := by
    intro s t hst
    refine csSup_le_csSup (hWbdd t) (hWne s) ?_
    rintro x (rfl | ⟨d, hd, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨d, le_trans hd hst, rfl⟩
  have hcD : ∀ d : D, r ((d : Z) : unitInterval) = v d := by
    intro d
    refine le_antisymm (csSup_le (hWne _) ?_) (le_csSup (hWbdd _)
        (mem_insert_of_mem _ ⟨d, le_refl ((d : Z) : unitInterval), rfl⟩))
    rintro x (rfl | ⟨d', hd', rfl⟩)
    · exact hv0 d
    · exact hvmono hd'
  have hdenseimg : Dense (c '' Z) := by
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt a.2.1 h1
    have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le h2 b.2.2
    have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
    have hq1' : q < (1 : ℚ) := by exact_mod_cast hq1
    let d : D := e.symm ⟨q, hq0', hq1'⟩
    have hdv : v d = q := by simp [v, d]
    refine ⟨c ((d : Z) : unitInterval), ⟨_, (d : Z).2, rfl⟩, ?_, ?_⟩
    · change (a : ℝ) < r _
      rw [hcD, hdv]
      exact h1
    · change r _ < (b : ℝ)
      rw [hcD, hdv]
      exact h2
  have hcc : Continuous c := hcmono.continuous_of_denseRange
    (hdenseimg.mono (image_subset_range c Z))
  have hsurj : Function.Surjective c := by
    have hcl : IsClosed (range c) := (isCompact_range hcc).isClosed
    have : range c = univ :=
      (hdenseimg.mono (image_subset_range c Z)).closure_eq ▸ hcl.closure_eq.symm
    exact range_eq_univ.mp this
  refine ⟨c, hcmono, hcc, hdenseimg, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hsurj 0
    have h := hcmono (unitInterval.nonneg' (t := t))
    rw [ht] at h
    exact le_antisymm h unitInterval.nonneg'
  · obtain ⟨t, ht⟩ := hsurj 1
    have h := hcmono (unitInterval.le_one' (t := t))
    rw [ht] at h
    exact le_antisymm unitInterval.le_one' h
  · intro y hy y' hy' hyy
    obtain ⟨d₁, hd₁, h1, h2⟩ := hbetween ⟨y, hy⟩ ⟨y', hy'⟩ hyy
    obtain ⟨d₂, hd₂, h3, h4⟩ := hbetween d₁ ⟨y', hy'⟩ h2
    have h5 : c y ≤ c (d₁ : unitInterval) := hcmono (le_of_lt h1)
    have h6 : c (d₂ : unitInterval) ≤ c y' := hcmono (le_of_lt h4)
    have h7 : c (d₁ : unitInterval) < c (d₂ : unitInterval) := by
      change r _ < r _
      rw [hcD ⟨d₁, hd₁⟩, hcD ⟨d₂, hd₂⟩]
      exact hvstrict h3
    exact lt_of_le_of_lt h5 (lt_of_lt_of_le h7 h6)
  · intro s t hst hgap
    refine Subtype.ext ?_
    change sSup (W s) = sSup (W t)
    have : W s = W t := by
      refine congrArg (insert 0) (congrArg _ ?_)
      ext d
      constructor
      · exact fun h => le_trans h hst.le
      · intro h
        by_contra hd
        have hm : ((d : Z) : unitInterval) ∈ Ioc s t ∩ Z := ⟨⟨not_le.mp hd, h⟩, (d : Z).2⟩
        rw [hgap] at hm
        exact hm
    rw [this]

section Minimal

variable [T2Space X] {γ : unitInterval → X} {T : Set unitInterval}

omit [TopologicalSpace X] [T2Space X] in
/-- In a minimal admissible set, equal values of `γ` leave no point of the set between them. -/
private theorem Ioo_inter_eq_empty (hT : Minimal (IsAdmissible γ) T) {s t : unitInterval} (hs : s ∈ T)
    (ht : t ∈ T) (_hst : s < t) (heq : γ s = γ t) : Ioo s t ∩ T = ∅ := by
  have hadm : IsAdmissible γ (T \ Ioo s t) := by
    refine ⟨hT.1.1.sdiff isOpen_Ioo, ⟨hT.1.2.1, fun h =>
        absurd h.1 (unitInterval.nonneg' (t := s)).not_gt⟩,
      ⟨hT.1.2.2.1, fun h => absurd h.2 (unitInterval.le_one' (t := t)).not_gt⟩, ?_⟩
    rintro a ⟨haT, ha⟩ b ⟨hbT, hb⟩ hab hgap
    by_cases hempty : Ioo a b ∩ T = ∅
    · exact hT.1.2.2.2 a haT b hbT hab hempty
    obtain ⟨z, hz, hzT⟩ := nonempty_iff_ne_empty.mpr hempty
    have hzin : z ∈ Ioo s t := by
      by_contra hn
      have : z ∈ Ioo a b ∩ (T \ Ioo s t) := ⟨hz, hzT, hn⟩
      rw [hgap] at this
      exact this
    have has : a ≤ s := by
      by_contra hc
      exact ha ⟨not_le.mp hc, hz.1.trans hzin.2⟩
    have htb : t ≤ b := by
      by_contra hc
      exact hb ⟨hzin.1.trans hz.2, not_le.mp hc⟩
    have hab' : a = s := by
      by_contra hne
      have : s ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨lt_of_le_of_ne has hne, hzin.1.trans hz.2⟩, hs, fun h => lt_irrefl _ h.1⟩
      rw [hgap] at this
      exact this
    have hbb : b = t := by
      by_contra hne
      have : t ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨hz.1.trans hzin.2, lt_of_le_of_ne htb (Ne.symm hne)⟩, ht, fun h => lt_irrefl _ h.2⟩
      rw [hgap] at this
      exact this
    rw [hab', hbb]
    exact heq
  have hsub : T ⊆ T \ Ioo s t := hT.2 hadm sdiff_subset
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hzT⟩
  exact (hsub hzT).2 hz

/-- `t` is the right end of a gap of `T`. -/
private def IsRightEnd (T : Set unitInterval) (t : unitInterval) : Prop := ∃ a ∈ T, a < t ∧ Ioo a t ∩ T = ∅

/-- Between two points of `T` with different values lies a point of `T` that is no right end, with
a third value. -/
private theorem exists_between_of_ne (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ T, s < z ∧ z < t ∧ ¬ IsRightEnd T z ∧ γ z ≠ γ s ∧ γ z ≠ γ t := by
  have hTc := hT.1.1
  have hA : IsCompact (T ∩ Icc s t ∩ γ ⁻¹' {γ s}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨s, ⟨hs, le_rfl, hst.le⟩, rfl⟩
  have hB : IsCompact (T ∩ Icc a t ∩ γ ⁻¹' {γ t}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨t, ⟨ht, ha.1.2.2, le_rfl⟩, rfl⟩
  have hγa : γ a = γ s := ha.2
  have hγb : γ b = γ t := hb.2
  have hab : a < b := lt_of_le_of_ne hb.1.2.1 fun h => hne (by rw [← hγa, h, hγb])
  have hgapne : Ioo a b ∩ T ≠ ∅ := fun h => hne
      (by rw [← hγa, ← hγb]; exact hT.1.2.2.2 a ha.1.1 b hb.1.1 hab h)
  obtain ⟨p, hp, hpT⟩ := nonempty_iff_ne_empty.mpr hgapne
  have hsa : s ≤ a := ha.1.2.1
  have hbt : b ≤ t := hb.1.2.2
  have hps : γ p ≠ γ s := fun h =>
    absurd (hamax ⟨⟨hpT, hsa.trans hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.1)
  have hpt : γ p ≠ γ t := fun h =>
    absurd (hbmin ⟨⟨hpT, hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.2)
  by_cases hre : IsRightEnd T p
  · obtain ⟨q, hqT, hqp, hgap⟩ := hre
    have hγq : γ q = γ p := hT.1.2.2.2 q hqT p hpT hqp hgap
    have haq : a ≤ q := by
      by_contra hc
      have : a ∈ Ioo q p ∩ T := ⟨⟨not_le.mp hc, hp.1⟩, ha.1.1⟩
      rw [hgap] at this
      exact this
    have haq' : a < q := lt_of_le_of_ne haq fun h => hps (by rw [← hγq, ← h, hγa])
    refine ⟨q, hqT, lt_of_le_of_lt hsa haq', hqp.trans (hp.2.trans_le hbt), ?_, hγq ▸ hps, hγq ▸
        hpt⟩
    rintro ⟨q', hq'T, hq'q, hgap'⟩
    have hγq' : γ q' = γ q := hT.1.2.2.2 q' hq'T q hqT hq'q hgap'
    have := Ioo_inter_eq_empty hT hq'T hpT (hq'q.trans hqp) (hγq'.trans hγq)
    have hm : q ∈ Ioo q' p ∩ T := ⟨⟨hq'q, hqp⟩, hqT⟩
    rw [this] at hm
    exact hm
  · exact ⟨p, hpT, lt_of_le_of_lt hsa hp.1, hp.2.trans_le hbt, hre, hps, hpt⟩

/-- The points of `T` that survive the collapse. -/
private def coreSet (T : Set unitInterval) (γ : unitInterval → X) : Set unitInterval :=
  {t | t ∈ T ∧ ¬ IsRightEnd T t ∧ γ t ≠ γ 0 ∧ γ t ≠ γ 1}

private theorem exists_core_between (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    (h01 : γ 0 ≠ γ 1) {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ coreSet T γ, s < z ∧ z < t ∧ γ z ≠ γ s := by
  have hTc := hT.1.1
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have hA : IsCompact (T ∩ γ ⁻¹' {γ 0}) := hTc.isCompact.inter_right
      (isClosed_singleton.preimage hγ)
  have hB : IsCompact (T ∩ γ ⁻¹' {γ 1}) := hTc.isCompact.inter_right
      (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨0, h0T, rfl⟩
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨1, h1T, rfl⟩
  have hγa : γ a = γ 0 := ha.2
  have hγb : γ b = γ 1 := hb.2
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hend0 : ∀ z ∈ T, z < a → z = 0 := by
    intro z hz hza
    by_contra h0
    have hzpos : 0 < z := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0)
    have := Ioo_inter_eq_empty hT h0T ha.1 (hzpos.trans hza) hγa.symm
    have hm : z ∈ Ioo 0 a ∩ T := ⟨⟨hzpos, hza⟩, hz⟩
    rw [this] at hm
    exact hm
  have hend1 : ∀ z ∈ T, b < z → z = 1 := by
    intro z hz hbz
    by_contra h1
    have hzlt : z < 1 := lt_of_le_of_ne unitInterval.le_one' h1
    have := Ioo_inter_eq_empty hT hb.1 h1T (hbz.trans hzlt) hγb
    have hm : z ∈ Ioo b 1 ∩ T := ⟨⟨hbz, hzlt⟩, hz⟩
    rw [this] at hm
    exact hm
  have hab : a < b := by
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · exact absurd (by rw [← hγa, h, hγb]) h01
    · exact absurd (by rw [← hγb, hend0 b hb.1 h]) h01.symm
  have hsb : s < b := by
    by_contra hc
    rw [not_lt] at hc
    have ht1 : t = 1 := hend1 t ht (lt_of_le_of_lt hc hst)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [← h, hγb, ht1])
    · have hs1 := hend1 s hs h
      rw [hs1, ht1] at hst
      exact lt_irrefl _ hst
  have hat : a < t := by
    by_contra hc
    rw [not_lt] at hc
    have hs0 : s = 0 := hend0 s hs (lt_of_lt_of_le hst hc)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [h, hγa, hs0])
    · have ht0 := hend0 t ht h
      rw [ht0, hs0] at hst
      exact lt_irrefl _ hst
  set s₁ := max s a with hs₁
  set t₁ := min t b with ht₁
  have hs₁T : s₁ ∈ T := by
    rcases max_choice s a with h | h <;> rw [hs₁, h]
    · exact hs
    · exact ha.1
  have ht₁T : t₁ ∈ T := by
    rcases min_choice t b with h | h <;> rw [ht₁, h]
    · exact ht
    · exact hb.1
  have hst₁ : s₁ < t₁ := max_lt (lt_min hst hsb) (lt_min hat hab)
  have hne₁ : γ s₁ ≠ γ t₁ := by
    intro h
    rcases max_choice s a with h1 | h1 <;> rcases min_choice t b with h2 | h2 <;>
      rw [hs₁, ht₁, h1, h2] at h
    · exact hne h
    · exact absurd (hbmin ⟨hs, h.trans hγb⟩) (not_le.mpr hsb)
    · exact absurd (hamax ⟨ht, (h.symm.trans hγa)⟩) (not_le.mpr hat)
    · exact h01 (by rw [← hγa, h, hγb])
  obtain ⟨z, hzT, h1, h2, hre, h3, h4⟩ := exists_between_of_ne hγ hT hs₁T ht₁T hst₁ hne₁
  have hza : a < z := lt_of_le_of_lt (le_max_right _ _) h1
  have hzb : z < b := lt_of_lt_of_le h2 (min_le_right _ _)
  have hz0 : γ z ≠ γ 0 := fun h => absurd (hamax ⟨hzT, h⟩) (not_le.mpr hza)
  have hz1 : γ z ≠ γ 1 := fun h => absurd (hbmin ⟨hzT, h⟩) (not_le.mpr hzb)
  refine ⟨z, ⟨hzT, hre, hz0, hz1⟩, lt_of_le_of_lt (le_max_left _ _) h1,
    lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩
  intro h
  rcases max_choice s a with h' | h'
  · rw [hs₁, h'] at h3
    exact h3 h
  · -- Here `s ≤ a`, and `γ z = γ s` puts `a` strictly between `s` and `z` unless `s = a`.
    rw [hs₁, h'] at h3
    have hsa : s ≤ a := max_eq_right_iff.mp h'
    rcases eq_or_lt_of_le hsa with he | hl
    · exact h3 (by rw [h, he])
    · have := Ioo_inter_eq_empty hT hs hzT (hl.trans hza) h.symm
      have hm : a ∈ Ioo s z ∩ T := ⟨⟨hl, hza⟩, ha.1⟩
      rw [this] at hm
      exact hm

end Minimal

/-- **Arcs in paths.** A path with different ends in a Hausdorff space contains an injective path
with the same ends. -/
theorem exists_arc_of_path [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) (h01 : γ 0 ≠ γ 1) :
    ∃ e : unitInterval → X, Continuous e ∧ Function.Injective e ∧ e 0 = γ 0 ∧ e 1 = γ 1 ∧
      range e ⊆ range γ := by
  classical
  obtain ⟨T, hT⟩ := exists_minimal_admissible hγ
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hZsub : coreSet T γ ⊆ T := fun _ h => h.1
  have hcore := fun {s t : unitInterval} => @exists_core_between X _ _ γ T hγ hT h01 s t
  have hdist : ∀ y ∈ coreSet T γ, ∀ y' ∈ coreSet T γ, y < y' → γ y ≠ γ y' := by
    intro y hy y' hy' hyy heq
    exact hy'.2.1 ⟨y, hy.1, hyy, Ioo_inter_eq_empty hT hy.1 hy'.1 hyy heq⟩
  obtain ⟨c, hcm, hcc, hcd, hc0, hc1, hcs, hcgap⟩ := exists_collapse (coreSet T γ)
    (by
      obtain ⟨z, hz, -⟩ := hcore h0T h1T h01lt h01
      exact ⟨z, hz⟩)
    (fun y hy y' hy' hyy => by
      obtain ⟨z, hz, h1, h2, -⟩ := hcore hy.1 hy'.1 hyy (hdist y hy y' hy' hyy)
      exact ⟨z, hz, h1, h2⟩)
    (fun y hy => by
      have hy1 : y < 1 := lt_of_le_of_ne unitInterval.le_one' fun h => hy.2.2.2 (by rw [h])
      obtain ⟨z, hz, h1, -⟩ := hcore hy.1 h1T hy1 hy.2.2.2
      exact ⟨z, hz, h1⟩)
    (fun y hy => by
      have hy0 : 0 < y := lt_of_le_of_ne unitInterval.nonneg' fun h => hy.2.2.1 (by rw [← h])
      obtain ⟨z, hz, -, h2, -⟩ := hcore h0T hy.1 hy0 (Ne.symm hy.2.2.1)
      exact ⟨z, hz, h2⟩)
  have hTcl : IsClosed T := hT.1.1
  have hcT : c '' T = univ := by
    have h1 : IsClosed (c '' T) := (hTcl.isCompact.image hcc).isClosed
    have h2 : closure (c '' coreSet T γ) ⊆ c '' T :=
      h1.closure_subset_iff.mpr (image_mono hZsub)
    rw [hcd.closure_eq] at h2
    exact univ_subset_iff.mp h2
  -- Equal images under `c` force equal values of `γ`.
  have hlt : ∀ s ∈ T, ∀ t ∈ T, s < t → γ s ≠ γ t → c s < c t := by
    intro s hs t ht hst hne
    obtain ⟨z, hz, h1, h2, h3⟩ := hcore hs ht hst hne
    obtain ⟨z', hz', h4, h5, -⟩ := hcore hs hz.1 h1 (Ne.symm h3)
    exact lt_of_le_of_lt (hcm h4.le) (lt_of_lt_of_le (hcs z' hz' z hz h5) (hcm h2.le))
  have hfib : ∀ s ∈ T, ∀ t ∈ T, c s = c t → γ s = γ t := by
    intro s hs t ht h
    rcases lt_trichotomy s t with hst | rfl | hst
    · by_contra hne
      exact absurd h (hlt s hs t ht hst hne).ne
    · rfl
    · by_contra hne
      exact absurd h (hlt t ht s hs hst (Ne.symm hne)).ne'
  let cT : T → unitInterval := fun t => c t
  have hcTc : Continuous cT := hcc.comp continuous_subtype_val
  have hcTs : Function.Surjective cT := fun r => by
    have : r ∈ c '' T := hcT ▸ mem_univ r
    obtain ⟨t, ht, rfl⟩ := this
    exact ⟨⟨t, ht⟩, rfl⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTcl.isCompact
  have hq : IsQuotientMap cT := hcTc.isClosedMap.isQuotientMap hcTc hcTs
  let e : unitInterval → X := fun r => γ (Classical.choose (hcTs r)).1
  have hee : ∀ t : T, e (cT t) = γ t := fun t =>
    hfib _ (Classical.choose (hcTs (cT t))).2 _ t.2 (Classical.choose_spec (hcTs (cT t)))
  have hecont : Continuous e := by
    rw [hq.continuous_iff]
    have : e ∘ cT = fun t : T => γ t := funext hee
    rw [this]
    exact hγ.comp continuous_subtype_val
  refine ⟨e, hecont, ?_, ?_, ?_, ?_⟩
  · intro r r' h
    obtain ⟨s, rfl⟩ := hcTs r
    obtain ⟨t, rfl⟩ := hcTs r'
    rw [hee, hee] at h
    have key : ∀ s t : unitInterval, s ∈ T → t ∈ T → s < t → γ s = γ t → c s = c t := by
      intro s t hs ht hst heq
      refine hcgap s t hst ?_
      have hgap := Ioo_inter_eq_empty hT hs ht hst heq
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz1, hz2⟩
      rcases eq_or_lt_of_le hz1.2 with he | hl
      · exact (he ▸ hz2).2.1 ⟨s, hs, hst, hgap⟩
      · have : z ∈ Ioo s t ∩ T := ⟨⟨hz1.1, hl⟩, hz2.1⟩
        rw [hgap] at this
        exact this
    rcases lt_trichotomy s.1 t.1 with hst | hst | hst
    · exact key _ _ s.2 t.2 hst h
    · exact congrArg cT (Subtype.ext hst)
    · exact (key _ _ t.2 s.2 hst h.symm).symm
  · have := hee ⟨0, h0T⟩
    simpa [cT, hc0] using this
  · have := hee ⟨1, h1T⟩
    simpa [cT, hc1] using this
  · rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Crossing.lean line 34
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric Complex

universe u

/-- Two logarithms on closed sets with a preconnected intersection differ by a constant there, so
they paste to a logarithm on the union. -/
theorem HasLogOn.union_of_isPreconnected {T : Type u} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) {f : T → ℂ}
    (h₁ : HasLogOn A f) (h₂ : HasLogOn B f) : HasLogOn (A ∪ B) f := by
  obtain ⟨gA, cA, eA⟩ := h₁
  obtain ⟨gB, cB, eB⟩ := h₂
  by_cases hne : (A ∩ B).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let c := gA x₀ - gB x₀
    have hexp : ∀ x ∈ A ∩ B, exp (gA x - gB x) = 1 := fun x hx => by
      rw [exp_sub, ← eA x hx.1, ← eB x hx.2]
      have : exp (gB x) ≠ 0 := exp_ne_zero _
      rw [← eB x hx.2] at this
      exact div_self this
    have hc : exp c = 1 := hexp x₀ hx₀
    refine hasLogOn_union (gA := gA) (gB := fun x => gB x + c) hA hB cA
      (cB.add continuousOn_const) eA (fun x hx => ?_) fun x hx => ?_
    · simp only [exp_add, hc, mul_one]
      exact eB x hx
    · have := eq_of_exp_eq_one (g := fun x => gA x - gB x) hAB
        ((cA.mono inter_subset_left).sub (cB.mono inter_subset_right)) hexp hx hx₀
      simp only [c]
      linear_combination this
  · exact hasLogOn_union hA hB cA cB eA eB fun x hx => absurd ⟨x, hx⟩ hne

/-- **Janiszewski's theorem.** If the compact sets `K₁, K₂` have a preconnected intersection and
neither of them separates `a` from `b`, then their union does not separate `a` from `b`. -/
theorem janiszewski {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hK : IsPreconnected (K₁ ∩ K₂)) {a b : ℂ} (ha : a ∉ K₁ ∪ K₂) (hb : b ∉ K₁ ∪ K₂)
    (hab₁ : b ∈ connectedComponentIn K₁ᶜ a) (hab₂ : b ∈ connectedComponentIn K₂ᶜ a) :
    b ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ a := by
  have l₁ := hasLogOn_div_of_same_component h₁.isClosed (fun h => ha (Or.inl h)) hab₁
  have l₂ := hasLogOn_div_of_same_component h₂.isClosed (fun h => ha (Or.inr h)) hab₂
  have l := (l₁.union_of_isPreconnected h₁.isClosed h₂.isClosed hK (h₂ := l₂)).inv
  have heq := component_eq_of_hasLogOn (h₁.union h₂) ha hb (l.congr fun z _ => by rw [inv_div])
  rw [heq]
  exact mem_connectedComponentIn hb
end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/JordanDomain.lean line 32
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric Complex

/-- The points of an `O`-arc at parameter `θ` from the point at parameter `t`. -/
noncomputable def arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) (t : Circle) (θ : ℝ) : ℂ :=
  (φ (t * Circle.exp θ)).1

theorem continuous_arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) :
    Continuous fun p : Circle × ℝ => arcPoint φ p.1 p.2 := by
  unfold arcPoint
  have : Continuous fun p : Circle × ℝ => p.1 * Circle.exp p.2 := by
    exact continuous_fst.mul (Circle.exp.continuous.comp continuous_snd)
  exact continuous_subtype_val.comp (φ.continuous.comp this)

/-- Every point of the circle is `t * exp θ` with `θ` in `[-η, 2π - η)`. -/
theorem exists_angle_near (t s : Circle) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ Real.pi) :
    ∃ θ : ℝ, -η ≤ θ ∧ θ ≤ 2 * Real.pi - η ∧ s = t * Circle.exp θ := by
  set a := (t⁻¹ * s) with ha
  have hrep : t⁻¹ * s = Circle.exp (Complex.arg (a : ℂ)) := (Circle.exp_arg a).symm
  have hs : s = t * Circle.exp (Complex.arg (a : ℂ)) := by
    rw [← hrep]
    group
  by_cases h : -η ≤ Complex.arg (a : ℂ)
  · refine ⟨Complex.arg (a : ℂ), h, ?_, hs⟩
    linarith [Complex.arg_le_pi (a : ℂ)]
  · rw [not_le] at h
    refine ⟨Complex.arg (a : ℂ) + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg (a : ℂ)],
      by linarith, ?_⟩
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    exact hs

/-- Near parameters give near points of the arc, uniformly. Far parameters give far points. -/
theorem exists_arc_constants {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ρ : ℝ, 0 < η ∧ η < Real.pi ∧ 0 < ρ ∧
      (∀ t θ, |θ| ≤ η → dist (arcPoint φ t θ) (arcPoint φ t 0) < ε) ∧
      (∀ t θ, θ ∈ Icc η (2 * Real.pi - η) → ρ ≤ dist (arcPoint φ t θ) (arcPoint φ t 0)) := by
  have hunif : UniformContinuous fun s : Circle => (φ s).1 :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp φ.continuous)
  obtain ⟨η₀, hη₀, hη⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  set η := min (η₀ / 2) 1 with hηdef
  have hηpos : 0 < η := lt_min (by positivity) one_pos
  have hηpi : η < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi])
  have hηle : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcomp : IsCompact ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)) :=
    isCompact_univ.prod isCompact_Icc
  have hne : ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)).Nonempty :=
    ⟨(1, η), mem_univ _, by constructor <;> linarith [Real.two_le_pi]⟩
  let G : Circle × ℝ → ℝ := fun p => dist (arcPoint φ p.1 p.2) (arcPoint φ p.1 0)
  have hG : Continuous G := by
    have h1 := continuous_arcPoint φ
    have h2 : Continuous fun p : Circle × ℝ => arcPoint φ p.1 0 :=
      h1.comp (continuous_fst.prodMk continuous_const)
    exact h1.dist h2
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hG.continuousOn
  have hpos : 0 < G p := by
    rw [dist_pos]
    intro heq
    have hinj := φ.injective (Subtype.ext heq)
    have h1 : Circle.exp p.2 = 1 := by
      have : p.1 * Circle.exp p.2 = p.1 * Circle.exp 0 := hinj
      simpa using this
    have hθ := hp.2
    have h2 : Circle.exp p.2 = Circle.exp 0 := by simpa using h1
    rw [Circle.exp_eq_exp] at h2
    obtain ⟨m, hm⟩ := h2
    have hle : ((m : ℝ)) * (2 * Real.pi) = p.2 := by linarith
    have hm0 : (0 : ℝ) < m := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.1, Real.pi_pos]
    have hm1 : (m : ℝ) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.2, Real.pi_pos]
    have h3 : 0 < m := by exact_mod_cast hm0
    have h4 : m < 1 := by exact_mod_cast hm1
    omega
  refine ⟨η, G p, hηpos, hηpi, hpos, fun t θ hθ => ?_, fun t θ hθ => ?_⟩
  · refine hη ?_
    have : dist (t * Circle.exp θ) (t * Circle.exp 0) ≤ |θ| := by
      rw [Circle.exp_zero, mul_one]
      change dist ((t * Circle.exp θ : Circle) : ℂ) (t : ℂ) ≤ |θ|
      have h1 : ((t * Circle.exp θ : Circle) : ℂ) - (t : ℂ) = t * (exp (I * θ) - 1) := by
        rw [Circle.coe_mul, Circle.coe_exp]
        ring_nf
      rw [dist_eq_norm, h1, norm_mul, Circle.norm_coe, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    exact lt_of_le_of_lt this (lt_of_le_of_lt hθ hηle)
  · exact isMinOn_iff.mp hmin (t, θ) ⟨mem_univ t, hθ⟩

/-- **Uniform local connectivity.** Nearby points in one component of the complement of an `O`-arc
are joined in the complement by a small connected set. -/
theorem exists_small_connector {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, x ∉ F → y ∉ F → y ∈ connectedComponentIn Fᶜ x → dist x y < δ →
      ∃ C : Set ℂ, IsPathConnected C ∧ C ⊆ Fᶜ ∧ x ∈ C ∧ y ∈ C ∧ C ⊆ ball x ε := by
  obtain ⟨η, ρ, hη, hηπ, hρ, hnear, hfar⟩ := exists_arc_constants φ (half_pos hε)
  refine ⟨min ρ (ε / 2), lt_min hρ (half_pos hε), fun x y hx hy hxy hdist => ?_⟩
  have hδρ : dist x y < ρ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hδε : dist x y < ε / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  by_cases hseg : Disjoint (segment ℝ x y) F
  · refine ⟨segment ℝ x y, (convex_segment x y).isPathConnected ⟨x, left_mem_segment ℝ x y⟩, ?_,
      left_mem_segment ℝ x y, right_mem_segment ℝ x y, ?_⟩
    · exact fun z hz hzF => Set.disjoint_left.mp hseg hz hzF
    · refine (convex_ball x ε).segment_subset (mem_ball_self hε) ?_
      rw [mem_ball']
      linarith
  obtain ⟨u, huseg, huF⟩ := not_disjoint_iff.mp hseg
  have hFc : IsCompact F := isCompact_of_oArc φ
  let t : Circle := φ.symm ⟨u, huF⟩
  have hut : arcPoint φ t 0 = u := by
    simp [arcPoint, t]
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  set A := (fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η with hA
  set A' := (fun θ : ℝ => arcPoint φ t θ) '' Icc η (2 * Real.pi - η) with hA'
  have hAc : IsCompact A := isCompact_Icc.image hthetac
  have hA'c : IsCompact A' := isCompact_Icc.image hthetac
  have hcover : F = A ∪ A' := by
    ext z
    constructor
    · intro hz
      obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) η hη.le hηπ.le
      have hzθ : arcPoint φ t θ = z := by
        simp [arcPoint, ← h3]
      by_cases hθ : θ ≤ η
      · exact Or.inl ⟨θ, ⟨h1, hθ⟩, hzθ⟩
      · exact Or.inr ⟨θ, ⟨(not_le.mp hθ).le, h2⟩, hzθ⟩
    · rintro (⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩) <;> exact (φ _).2
  have hAball : A ⊆ ball u (ε / 2) := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t θ (abs_le.mpr hθ)
  have hA'far : ∀ z ∈ A', ρ ≤ dist z u := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [← hut]
    exact hfar t θ hθ
  have hxu : dist x u ≤ dist x y := by
    have h := (convex_closedBall x (dist x y)).segment_subset
      (mem_closedBall_self dist_nonneg) (mem_closedBall'.mpr le_rfl) huseg
    exact mem_closedBall'.mp h
  have hyu : dist y u ≤ dist x y := by
    have h := (convex_closedBall y (dist x y)).segment_subset
      (mem_closedBall.mpr le_rfl) (mem_closedBall_self dist_nonneg) huseg
    exact mem_closedBall'.mp h
  have hsegball : segment ℝ x y ⊆ ball u (dist x y + (min ρ (ε / 2) - dist x y) / 2) := by
    have hgap : 0 < min ρ (ε / 2) - dist x y := by linarith
    refine (convex_ball _ _).segment_subset ?_ ?_ <;> rw [mem_ball] <;> linarith
  have hsegmin : ∀ w ∈ segment ℝ x y, dist w u < min ρ (ε / 2) := by
    intro w hw
    have := mem_ball.mp (hsegball hw)
    linarith
  set E := sphere u (ε / 2) with hE
  have hEc : IsCompact E := isCompact_sphere u _
  set K := A' ∪ E with hK
  have hKc : IsCompact K := hA'c.union hEc
  have hsegK : segment ℝ x y ⊆ Kᶜ := by
    rintro w hw (h | h)
    · linarith [hA'far w h, hsegmin w hw, min_le_left ρ (ε / 2)]
    · have h' : dist w u = ε / 2 := h
      linarith [hsegmin w hw, min_le_right ρ (ε / 2)]
  have hxseg := left_mem_segment ℝ x y
  have hyseg := right_mem_segment ℝ x y
  have hyK : y ∈ connectedComponentIn Kᶜ x :=
    (convex_segment x y).isPreconnected.subset_connectedComponentIn hxseg hsegK hyseg
  obtain ⟨l₂, hl₂c, hl₂⟩ := hasLogOn_div_of_same_component hKc.isClosed (hsegK hxseg) hyK
  obtain ⟨l₁, hl₁c, hl₁⟩ := hasLogOn_div_of_same_component hFc.isClosed hx hxy
  have hA'F : A' ⊆ F := by rw [hcover]; exact subset_union_right
  have hAF : A ⊆ F := by rw [hcover]; exact subset_union_left
  have hA'pre : IsPreconnected A' := isPreconnected_Icc.image _ hthetac.continuousOn
  have hexp : ∀ z ∈ A', exp (l₂ z - l₁ z) = 1 := by
    intro z hz
    have h1 := hl₁ z (hA'F hz)
    have h2 := hl₂ z (Or.inl hz)
    rw [exp_sub, ← h1, ← h2]
    refine div_self ?_
    rw [h1]
    exact exp_ne_zero _
  have hdiff : ContinuousOn (fun z => l₂ z - l₁ z) A' :=
    (hl₂c.mono subset_union_left).sub (hl₁c.mono hA'F)
  have hp : arcPoint φ t η ∈ A' := ⟨η, ⟨le_rfl, by linarith⟩, rfl⟩
  set k := l₂ (arcPoint φ t η) - l₁ (arcPoint φ t η) with hk
  have hkexp : exp k = 1 := hexp _ hp
  have hlogU : HasLogOn (A ∪ K) fun z => (z - y) / (z - x) := by
    refine hasLogOn_union (gA := fun z => l₁ z + k) (gB := l₂) hAc.isClosed hKc.isClosed
      ((hl₁c.mono hAF).add continuousOn_const) hl₂c (fun z hz => ?_) hl₂ ?_
    · rw [exp_add, hkexp, mul_one]
      exact hl₁ z (hAF hz)
    · rintro z ⟨hzA, hzK⟩
      have hzA' : z ∈ A' := by
        rcases hzK with h | h
        · exact h
        · have h' : dist z u = ε / 2 := h
          exact absurd (mem_ball.mp (hAball hzA)) (by linarith)
      have := eq_of_exp_eq_one hA'pre hdiff hexp hzA' hp
      linear_combination -this
  have hUc : IsCompact (A ∪ K) := hAc.union hKc
  have hset : A ∪ K = F ∪ E := by rw [hK, ← union_assoc, ← hcover]
  rw [hset] at hlogU hUc
  have hxU : x ∉ F ∪ E := fun h => h.elim hx fun h' => hsegK hxseg (Or.inr h')
  have hyU : y ∉ F ∪ E := fun h => h.elim hy fun h' => hsegK hyseg (Or.inr h')
  have hcomp := component_eq_of_hasLogOn hUc hxU hyU
    (hlogU.inv.congr fun z _ => by rw [inv_div])
  have hyin : y ∈ connectedComponentIn (F ∪ E)ᶜ x := hcomp ▸ mem_connectedComponentIn hyU
  have hxin : x ∈ connectedComponentIn (F ∪ E)ᶜ x := mem_connectedComponentIn hxU
  refine ⟨connectedComponentIn (F ∪ E)ᶜ x,
    (isOpen_component hUc.isClosed x).isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hxU), ?_, hxin, hyin, ?_⟩
  · exact fun z hz hzF => connectedComponentIn_subset _ _ hz (Or.inl hzF)
  · intro z hz
    have hball : z ∈ ball u (ε / 2) := by
      by_contra hout
      obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball u (ε / 2))
        (isPreconnected_connectedComponentIn (F := (F ∪ E)ᶜ) (x := x))
        ⟨x, hxin, by rw [mem_ball]; linarith⟩ ⟨z, hz, hout⟩
      exact connectedComponentIn_subset _ _ hw1 (Or.inr (frontier_ball_subset_sphere hw2))
    rw [mem_ball] at hball ⊢
    have := dist_triangle z u x
    rw [dist_comm u x] at this
    linarith


/-- A sequence of paths, each starting where the last one ends, that tends to a point `L` joins to
a single path ending at `L`. -/
theorem exists_path_of_tendsto {p : ℕ → unitInterval → ℂ} (hp : ∀ n, Continuous (p n))
    (hlink : ∀ n, p n 1 = p (n + 1) 0) {L : ℂ} {r : ℕ → ℝ}
        (hr : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hclose : ∀ n t, dist (p n t) L ≤ r n) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = p 0 0 ∧ γ 1 = L ∧ ∀ t, t ≠ 1 → ∃ n s, γ t = p n s := by
  classical
  let p' : ℕ → ℝ → ℂ := fun n s => p n (projIcc 0 1 zero_le_one s)
  have hp'c : ∀ n, Continuous (p' n) := fun n => (hp n).comp continuous_projIcc
  have hp'0 : ∀ n, p' n 0 = p n 0 := fun n => by
    simp only [p', projIcc_left]
    rfl
  have hp'1 : ∀ n, p' n 1 = p n 1 := fun n => by
    simp only [p', projIcc_right]
    rfl
  let Γ : ℝ → ℂ := fun s => p' ⌊s⌋₊ (s - ⌊s⌋₊)
  have hstep : ∀ n : ℕ, ContinuousOn Γ (Icc (n : ℝ) (n + 1)) := by
    intro n
    have hc : ContinuousOn (fun s : ℝ => p' n (s - n)) (Icc (n : ℝ) (n + 1)) :=
      ((hp'c n).comp (continuous_id.sub continuous_const)).continuousOn
    refine hc.congr fun s hs => ?_
    rcases eq_or_lt_of_le hs.2 with h | h
    · have hfl : ⌊s⌋₊ = n + 1 := by
        rw [h]
        exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
      simp only [Γ, hfl]
      rw [h]
      push_cast
      rw [show (n : ℝ) + 1 - (n + 1) = 0 by ring, show (n : ℝ) + 1 - n = 1 by ring, hp'0, hp'1,
        hlink]
    · have hfl : ⌊s⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hs.1)).mpr ⟨hs.1, h⟩
      simp only [Γ, hfl]
  have hIic : ∀ N : ℕ, ContinuousOn Γ (Iic (N : ℝ)) := by
    intro N
    induction N with
    | zero =>
      have hc : ContinuousOn Γ (Iic (0 : ℝ)) :=
        (continuousOn_const (c := p 0 0)).congr fun s hs => by
          have hs' : s ≤ 0 := hs
          simp only [Γ, Nat.floor_of_nonpos hs', Nat.cast_zero, sub_zero, p']
          rw [projIcc_of_le_left _ hs']
          rfl
      simpa using hc
    | succ N ih =>
      have heq : Iic ((N + 1 : ℕ) : ℝ) = Iic (N : ℝ) ∪ Icc (N : ℝ) (N + 1) := by
        push_cast
        exact (Iic_union_Icc_eq_Iic (by linarith)).symm
      rw [heq]
      exact ih.union_of_isClosed (hstep N) isClosed_Iic isClosed_Icc
  have hΓ : Continuous Γ := by
    rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨N, hN⟩ := exists_nat_gt s
    exact (hIic N).continuousAt (Iic_mem_nhds hN)
  have hΓclose : ∀ s, dist (Γ s) L ≤ r ⌊s⌋₊ := fun s => hclose _ _
  let γ : unitInterval → ℂ := fun t => if (t : ℝ) < 1 then Γ ((t : ℝ) / (1 - t)) else L
  have hγlt : ∀ t : unitInterval, (t : ℝ) < 1 → γ t = Γ ((t : ℝ) / (1 - t)) := fun t ht => by
    simp only [γ, ht, ite_true]
  have hγ1 : γ 1 = L := by
    simp [γ]
  refine ⟨γ, ?_, ?_, hγ1, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) < 1
    · have hev : ∀ᶠ u : unitInterval in 𝓝 t, γ u = Γ ((u : ℝ) / (1 - u)) := by
        have : IsOpen {u : unitInterval | (u : ℝ) < 1} := isOpen_lt continuous_subtype_val continuous_const
        filter_upwards [this.mem_nhds ht] with u hu using hγlt u hu
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
      have h1 : ContinuousAt (fun u : unitInterval => (u : ℝ) / (1 - u)) t :=
        continuous_subtype_val.continuousAt.div (continuous_const.sub
            continuous_subtype_val).continuousAt
          (by linarith)
      exact hΓ.continuousAt.comp h1
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      subst ht1
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hr).2 ε hε)
      have hNpos : (0 : ℝ) < N + 1 := by positivity
      refine ⟨1 / (N + 1), by positivity, fun u hu => ?_⟩
      rw [hγ1]
      by_cases hu1 : (u : ℝ) < 1
      · rw [hγlt u hu1]
        have hd : 1 - (u : ℝ) < 1 / (N + 1) := by
          have h2 : dist (u : ℝ) 1 < 1 / (N + 1) := hu
          rw [Real.dist_eq, abs_lt] at h2
          linarith [h2.1]
        have hpos : 0 < 1 - (u : ℝ) := by linarith
        have hs : (N : ℝ) ≤ (u : ℝ) / (1 - u) := by
          rw [le_div_iff₀ hpos]
          rw [lt_div_iff₀ hNpos] at hd
          nlinarith
        have hfl : N ≤ ⌊(u : ℝ) / (1 - u)⌋₊ := Nat.le_floor hs
        exact lt_of_le_of_lt (hΓclose _) (hN _ hfl)
      · have hu' : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.mp hu1))
        rw [hu', hγ1, dist_self]
        exact hε
  · rw [hγlt 0 (by simp)]
    simp only [Γ, Icc.coe_zero, zero_div, Nat.floor_zero, Nat.cast_zero, sub_zero, hp'0]
  · intro t ht
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
    exact ⟨_, _, hγlt t ht1⟩

/-- Each point of an `O`-arc is a limit of points of each component of the complement. -/
theorem subset_closure_component {F : Set ℂ} (φ : Circle ≃ₜ F) {x : ℂ} (hx : x ∉ F) :
    F ⊆ closure (connectedComponentIn Fᶜ x) := by
  obtain ⟨A, B, ⟨-, hcomp, hAf, hBf⟩, -, -⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hx' : connectedComponentIn Fᶜ x ∈ componentsIn Fᶜ := mem_image_of_mem _ hx
  rw [hcomp] at hx'
  rcases hx' with h | h
  · rw [h]
    exact hAf.symm.subset.trans frontier_subset_closure
  · rw [mem_singleton_iff.mp h]
    exact hBf.symm.subset.trans frontier_subset_closure

/-- **Accessibility.** Every point of an `O`-arc is the end of a path that otherwise stays in a
given component of the complement. -/
theorem exists_path_to_boundary {F : Set ℂ} (φ : Circle ≃ₜ F) {x p : ℂ} (hx : x ∉ F) (hp : p ∈ F) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = x ∧ γ 1 = p ∧
      ∀ t, t ≠ 1 → γ t ∈ connectedComponentIn Fᶜ x := by
  classical
  set U := connectedComponentIn Fᶜ x with hU
  have hFc := (isCompact_of_oArc φ).isClosed
  have hε : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  choose δ hδ hconn using fun n => exists_small_connector φ (hε n)
  let η : ℕ → ℝ := fun n => min (δ n / 2) ((1 / 2) ^ n)
  have hη : ∀ n, 0 < η n := fun n => lt_min (half_pos (hδ n)) (hε n)
  let e : ℕ → ℝ := fun n => Nat.casesOn n (η 0) fun k => min (η k) (η (k + 1))
  have he : ∀ n, 0 < e n := by
    intro n
    cases n with
    | zero => exact hη 0
    | succ k => exact lt_min (hη k) (hη (k + 1))
  have heη : ∀ n, e n ≤ η n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have heη' : ∀ n, e (n + 1) ≤ η n := fun n => min_le_left _ _
  have hclosure := subset_closure_component φ hx hp
  choose y hyU hyd using fun n => Metric.mem_closure_iff.mp hclosure (e n) (he n)
  have hUeq : ∀ n, connectedComponentIn Fᶜ (y n) = U := fun n =>
      (connectedComponentIn_eq (hyU n)).symm
  have hyF : ∀ n, y n ∉ F := fun n => connectedComponentIn_subset _ _ (hyU n)
  have hdist : ∀ n, dist (y n) (y (n + 1)) < δ n := by
    intro n
    have h1 := hyd n
    have h2 := hyd (n + 1)
    have h3 := dist_triangle_right (y n) (y (n + 1)) p
    have h4 : η n ≤ δ n / 2 := min_le_left _ _
    rw [dist_comm p] at h1 h2
    linarith [heη n, heη' n]
  have hstep : ∀ n, ∃ q : Path (y n) (y (n + 1)), (∀ t, q t ∈ U) ∧ ∀ t, dist (q t) p ≤
      2 * (1 / 2) ^ n := by
    intro n
    obtain ⟨C, hC, hCF, h1, h2, h3⟩ := hconn n (y n) (y (n + 1)) (hyF n) (hyF (n + 1))
      (by rw [hUeq]; exact hyU (n + 1)) (hdist n)
    obtain ⟨q, hq⟩ := hC.joinedIn _ h1 _ h2
    refine ⟨q, fun t => ?_, fun t => ?_⟩
    · rw [← hUeq n]
      exact hC.isConnected.isPreconnected.subset_connectedComponentIn h1 hCF (hq t)
    · have h4 : dist (q t) (y n) < (1 / 2) ^ n := h3 (hq t)
      have h5 := hyd n
      have h6 : η n ≤ (1 / 2) ^ n := min_le_right _ _
      have h7 := dist_triangle (q t) (y n) p
      rw [dist_comm p] at h5
      linarith [heη n]
  choose q hqU hqd using hstep
  have hxy : y 0 ∈ U := hyU 0
  have hUopen : IsOpen U := isOpen_component hFc x
  have hUpath : IsPathConnected U :=
    hUopen.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hx)
  obtain ⟨q₀, hq₀⟩ := hUpath.joinedIn x (mem_connectedComponentIn hx) _ hxy
  obtain ⟨B, hB⟩ := (isCompact_range q₀.continuous).isBounded.subset_closedBall p
  let P : ℕ → unitInterval → ℂ := fun n => Nat.casesOn n q₀ fun k => q k
  let r : ℕ → ℝ := fun n => Nat.casesOn n B fun k => 2 * (1 / 2) ^ k
  have hr : Filter.Tendsto r Filter.atTop (𝓝 0) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 : ℝ)
    rw [mul_zero] at h
    exact h
  have hPc : ∀ n, Continuous (P n) := by
    intro n
    cases n with
    | zero => exact q₀.continuous
    | succ k => exact (q k).continuous
  have hlink : ∀ n, P n 1 = P (n + 1) 0 := by
    intro n
    cases n with
    | zero => exact q₀.target.trans (q 0).source.symm
    | succ k => exact (q k).target.trans (q (k + 1)).source.symm
  have hclose : ∀ n t, dist (P n t) p ≤ r n := by
    intro n t
    cases n with
    | zero => exact mem_closedBall.mp (hB ⟨t, rfl⟩)
    | succ k => exact hqd k t
  obtain ⟨γ, hγc, hγ0, hγ1, hγU⟩ := exists_path_of_tendsto hPc hlink hr hclose
  refine ⟨γ, hγc, hγ0.trans q₀.source, hγ1, fun t ht => ?_⟩
  obtain ⟨n, s, hs⟩ := hγU t ht
  rw [hs]
  cases n with
  | zero => exact hq₀ s
  | succ k => exact hqU k s

/-- **Cross-cuts.** Two different points of an `O`-arc are joined by an arc whose other points lie
in a given component of the complement. -/
theorem exists_crossCut {F : Set ℂ} (φ : Circle ≃ₜ F) {x p q : ℂ} (hx : x ∉ F) (hp : p ∈ F)
    (hq : q ∈ F) (hpq : p ≠ q) :
    ∃ e : unitInterval → ℂ, Continuous e ∧ Function.Injective e ∧ e 0 = p ∧ e 1 = q ∧
      ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ connectedComponentIn Fᶜ x := by
  obtain ⟨γ₁, hc₁, h1₀, h1₁, h1U⟩ := exists_path_to_boundary φ hx hp
  obtain ⟨γ₂, hc₂, h2₀, h2₁, h2U⟩ := exists_path_to_boundary φ hx hq
  let P₁ : Path x p := ⟨⟨γ₁, hc₁⟩, h1₀, h1₁⟩
  let P₂ : Path x q := ⟨⟨γ₂, hc₂⟩, h2₀, h2₁⟩
  let P : Path p q := P₁.symm.trans P₂
  obtain ⟨e, hec, hei, he0, he1, her⟩ := exists_arc_of_path P.continuous
    (by rw [P.source, P.target]; exact hpq)
  rw [P.source] at he0
  rw [P.target] at he1
  refine ⟨e, hec, hei, he0, he1, fun t ht0 ht1 => ?_⟩
  have htmem : e t ∈ range P := her ⟨t, rfl⟩
  have hrange : range P = range P₁.symm ∪ range P₂ := Path.trans_range _ _
  have hne0 : e t ≠ p := fun h => ht0 (hei (h.trans he0.symm))
  have hne1 : e t ≠ q := fun h => ht1 (hei (h.trans he1.symm))
  rw [hrange] at htmem
  rcases htmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hs' : γ₁ (unitInterval.symm s) = e t := hs
    by_cases h : unitInterval.symm s = 1
    · rw [h, h1₁] at hs'
      exact absurd hs'.symm hne0
    · rw [← hs']
      exact h1U _ h
  · have hs' : γ₂ s = e t := hs
    by_cases h : s = 1
    · rw [h, h2₁] at hs'
      exact absurd hs'.symm hne1
    · rw [← hs']
      exact h2U _ h

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/CrossCut.lean line 23
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric

/-- The bounded part of the complement of `F`. -/
def inner (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ Bornology.IsBounded (connectedComponentIn Fᶜ z)}

/-- The unbounded part of the complement of `F`. -/
def outer (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ ¬ Bornology.IsBounded (connectedComponentIn Fᶜ z)}

/-- The facts of the Jordan curve theorem in terms of `inner` and `outer`, gathered for use in this
file. `isJordanParts` proves them for every `O`-arc. -/
structure IsJordanParts (F : Set ℂ) : Prop where
  isOpen_inner : IsOpen (inner F)
  isOpen_outer : IsOpen (outer F)
  isConnected_inner : IsConnected (inner F)
  isConnected_outer : IsConnected (outer F)
  isBounded_inner : Bornology.IsBounded (inner F)
  not_isBounded_outer : ¬ Bornology.IsBounded (outer F)
  disjoint : Disjoint (inner F) (outer F)
  union_eq : inner F ∪ outer F = Fᶜ
  frontier_inner : frontier (inner F) = F
  frontier_outer : frontier (outer F) = F
  isCompact : IsCompact F

/-- The Jordan curve theorem in terms of `inner` and `outer`. -/
theorem isJordanParts {F : Set ℂ} (φ : Circle ≃ₜ F) : IsJordanParts F := by
  obtain ⟨A, B, ⟨hne, hcomp, hAf, hBf⟩, hAb, hBb⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hFc := isCompact_of_oArc φ
  have hAmem : A ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  have hBmem : B ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  obtain ⟨a, ha, rfl⟩ := hAmem
  obtain ⟨b, hb, rfl⟩ := hBmem
  have hsplit : ∀ z, z ∉ F → connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ a ∨
      connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ b := by
    intro z hz
    have : connectedComponentIn Fᶜ z ∈ componentsIn Fᶜ := mem_image_of_mem _ hz
    rw [hcomp] at this
    exact this
  have hinner : inner F = connectedComponentIn Fᶜ a := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact h ▸ mem_connectedComponentIn hz
      · exact absurd (h ▸ hzb) hBb
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hAb⟩
  have houter : outer F = connectedComponentIn Fᶜ b := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact absurd (h ▸ hAb) hzb
      · exact h ▸ mem_connectedComponentIn hz
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hBb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFc⟩
  · rw [hinner]; exact isOpen_component hFc.isClosed a
  · rw [houter]; exact isOpen_component hFc.isClosed b
  · rw [hinner]; exact isConnected_connectedComponentIn_iff.mpr ha
  · rw [houter]; exact isConnected_connectedComponentIn_iff.mpr hb
  · rw [hinner]; exact hAb
  · rw [houter]; exact hBb
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2.2 h1.2
  · ext z
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      by_cases hb' : Bornology.IsBounded (connectedComponentIn Fᶜ z)
      · exact Or.inl ⟨hz, hb'⟩
      · exact Or.inr ⟨hz, hb'⟩
  · rw [hinner]; exact hAf
  · rw [houter]; exact hBf

namespace IsJordanParts

variable {F : Set ℂ}

theorem inner_subset_compl (_h : IsJordanParts F) : inner F ⊆ Fᶜ := fun _ hz => hz.1

theorem outer_subset_compl (_h : IsJordanParts F) : outer F ⊆ Fᶜ := fun _ hz => hz.1

theorem closure_inner (h : IsJordanParts F) : closure (inner F) = inner F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_inner]

theorem closure_outer (h : IsJordanParts F) : closure (outer F) = outer F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_outer]

theorem isCompact_closure_inner (h : IsJordanParts F) : IsCompact (inner F ∪ F) :=
  h.closure_inner ▸ h.isBounded_inner.isCompact_closure

/-- A preconnected set that misses `F` and meets `outer F` lies in `outer F`. -/
theorem subset_outer (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ outer F).Nonempty) : C ⊆ outer F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  have := hC.subset_right_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne
  exact this

/-- A preconnected set that misses `F` and meets `inner F` lies in `inner F`. -/
theorem subset_inner (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ inner F).Nonempty) : C ⊆ inner F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  exact hC.subset_left_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne

/-- A point of `F'` that is no point of `F`, and a limit of `outer F`, lies in `outer F`. -/
theorem mem_outer_of_mem_closure (h : IsJordanParts F) {z : ℂ} (hz : z ∈ closure (outer F))
    (hzF : z ∉ F) : z ∈ outer F := by
  rw [h.closure_outer] at hz
  exact hz.resolve_right hzF

end IsJordanParts

/-- The data of a theta curve: three arcs with common ends `p, q`, the arc `c` inside `F`. -/
structure IsTheta (F F₁ F₂ A₁ A₂ c : Set ℂ) (p q : ℂ) : Prop where
  parts : IsJordanParts F
  parts₁ : IsJordanParts F₁
  parts₂ : IsJordanParts F₂
  eq : F = A₁ ∪ A₂
  eq₁ : F₁ = A₁ ∪ c
  eq₂ : F₂ = A₂ ∪ c
  meet : A₁ ∩ A₂ ⊆ {p, q}
  ends : p ∈ c ∧ q ∈ c
  inside : c \ {p, q} ⊆ inner F
  ends₁ : p ∈ F ∧ q ∈ F
  conn : IsPreconnected c
  ne₁ : (A₁ \ {p, q}).Nonempty
  ne₂ : (A₂ \ {p, q}).Nonempty

namespace IsTheta

variable {F F₁ F₂ A₁ A₂ c : Set ℂ} {p q : ℂ}

/-- The theta curve with the two sides exchanged. -/
theorem symm (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : IsTheta F F₂ F₁ A₂ A₁ c p q where
  parts := h.parts
  parts₁ := h.parts₂
  parts₂ := h.parts₁
  eq := by rw [h.eq, union_comm]
  eq₁ := h.eq₂
  eq₂ := h.eq₁
  meet := by rw [inter_comm]; exact h.meet
  ends := h.ends
  inside := h.inside
  ends₁ := h.ends₁
  conn := h.conn
  ne₁ := h.ne₂
  ne₂ := h.ne₁

theorem c_disjoint_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint c (outer F) := by
  refine Set.disjoint_left.mpr fun z hz hzo => ?_
  by_cases hpq : z ∈ ({p, q} : Set ℂ)
  · rcases hpq with rfl | hpq
    · exact hzo.1 h.ends₁.1
    · rw [mem_singleton_iff.mp hpq] at hzo
      exact hzo.1 h.ends₁.2
  · exact Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨hz, hpq⟩) hzo

theorem outer_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : outer F ⊆ outer F₁ := by
  have hdisj : Disjoint (outer F) F₁ := by
    rw [h.eq₁, Set.disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr fun z hz hzA => hz.1 ?_, h.c_disjoint_outer.symm⟩
    rw [h.eq]
    exact Or.inl hzA
  have hsub : outer F ⊆ inner F₁ ∪ outer F₁ := by
    rw [h.parts₁.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hdisj hz hzF
  by_contra hcon
  have hin : outer F ⊆ inner F₁ := by
    refine h.parts.isConnected_outer.isPreconnected.subset_left_of_subset_union
      h.parts₁.isOpen_inner h.parts₁.isOpen_outer h.parts₁.disjoint hsub ?_
    obtain ⟨z, hz, hzn⟩ := not_subset.mp hcon
    exact ⟨z, hz, (hsub hz).resolve_right hzn⟩
  exact h.parts.not_isBounded_outer (h.parts₁.isBounded_inner.subset hin)

/-- The open arc on the other side lies outside `F₁`. -/
theorem open_arc_subset_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : A₂ \ {p, q} ⊆ outer F₁ := by
  rintro z ⟨hzA, hz⟩
  have hzF : z ∈ F := by rw [h.eq]; exact Or.inr hzA
  have hcl : z ∈ closure (outer F) := h.parts.frontier_outer.symm ▸ hzF |> frontier_subset_closure
  refine h.parts₁.mem_outer_of_mem_closure (closure_mono h.outer_subset₁ hcl) ?_
  rw [h.eq₁]
  rintro (h1 | h1)
  · exact hz (h.meet ⟨h1, hzA⟩)
  · exact (Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨h1, hz⟩)) (by
      exact absurd hzF ((h.inside ⟨h1, hz⟩).1))

theorem inner_disjoint_F (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) F := by
  refine Set.disjoint_left.mpr fun z hz hzF => ?_
  rw [h.eq] at hzF
  have hzF₁ : z ∉ F₁ := hz.1
  rcases hzF with hzA | hzA
  · exact hzF₁ (h.eq₁ ▸ Or.inl hzA)
  · by_cases hpq : z ∈ ({p, q} : Set ℂ)
    · rcases hpq with rfl | hpq
      · exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.1)
      · rw [mem_singleton_iff.mp hpq] at hzF₁
        exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.2)
    · exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.open_arc_subset_outer ⟨hzA, hpq⟩)

/-- Each part lies in `inner F`. -/
theorem inner_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F₁ ⊆ inner F := by
  intro z hz
  have hzF : z ∉ F := fun hzF => Set.disjoint_left.mp h.inner_disjoint_F hz hzF
  have hzU : z ∈ inner F ∪ outer F := by rw [h.parts.union_eq]; exact hzF
  refine hzU.resolve_right fun hzo => ?_
  exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.outer_subset₁ hzo)

/-- The two parts are disjoint. -/
theorem disjoint_inner (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) (inner F₂) := by
  have hsub : inner F₁ ⊆ outer F₂ := by
    obtain ⟨a, ha⟩ := h.ne₁
    have haA : a ∈ A₁ := ha.1
    have hao : a ∈ outer F₂ := h.symm.open_arc_subset_outer ha
    have hfr : a ∈ frontier (inner F₁) := by
      rw [h.parts₁.frontier_inner, h.eq₁]
      exact Or.inl haA
    have hcl : a ∈ closure (inner F₁) := frontier_subset_closure hfr
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hcl _ h.parts₂.isOpen_outer hao
    refine h.parts₂.subset_outer h.parts₁.isConnected_inner.isPreconnected ?_ ⟨z, hz2, hz1⟩
    refine Set.disjoint_left.mpr fun w hw hwF => ?_
    rw [h.eq₂] at hwF
    rcases hwF with hwA | hwc
    · exact Set.disjoint_left.mp h.inner_disjoint_F hw (h.eq ▸ Or.inr hwA)
    · exact hw.1 (h.eq₁ ▸ Or.inr hwc)
  exact Set.disjoint_left.mpr fun z h1 h2 =>
    Set.disjoint_left.mp h.parts₂.disjoint h2 (hsub h1)

theorem inter_eq (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : F₁ ∩ F₂ = c := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    rw [h.eq₁] at h1
    rw [h.eq₂] at h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rcases h.meet ⟨h1, h2⟩ with rfl | h3
        · exact h.ends.1
        · rw [mem_singleton_iff.mp h3]
          exact h.ends.2
      · exact h2
    · exact h1
  · intro hz
    exact ⟨h.eq₁ ▸ Or.inr hz, h.eq₂ ▸ Or.inr hz⟩

/-- **Theta curve lemma.** `inner F` minus the cross-cut is the union of the two parts. -/
theorem inner_sdiff (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F \ c = inner F₁ ∪ inner F₂ := by
  ext z
  constructor
  · rintro ⟨hz, hzc⟩
    have hzF : z ∉ F := hz.1
    have hz1 : z ∉ F₁ := by
      rw [h.eq₁]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inl h1)
      · exact hzc h1
    have hz2 : z ∉ F₂ := by
      rw [h.eq₂]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inr h1)
      · exact hzc h1
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hzo1 : z ∈ outer F₁ :=
      (show z ∈ inner F₁ ∪ outer F₁ by rw [h.parts₁.union_eq]; exact hz1).resolve_left hcon.1
    have hzo2 : z ∈ outer F₂ :=
      (show z ∈ inner F₂ ∪ outer F₂ by rw [h.parts₂.union_eq]; exact hz2).resolve_left hcon.2
    obtain ⟨w, hw⟩ := h.parts.isConnected_outer.nonempty
    have hw1 := h.outer_subset₁ hw
    have hw2 := h.symm.outer_subset₁ hw
    have hcomp : ∀ {G : Set ℂ}, IsJordanParts G → z ∈ outer G → w ∈ outer G →
        w ∈ connectedComponentIn Gᶜ z := fun hG hz' hw' =>
      hG.isConnected_outer.isPreconnected.subset_connectedComponentIn hz' hG.outer_subset_compl hw'
    have hK : IsPreconnected (F₁ ∩ F₂) := by rw [h.inter_eq]; exact h.conn
    have hunion : F ⊆ F₁ ∪ F₂ := by
      rw [h.eq, h.eq₁, h.eq₂]
      exact union_subset_union subset_union_left subset_union_left
    have hmain := janiszewski h.parts₁.isCompact h.parts₂.isCompact hK
      (fun hh => hh.elim hz1 hz2) (fun hh => hh.elim hw1.1 hw2.1)
      (hcomp h.parts₁ hzo1 hw1) (hcomp h.parts₂ hzo2 hw2)
    have hC : IsPreconnected (connectedComponentIn (F₁ ∪ F₂)ᶜ z) :=
      isPreconnected_connectedComponentIn
    have hdisj : Disjoint (connectedComponentIn (F₁ ∪ F₂)ᶜ z) F :=
      Set.disjoint_left.mpr fun y hy hyF => connectedComponentIn_subset _ _ hy (hunion hyF)
    have hout := h.parts.subset_outer hC hdisj ⟨w, hmain, hw⟩
    exact Set.disjoint_left.mp h.parts.disjoint hz
      (hout (mem_connectedComponentIn fun hh => hh.elim hz1 hz2))
  · rintro (hz | hz)
    · exact ⟨h.inner_subset₁ hz, fun hc => hz.1 (h.eq₁ ▸ Or.inr hc)⟩
    · exact ⟨h.symm.inner_subset₁ hz, fun hc => hz.1 (h.eq₂ ▸ Or.inr hc)⟩

end IsTheta


/-- `e` is an injective path. -/
def IsArcMap {X : Type*} [TopologicalSpace X] (e : unitInterval → X) : Prop :=
  Continuous e ∧ Function.Injective e

/-- The range of an injective path `a` and the range of an injective path `b` with the same ends,
meeting only in the ends, form an `O`-arc. The upper half of the circle goes to `a` and the lower
half to `b`, with the parameter read off the real part. -/
theorem oArc_of_two_arcs {X : Type*} [TopologicalSpace X] [T2Space X] {a b : unitInterval → X}
    (ha : IsArcMap a) (hb : IsArcMap b) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h01 : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    Nonempty (Circle ≃ₜ (range a ∪ range b : Set X)) := by
  classical
  have hbd : ∀ w : Circle, |(w : ℂ).re| ≤ 1 := fun w => by
    have := Complex.abs_re_le_norm (w : ℂ)
    rwa [Circle.norm_coe] at this
  let τ : Circle → unitInterval := fun w => ⟨(1 - (w : ℂ).re) / 2, by
    have := abs_le.mp (hbd w)
    constructor <;> linarith [this.1, this.2]⟩
  have hτ : Continuous τ := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun w : Circle => (w : ℂ) := continuous_subtype_val
    exact ((continuous_const.sub (Complex.continuous_re.comp this)).div_const 2)
  let g : Circle → X := fun w => if 0 ≤ (w : ℂ).im then a (τ w) else b (τ w)
  have him : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hsq : ∀ w : Circle, (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := fun w => by
    have h := Complex.sq_norm (w : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have hτ0 : ∀ w : Circle, (w : ℂ).im = 0 → τ w = 0 ∨ τ w = 1 := by
    intro w hw
    have h := hsq w
    rw [hw] at h
    have hfac : ((w : ℂ).re - 1) * ((w : ℂ).re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 0
      rw [sub_eq_zero.mp h1]
      norm_num
    · right
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 1
      rw [eq_neg_of_add_eq_zero_left h1]
      norm_num
  have hg : Continuous g := by
    refine Continuous.if_le (ha.1.comp hτ) (hb.1.comp hτ) continuous_const him ?_
    intro w hw
    rcases hτ0 w hw.symm with h | h
    · simp only [h, h0]
    · simp only [h, h1]
  have hre : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).re = (w' : ℂ).re := fun {w w'} h => by
    have : (1 - (w : ℂ).re) / 2 = (1 - (w' : ℂ).re) / 2 := congrArg Subtype.val h
    linarith
  have hsame : ∀ {w w' : Circle}, τ w = τ w' → 0 ≤ (w : ℂ).im → 0 ≤ (w' : ℂ).im → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  have hsameneg : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).im < 0 → (w' : ℂ).im < 0 → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  -- The two points with parameter `0` and `1` lie on the real axis.
  have him0 : ∀ {w : Circle}, τ w = 0 ∨ τ w = 1 → (w : ℂ).im = 0 := by
    intro w h
    have h4 := hsq w
    have hre1 : (w : ℂ).re = 1 ∨ (w : ℂ).re = -1 := by
      rcases h with h | h
      · left
        have : (1 - (w : ℂ).re) / 2 = 0 := congrArg Subtype.val h
        linarith
      · right
        have : (1 - (w : ℂ).re) / 2 = 1 := congrArg Subtype.val h
        linarith
    rcases hre1 with h1 | h1 <;> rw [h1] at h4 <;> nlinarith [mul_self_nonneg (w : ℂ).im]
  have hmixed : ∀ {w w' : Circle}, 0 ≤ (w : ℂ).im → (w' : ℂ).im < 0 → a (τ w) = b (τ w') → False :=
      by
    intro w w' h1 h2 h
    rcases h01 _ _ h with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact absurd (him0 (Or.inl h3)) h2.ne
    · exact absurd (him0 (Or.inr h3)) h2.ne
  have hgi : Function.Injective g := by
    intro w w' h
    simp only [g] at h
    by_cases h1 : 0 ≤ (w : ℂ).im <;> by_cases h2 : 0 ≤ (w' : ℂ).im
    · simp only [h1, h2, ite_true] at h
      exact hsame (ha.2 h) h1 h2
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h1 (not_le.mp h2) h).elim
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h2 (not_le.mp h1) h.symm).elim
    · simp only [h1, h2, ite_false] at h
      exact hsameneg (hb.2 h) (not_le.mp h1) (not_le.mp h2)
  have hrange : range g = range a ∪ range b := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      by_cases h1 : 0 ≤ (w : ℂ).im
      · left
        simp only [g, h1, ite_true]
        exact ⟨_, rfl⟩
      · right
        simp only [g, h1, ite_false]
        exact ⟨_, rfl⟩
    · have hpt : ∀ t : unitInterval, ∃ w : Circle, τ w = t ∧ 0 ≤ (w : ℂ).im ∧
          ∃ w' : Circle, τ w' = t ∧ (w' : ℂ).im ≤ 0 := by
        intro t
        have ht0 := t.2.1
        have ht1 := t.2.2
        set x : ℝ := 1 - 2 * t with hx
        have hx2 : 0 ≤ 1 - x * x := by rw [hx]; nlinarith
        set y := Real.sqrt (1 - x * x) with hy
        have hy2 : y * y = 1 - x * x := Real.mul_self_sqrt hx2
        have hnorm : ∀ s : ℝ, s * s = y * y → ‖(⟨x, s⟩ : ℂ)‖ = 1 := by
          intro s hs
          have h := Complex.sq_norm (⟨x, s⟩ : ℂ)
          rw [Complex.normSq_mk, hs, hy2] at h
          have h3 : ‖(⟨x, s⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by rw [h]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h3
        have hτt : ∀ (s : ℝ) (hs : ‖(⟨x, s⟩ : ℂ)‖ = 1),
            τ ⟨⟨x, s⟩, mem_sphere_zero_iff_norm.mpr hs⟩ = t := by
          intro s hs
          refine Subtype.ext ?_
          change (1 - x) / 2 = t
          rw [hx]
          ring
        refine ⟨⟨⟨x, y⟩, mem_sphere_zero_iff_norm.mpr (hnorm y rfl)⟩, hτt y (hnorm y rfl),
          Real.sqrt_nonneg _, ⟨⟨x, -y⟩, mem_sphere_zero_iff_norm.mpr (hnorm (-y) (by ring))⟩,
          hτt (-y) (hnorm (-y) (by ring)), ?_⟩
        change -y ≤ 0
        linarith [Real.sqrt_nonneg (1 - x * x)]
      rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · obtain ⟨w, hw, h1, -⟩ := hpt t
        exact ⟨w, by simp only [g, h1, ite_true, hw]⟩
      · obtain ⟨-, -, -, w, hw, hle⟩ := hpt t
        rcases eq_or_lt_of_le hle with h2 | h2
        · refine ⟨w, ?_⟩
          simp only [g, h2, le_refl, ite_true, hw]
          rcases hτ0 w h2 with h3 | h3
          · rw [← hw, h3, h0]
          · rw [← hw, h3, h1]
        · exact ⟨w, by simp only [g, not_le.mpr h2, ite_false, hw]⟩
  have hemb := (hg.isClosedEmbedding hgi).isEmbedding
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

/-- Two different points of an `O`-arc cut it into two arcs that meet only in the ends. -/
theorem exists_two_arcs {F : Set ℂ} (φ : Circle ≃ₜ F) {p q : ℂ} (hp : p ∈ F) (hq : q ∈ F)
    (hpq : p ≠ q) : ∃ a b : unitInterval → ℂ, IsArcMap a ∧ IsArcMap b ∧ a 0 = p ∧ a 1 = q ∧ b 0 = p ∧ b 1 = q ∧
      range a ∪ range b = F ∧ (∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) := by
  have hpi := Real.pi_pos
  let t : Circle := φ.symm ⟨p, hp⟩
  let P : ℝ → ℂ := fun r => arcPoint φ t r
  have hPc : Continuous P := (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  have hP0 : P 0 = p := by simp [P, arcPoint, t]
  have hP2 : P (2 * Real.pi) = p := by simp [P, arcPoint, t, Circle.exp_two_pi]
  have hexp : ∀ z (hz : z ∈ F), ∃ r, 0 ≤ r ∧ r ≤ 2 * Real.pi ∧ P r = z := by
    intro z hz
    obtain ⟨r, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) 0 le_rfl hpi.le
    refine ⟨r, by simpa using h1, by simpa using h2, ?_⟩
    simp [P, arcPoint, ← h3]
  have hPinj : ∀ r r', 0 ≤ r → r ≤ 2 * Real.pi → 0 ≤ r' → r' ≤ 2 * Real.pi → P r = P r' →
      r = r' ∨ (r = 0 ∧ r' = 2 * Real.pi) ∨ (r = 2 * Real.pi ∧ r' = 0) := by
    intro r r' h1 h2 h3 h4 h
    have h5 : t * Circle.exp r = t * Circle.exp r' := φ.injective (Subtype.ext h)
    have h6 := mul_left_cancel h5
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h6
    have hle : (m : ℝ) * (2 * Real.pi) = r - r' := by linarith
    have hm1 : (m : ℝ) ≤ 1 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm2 : (-1 : ℝ) ≤ m := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm3 : m ≤ 1 := by exact_mod_cast hm1
    have hm4 : -1 ≤ m := by exact_mod_cast hm2
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left
      push_cast at hle
      constructor <;> nlinarith
    · left
      push_cast at hle
      linarith
    · right; right
      push_cast at hle
      constructor <;> nlinarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := hexp q hq
  have hθpos : 0 < θ := lt_of_le_of_ne hθ0 fun h => hpq (by rw [← hP0, h, hθ])
  have hθlt : θ < 2 * Real.pi := lt_of_le_of_ne hθ1 fun h => hpq (by rw [← hP2, ← h, hθ])
  have hgap : 0 < 2 * Real.pi - θ := by linarith
  let a : unitInterval → ℂ := fun s => P (θ * s)
  let b : unitInterval → ℂ := fun s => P (2 * Real.pi - (2 * Real.pi - θ) * s)
  have hs0 : ∀ s : unitInterval, 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := fun s => ⟨s.2.1, s.2.2⟩
  have hab : ∀ s : unitInterval, 0 ≤ θ * s ∧ θ * s ≤ θ := fun s =>
    ⟨mul_nonneg hθ0 (hs0 s).1, by nlinarith [(hs0 s).2]⟩
  have hbb : ∀ s : unitInterval, θ ≤ 2 * Real.pi - (2 * Real.pi - θ) * s ∧
      2 * Real.pi - (2 * Real.pi - θ) * s ≤ 2 * Real.pi := fun s => by
    constructor <;> nlinarith [(hs0 s).1, (hs0 s).2]
  have hac : IsArcMap a := by
    refine ⟨hPc.comp (continuous_const.mul continuous_subtype_val), fun s s' h => ?_⟩
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2])
        (hab s').1 (by linarith [(hab s').2]) h with
      h1 | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact Subtype.ext (mul_left_cancel₀ hθpos.ne' h1)
    · linarith [(hab s').2]
    · linarith [(hab s).2]
  have hbc : IsArcMap b := by
    refine ⟨hPc.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)),
      fun s s' h => ?_⟩
    rcases hPinj _ _ (by linarith [(hbb s).1]) (hbb s).2 (by linarith [(hbb s').1])
        (hbb s').2 h with
      h1 | ⟨h1, -⟩ | ⟨-, h1⟩
    · refine Subtype.ext (mul_left_cancel₀ hgap.ne' ?_)
      linarith
    · linarith [(hbb s).1]
    · linarith [(hbb s').1]
  refine ⟨a, b, hac, hbc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [a, Icc.coe_zero, mul_zero, hP0]
  · simp only [a, Icc.coe_one, mul_one, hθ]
  · simp only [b, Icc.coe_zero, mul_zero, sub_zero, hP2]
  · simp only [b, Icc.coe_one, mul_one, sub_sub_cancel, hθ]
  · ext z
    constructor
    · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact (φ _).2
    · intro hz
      obtain ⟨r, h1, h2, rfl⟩ := hexp z hz
      by_cases hr : r ≤ θ
      · left
        refine ⟨⟨r / θ, div_nonneg h1 hθ0, (div_le_one hθpos).mpr hr⟩, ?_⟩
        simp only [a]
        rw [mul_div_cancel₀ _ hθpos.ne']
      · right
        rw [not_le] at hr
        refine ⟨⟨(2 * Real.pi - r) / (2 * Real.pi - θ), div_nonneg (by linarith) hgap.le,
          (div_le_one hgap).mpr (by linarith)⟩, ?_⟩
        simp only [b]
        rw [mul_div_cancel₀ _ hgap.ne']
        congr 1
        ring
  · intro s s' h
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2]) (by linarith [(hbb s').1])
        (hbb s').2 h with
      h1 | ⟨h1, h2⟩ | ⟨h1, -⟩
    · right
      have h2 := (hab s).2
      have h3 := (hbb s').1
      have h4 : θ * s = θ := by linarith
      have h5 : (2 * Real.pi - θ) * s' = 2 * Real.pi - θ := by linarith
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h4.trans (mul_one θ).symm)
      · exact mul_left_cancel₀ hgap.ne' (h5.trans (mul_one _).symm)
    · left
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h1.trans (mul_zero θ).symm)
      · refine mul_left_cancel₀ hgap.ne' ?_
        change (2 * Real.pi - θ) * (s' : ℝ) = (2 * Real.pi - θ) * 0
        linarith
    · linarith [(hab s).2]

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/CutTree.lean line 21
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric


/-- The closed domain of `F`. -/
def closedInner (F : Set ℂ) : Set ℂ := inner F ∪ F

/-- `e` is a cross-cut of `F` with ends the ends of the two arcs `a` and `b` of `F`. -/
structure IsCut (F : Set ℂ) (a b e : unitInterval → ℂ) : Prop where
  arc_a : IsArcMap a
  arc_b : IsArcMap b
  arc_e : IsArcMap e
  a_zero : a 0 = e 0
  a_one : a 1 = e 1
  b_zero : b 0 = e 0
  b_one : b 1 = e 1
  ne : e 0 ≠ e 1
  union : range a ∪ range b = F
  meet : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)
  inside : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F

/-- The `O`-arc formed by the arc `a` and the cross-cut `e`. -/
def side (a e : unitInterval → ℂ) : Set ℂ := range a ∪ range e

namespace IsCut

variable {F : Set ℂ} {a b e : unitInterval → ℂ}

/-- The cut with its two sides exchanged. -/
theorem symm (h : IsCut F a b e) : IsCut F b a e where
  arc_a := h.arc_b
  arc_b := h.arc_a
  arc_e := h.arc_e
  a_zero := h.b_zero
  a_one := h.b_one
  b_zero := h.a_zero
  b_one := h.a_one
  ne := h.ne
  union := by rw [union_comm]; exact h.union
  meet := fun s t hst => (h.meet t s hst.symm).imp And.symm And.symm
  inside := h.inside

theorem e_notMem (h : IsCut F a b e) {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) : e t ∉ F :=
  (h.inside t h0 h1).1

theorem a_mem (h : IsCut F a b e) (s : unitInterval) : a s ∈ F := h.union ▸ Or.inl ⟨s, rfl⟩

theorem b_mem (h : IsCut F a b e) (s : unitInterval) : b s ∈ F := h.union ▸ Or.inr ⟨s, rfl⟩

/-- The arc `a` meets the cross-cut only in their ends. -/
theorem a_eq_e (h : IsCut F a b e) (s t : unitInterval) (hst : a s = e t) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  by_cases h0 : t = 0
  · left
    refine ⟨h.arc_a.2 ?_, h0⟩
    rw [hst, h0, h.a_zero]
  · by_cases h1 : t = 1
    · right
      refine ⟨h.arc_a.2 ?_, h1⟩
      rw [hst, h1, h.a_one]
    · exact absurd (hst ▸ h.a_mem s) (h.e_notMem h0 h1)

/-- The side of a cut is an `O`-arc. -/
theorem oArc_side (h : IsCut F a b e) : Nonempty (Circle ≃ₜ side a e) :=
  oArc_of_two_arcs h.arc_a h.arc_e h.a_zero h.a_one h.a_eq_e

/-- A cut is a theta curve. -/
theorem isTheta (h : IsCut F a b e) (hF : IsJordanParts F) :
    IsTheta F (side a e) (side b e) (range a) (range b) (range e) (e 0) (e 1) := by
  obtain ⟨φ₁⟩ := h.oArc_side
  obtain ⟨φ₂⟩ := h.symm.oArc_side
  have hmid : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 ∧
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 1 := by
    constructor <;> intro hh <;> have := congrArg Subtype.val hh <;> norm_num at this
  have hcase : ∀ {c : unitInterval → ℂ}, IsArcMap c → c 0 = e 0 → c 1 = e 1 →
      (range c \ {e 0, e 1}).Nonempty := by
    intro c hc h0 h1
    refine ⟨c ⟨1 / 2, by norm_num, by norm_num⟩, ⟨_, rfl⟩, ?_⟩
    rintro (hh | hh)
    · exact hmid.1 (hc.2 (hh.trans h0.symm))
    · exact hmid.2 (hc.2 (mem_singleton_iff.mp hh |>.trans h1.symm))
  refine ⟨hF, isJordanParts φ₁, isJordanParts φ₂, h.union.symm, rfl, rfl, ?_, ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩,
      ?_,
    ⟨h.a_zero ▸ h.a_mem 0, h.a_one ▸ h.a_mem 1⟩, ?_, hcase h.arc_a h.a_zero h.a_one,
    hcase h.arc_b h.b_zero h.b_one⟩
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rcases h.meet s t ht.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl h.a_zero
    · exact Or.inr h.a_one
  · rintro _ ⟨⟨t, rfl⟩, hn⟩
    refine h.inside t (fun h0 => hn (Or.inl (by rw [h0]))) fun h1 => hn (Or.inr (by rw [h1]; rfl))
  · exact isPreconnected_range h.arc_e.1

end IsCut

/-- A cross-cut of `F` gives a cut. -/
theorem exists_isCut {F : Set ℂ} (φ : Circle ≃ₜ F) {e : unitInterval → ℂ} (he : IsArcMap e) (hne : e 0 ≠ e 1)
    (h0 : e 0 ∈ F) (h1 : e 1 ∈ F) (hin : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F) :
    ∃ a b, IsCut F a b e := by
  obtain ⟨a, b, ha, hb, ha0, ha1, hb0, hb1, hu, hm⟩ := exists_two_arcs φ h0 h1 hne
  exact ⟨a, b, ha, hb, he, ha0, ha1, hb0, hb1, hne, hu, hm, hin⟩

/-- A finite binary tree of cuts from `F`, with leaves satisfying `P`. -/
inductive CutTree (P : Set ℂ → Prop) : Set ℂ → Prop
  | leaf {F : Set ℂ} : P (inner F) → CutTree P F
  | node {F : Set ℂ} {a b e : unitInterval → ℂ} : IsCut F a b e → CutTree P (side a e) →
      CutTree P (side b e) → CutTree P F

/-- The inner domains of a tree lie in the inner domain of the root. -/
theorem IsCut.inner_side_subset {F : Set ℂ} {a b e : unitInterval → ℂ} (h : IsCut F a b e)
    (hF : IsJordanParts F) : inner (side a e) ⊆ inner F ∧ inner (side b e) ⊆ inner F :=
  ⟨(h.isTheta hF).inner_subset₁, (h.isTheta hF).symm.inner_subset₁⟩

/-- An antitone property of the root can be added to the leaves of a tree. -/
theorem CutTree.strengthen {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree P F) (hF : Nonempty (Circle ≃ₜ F)) (hq : Q (inner F)) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact .leaf ⟨hq, h⟩
  | @node F a b e hc _ _ ih₁ ih₂ =>
    obtain ⟨φ⟩ := hF
    have hsub := hc.inner_side_subset (isJordanParts φ)
    exact .node hc (ih₁ hc.oArc_side (hQ hsub.1 hq)) (ih₂ hc.symm.oArc_side (hQ hsub.2 hq))

/-- Trees compose: from each leaf of a tree for `Q` grow a tree for `P`, and keep `Q` if it is
antitone. -/
theorem CutTree.bind {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree Q F) (hF : Nonempty (Circle ≃ₜ F))
    (hnext : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree P G) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact (hnext _ hF).strengthen hQ hF h
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)

/-- The leaves of a tree may be weakened. -/
theorem CutTree.map {P Q : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F)
    (hF : Nonempty (Circle ≃ₜ F))
    (h : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → P (inner G) → Q (inner G)) : CutTree Q F := by
  induction ht with
  | leaf hp => exact .leaf (h _ hF hp)
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/MeshLine.lean line 31
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric Complex


/-- Near points of an `O`-arc are joined by a small connected subset of the arc. -/
theorem exists_small_arc {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ := by
  obtain ⟨η, δ, hη, hηπ, hδ, hnear, hfar⟩ := exists_arc_constants φ hρ
  refine ⟨δ, hδ, fun u hu v hv huv => ?_⟩
  let t : Circle := φ.symm ⟨u, hu⟩
  have hut : arcPoint φ t 0 = u := by simp [arcPoint, t]
  obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨v, hv⟩) η hη.le hηπ.le
  have hvθ : arcPoint φ t θ = v := by simp [arcPoint, ← h3]
  have hθ : θ ≤ η := by
    by_contra hc
    have := hfar t θ ⟨(not_le.mp hc).le, h2⟩
    rw [hvθ, hut, dist_comm] at this
    linarith
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  refine ⟨(fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η, ?_,
      isPreconnected_Icc.image _ hthetac.continuousOn,
    ⟨0, ⟨by linarith, hη.le⟩, hut⟩, ⟨θ, ⟨h1, hθ⟩, hvθ⟩, ?_⟩
  · rintro _ ⟨r, -, rfl⟩
    exact (φ _).2
  · rintro _ ⟨r, hr, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t r (abs_le.mpr hr)

/-- A point of a bounded open set of reals lies in an interval of the set with ends outside it. -/
theorem exists_interval_of_mem {V : Set ℝ} (hV : IsOpen V) (hb : Bornology.IsBounded V) {r : ℝ}
    (hr : r ∈ V) : ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hout : ∀ x, R < |x| → x ∉ V := fun x hx hxV => by
    have := hR hxV
    rw [mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hA : IsClosed (Vᶜ ∩ Iic r) := hV.isClosed_compl.inter isClosed_Iic
  have hB : IsClosed (Vᶜ ∩ Ici r) := hV.isClosed_compl.inter isClosed_Ici
  have hRabs : |r| ≤ R := by
    have := hR hr
    rwa [mem_closedBall, Real.dist_eq, sub_zero] at this
  have hRnn : 0 ≤ R := (abs_nonneg r).trans hRabs
  have hneA : (Vᶜ ∩ Iic r).Nonempty := by
    refine ⟨-R - 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).1
      change -R - 1 ≤ r
      linarith
  have hneB : (Vᶜ ∩ Ici r).Nonempty := by
    refine ⟨R + 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).2
      change r ≤ R + 1
      linarith
  have hbddA : BddAbove (Vᶜ ∩ Iic r) := ⟨r, fun _ h => h.2⟩
  have hbddB : BddBelow (Vᶜ ∩ Ici r) := ⟨r, fun _ h => h.2⟩
  have ha := hA.csSup_mem hneA hbddA
  have hb' := hB.csInf_mem hneB hbddB
  set a := sSup (Vᶜ ∩ Iic r)
  set b := sInf (Vᶜ ∩ Ici r)
  have har : a < r := lt_of_le_of_ne ha.2 fun h => ha.1 (h ▸ hr)
  have hrb : r < b := lt_of_le_of_ne hb'.2 fun h => hb'.1 (h.symm ▸ hr)
  refine ⟨a, b, ⟨har, hrb⟩, fun x hx => ?_, ha.1, hb'.1⟩
  by_contra hn
  rcases le_total x r with h | h
  · exact absurd (le_csSup hbddA ⟨hn, h⟩) (not_le.mpr hx.1)
  · exact absurd (csInf_le hbddB ⟨hn, h⟩) (not_le.mpr hx.2)

/-- Two such intervals through a point are equal. -/
theorem interval_unique {V : Set ℝ} {a b c d : ℝ} (h1 : Ioo a b ⊆ V) (h2 : Ioo c d ⊆ V) (ha : a ∉ V)
    (hb : b ∉ V) (hc : c ∉ V) (hd : d ∉ V) {r : ℝ} (hr : r ∈ Ioo a b) (hr' : r ∈ Ioo c d) :
    a = c ∧ b = d := by
  have hac : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · exact absurd (h1 ⟨h, hr'.1.trans hr.2⟩) hc
    · exact h
    · exact absurd (h2 ⟨h, hr.1.trans hr'.2⟩) ha
  have hbd : b = d := by
    rcases lt_trichotomy b d with h | h | h
    · exact absurd (h2 ⟨hr'.1.trans hr.2, h⟩) hb
    · exact h
    · exact absurd (h1 ⟨hr.1.trans hr'.2, h⟩) hd
  exact ⟨hac, hbd⟩

private theorem exp_sub_eq_one {w u v : ℂ} (h1 : w = exp u) (h2 : w = exp v) : exp (u - v) = 1 := by
  rw [exp_sub, ← h1, ← h2]
  exact div_self (h1 ▸ exp_ne_zero u)

/-- Different elements of a coset of `2πiℤ` are at least `2π` apart. -/
private theorem two_pi_le_norm {u : ℂ} (h : exp u = 1) (hne : u ≠ 0) : 2 * Real.pi ≤ ‖u‖ := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hk)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : 1 ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast this
  rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  nlinarith [Real.pi_pos]

/-- A connected subset of `inner F` that avoids the long segments of a line cannot reach far on
both sides of the line. See the module docstring for the proof. -/
theorem no_cross {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ δ : ℝ} (hρ : 0 < ρ) (hδρ : δ ≤ ρ)
    (hsmall : ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ)
    {ι : ℝ → ℂ} (hι : Isometry ι) {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ}
    (hline : ∀ z, ℓ z = t → z ∈ range ι) (hℓι : ∀ r, ℓ (ι r) = t)
    (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) {G : Set ℂ} (hG : IsPreconnected G)
    (hGW : G ⊆ inner F)
    (hlong : ∀ a b, Ioo a b ⊆ ι ⁻¹' inner F → ι a ∉ inner F → ι b ∉ inner F → δ ≤ b - a →
      ∀ r ∈ Ioo a b, ι r ∉ G)
    {y₁ y₂ : ℂ} (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G) (h1 : ℓ y₁ < t - ρ) (h2 : t + ρ < ℓ y₂) : False := by
  classical
  have J := isJordanParts φ
  set W := inner F with hW
  have hWo : IsOpen W := J.isOpen_inner
  have hιc := hι.continuous
  have hιi := hι.injective
  obtain ⟨R, hR⟩ := J.isCompact_closure_inner.isBounded.subset_ball 0
  have hRW : ∀ z ∈ W, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inl hz))
  have hRF : ∀ z ∈ F, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inr hz))
  have hdistι : ∀ r s, dist (ι r) (ι s) = |r - s| := fun r s => by
    rw [hι.dist_eq, Real.dist_eq]
  have hnorm_le : ∀ r, ‖ι r‖ ≤ ‖ι 0‖ + |r| := fun r => by
    have h := norm_sub_norm_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    linarith
  have hnorm_ge : ∀ r, |r| ≤ ‖ι r‖ + ‖ι 0‖ := fun r => by
    have h := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    exact h
  have hR0 : 0 ≤ R := by
    obtain ⟨z, hz⟩ := J.isConnected_inner.nonempty
    exact (norm_nonneg z).trans (hRW z hz).le
  set N := R + ‖ι 0‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  set R' := ‖ι 0‖ + N + R with hR'
  set V := ι ⁻¹' W with hV
  have hVo : IsOpen V := hWo.preimage hιc
  have hVb : Bornology.IsBounded V := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := N)).subset fun r hr => ?_
    have h3 := hRW _ hr
    have h4 := hnorm_ge r
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  let Z : Set ℝ := {r | r ∈ V ∧ ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V ∧ δ ≤ b - a}
  let E : Set ℝ := Vᶜ ∪ Z
  have hEc : IsClosed E := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro r hr
    have hrV : r ∈ V := by
      by_contra hn
      exact hr (Or.inl hn)
    have hrZ : r ∉ Z := fun h => hr (Or.inr h)
    obtain ⟨a, b, hab, hsub, ha, hb⟩ := exists_interval_of_mem hVo hVb hrV
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hab) fun r' hr' hE => ?_
    rcases hE with hE | ⟨hr'V, c, d, hcd, hsub', hc, hd, hl⟩
    · exact hE (hsub hr')
    · obtain ⟨rfl, rfl⟩ := interval_unique hsub hsub' ha hb hc hd hr' hcd
      exact hrZ ⟨hrV, _, _, hab, hsub, ha, hb, hl⟩
  set Q := Icc (-N) N with hQ
  set P := E ∩ Q with hP
  have hPc : IsCompact P := isCompact_Icc.inter_left hEc
  set B := closedBall (0 : ℂ) R' with hB
  set K := (Wᶜ ∩ B) ∪ ι '' P with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R').inter_left hWo.isClosed_compl).union (hPc.image hιc)
  have hGK : G ⊆ Kᶜ := by
    rintro z hz (h | ⟨r, hr, rfl⟩)
    · exact h.1 (hGW hz)
    · rcases hr.1 with h | ⟨hrV, a, b, hab, hsub, ha, hb, hl⟩
      · exact h (hGW hz)
      · exact hlong a b hsub ha hb hl r hab hz
  have hcomp : y₂ ∈ connectedComponentIn Kᶜ y₁ := hG.subset_connectedComponentIn hy₁ hGK hy₂
  obtain ⟨l, hlc, hl⟩ := hasLogOn_div_of_same_component hKc.isClosed (hGK hy₁) hcomp
  let f : ℂ → ℂ := fun z => (z - y₂) / (z - y₁)
  have hy₁L : ∀ r, ι r ≠ y₁ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hy₂L : ∀ r, ι r ≠ y₂ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hfι : HasLogOn (univ : Set ℝ) fun r => f (ι r) := by
    refine hasLogOn_univ_of_ne_zero ?_ fun r => ?_
    · exact (hιc.sub continuous_const).div (hιc.sub continuous_const)
        fun r => sub_ne_zero.mpr (hy₁L r)
    · exact div_ne_zero (sub_ne_zero.mpr (hy₂L r)) (sub_ne_zero.mpr (hy₁L r))
  set I := ι '' Q with hI
  have hIc : IsCompact I := isCompact_Icc.image hιc
  obtain ⟨g, hgc, hg⟩ : HasLogOn I f :=
    hasLogOn_image isCompact_Icc hιc.continuousOn hιi.injOn (hfι.mono (subset_univ _))
  have hPK : ∀ r ∈ P, ι r ∈ K := fun r hr => Or.inr ⟨r, hr, rfl⟩
  have hPI : ∀ r ∈ P, ι r ∈ I := fun r hr => ⟨r, hr.2, rfl⟩
  let n : ℝ → ℂ := fun r => l (ι r) - g (ι r)
  have hnc : ContinuousOn n P := by
    refine ContinuousOn.sub ?_ ?_
    · exact hlc.comp hιc.continuousOn hPK
    · exact hgc.comp hιc.continuousOn hPI
  have hnexp : ∀ r ∈ P, exp (n r) = 1 := fun r hr => exp_sub_eq_one (hl _ (hPK r hr))
      (hg _ (hPI r hr))
  have hstart : -N ∈ P := by
    refine ⟨Or.inl fun h => ?_, ⟨le_rfl, by linarith⟩⟩
    have h3 := hRW _ h
    have h4 := hnorm_ge (-N)
    rw [abs_neg, abs_of_pos hNpos] at h4
    linarith
  set n₀ := n (-N) with hn₀
  have hconst : ∀ r ∈ P, n r = n₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₂, hr₂, hne⟩ := hcon
    let d : ℝ → ℝ := fun r => ‖n r - n₀‖
    have hdc : ContinuousOn d P := (hnc.sub continuousOn_const).norm
    have hP₁ : IsClosed (P ∩ d ⁻¹' Iic 0) := hdc.preimage_isClosed_of_isClosed hPc.isClosed
        isClosed_Iic
    have hP₂ : IsClosed (P ∩ d ⁻¹' Ici (2 * Real.pi)) :=
      hdc.preimage_isClosed_of_isClosed hPc.isClosed isClosed_Ici
    have hcase : ∀ r ∈ P, r ∈ d ⁻¹' Iic 0 ∨ r ∈ d ⁻¹' Ici (2 * Real.pi) := by
      intro r hr
      by_cases h : n r = n₀
      · left
        change ‖n r - n₀‖ ≤ 0
        rw [h, sub_self, norm_zero]
      · right
        refine two_pi_le_norm ?_ (sub_ne_zero.mpr h)
        rw [exp_sub, hnexp r hr, hnexp _ hstart, div_one]
    have hd₀ : (-N) ∈ d ⁻¹' Iic 0 := by
      change ‖n (-N) - n₀‖ ≤ 0
      rw [← hn₀, sub_self, norm_zero]
    have hd₂ : r₂ ∈ d ⁻¹' Ici (2 * Real.pi) := by
      refine (hcase r₂ hr₂).resolve_left fun h => hne ?_
      have : ‖n r₂ - n₀‖ ≤ 0 := h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    have hdisj : ∀ r, r ∈ d ⁻¹' Iic 0 → r ∈ d ⁻¹' Ici (2 * Real.pi) → False := by
      intro r h1' h2'
      have h3 : d r ≤ 0 := h1'
      have h4 : 2 * Real.pi ≤ d r := h2'
      linarith [Real.pi_pos]
    obtain ⟨u, hu, humax⟩ := ((hPc.of_isClosed_subset hP₁ inter_subset_left).inter_right
      (isClosed_Iic (a := r₂))).exists_isGreatest ⟨-N, ⟨hstart, hd₀⟩, hr₂.2.1⟩
    obtain ⟨v, hv, hvmin⟩ := ((hPc.of_isClosed_subset hP₂ inter_subset_left).inter_right
      (isClosed_Ici (a := u))).exists_isLeast ⟨r₂, ⟨hr₂, hd₂⟩, hu.2⟩
    have huv : u < v := lt_of_le_of_ne hv.2 fun h => hdisj u hu.1.2 (h ▸ hv.1.2)
    have hgapP : ∀ r ∈ Ioo u v, r ∉ P := by
      intro r hr hrP
      rcases hcase r hrP with h | h
      · exact absurd (humax ⟨⟨hrP, h⟩, (hr.2.le.trans (hvmin ⟨⟨hr₂, hd₂⟩, hu.2⟩))⟩)
            (not_le.mpr hr.1)
      · exact absurd (hvmin ⟨⟨hrP, h⟩, hr.1.le⟩) (not_le.mpr hr.2)
    have huQ : u ∈ Q := hu.1.1.2
    have hvQ : v ∈ Q := hv.1.1.2
    have hgapV : ∀ r ∈ Ioo u v, r ∈ V ∧ r ∉ Z := by
      intro r hr
      have hrQ : r ∈ Q := ⟨huQ.1.trans hr.1.le, hr.2.le.trans hvQ.2⟩
      have hrE : r ∉ E := fun h => hgapP r hr ⟨h, hrQ⟩
      constructor
      · by_contra hn
        exact hrE (Or.inl hn)
      · exact fun h => hrE (Or.inr h)
    have hsub : Ioo u v ⊆ V := fun r hr => (hgapV r hr).1
    have huV : u ∉ V := by
      intro huV
      rcases hu.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h huV
      · obtain ⟨r, hr⟩ := exists_between (lt_min huv hce.2)
        have hrIoo : r ∈ Ioo u v := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
        have hrce : r ∈ Ioo c e := ⟨hce.1.trans hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hvV : v ∉ V := by
      intro hvV
      rcases hv.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h hvV
      · obtain ⟨r, hr⟩ := exists_between (max_lt huv hce.1)
        have hrIoo : r ∈ Ioo u v := ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, hr.2⟩
        have hrce : r ∈ Ioo c e := ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, hr.2.trans hce.2⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hshort : v - u < δ := by
      by_contra hc
      rw [not_lt] at hc
      obtain ⟨r, hr⟩ := exists_between huv
      exact (hgapV r hr).2 ⟨hsub hr, u, v, hr, hsub, huV, hvV, hc⟩
    -- The ends of the short segment lie on `F`.
    have hend : ∀ x ∈ Icc u v, x ∉ V → ι x ∈ F := by
      intro x hx hxV
      have h3 : ι x ∈ closure (ι '' Ioo u v) := by
        have h4 : x ∈ closure (Ioo u v) := by rw [closure_Ioo huv.ne]; exact hx
        exact image_closure_subset_closure_image hιc ⟨x, h4, rfl⟩
      have h5 : ι '' Ioo u v ⊆ W := by
        rintro _ ⟨r, hr, rfl⟩
        exact hsub hr
      have h6 := closure_mono h5 h3
      rw [hW, J.closure_inner] at h6
      exact h6.resolve_left hxV
    have huF := hend u ⟨le_rfl, huv.le⟩ huV
    have hvF := hend v ⟨huv.le, le_rfl⟩ hvV
    have hduv : dist (ι u) (ι v) < δ := by
      rw [hdistι, abs_sub_comm, abs_of_pos (by linarith)]
      exact hshort
    obtain ⟨A, hAF, hApre, huA, hvA, hAball⟩ := hsmall _ huF _ hvF hduv
    set D := closedBall (ι u) ρ with hD
    have hyD : ∀ y, ρ < |ℓ y - t| → y ∉ D := by
      intro y hy hyD
      have h3 := hlip y u
      have h4 : dist y (ι u) ≤ ρ := hyD
      linarith
    have hy₁D : y₁ ∉ D := hyD _ (by rw [abs_of_neg (by linarith)]; linarith)
    have hy₂D : y₂ ∉ D := hyD _ (by rw [abs_of_pos (by linarith)]; linarith)
    obtain ⟨lD, hlDc, hlD⟩ := hasLogOn_closedBall (f := f) hρ.le
      (ContinuousOn.div (continuousOn_id.sub continuousOn_const)
        (continuousOn_id.sub continuousOn_const) fun z hz => sub_ne_zero.mpr fun e => hy₁D (e ▸ hz))
      (fun z hz => div_ne_zero (sub_ne_zero.mpr fun e => hy₂D (e ▸ hz))
        (sub_ne_zero.mpr fun e => hy₁D (e ▸ hz)))
    have hAD : A ⊆ D := fun z hz => ball_subset_closedBall (hAball hz)
    have hFK : ∀ z ∈ F, z ∈ K := fun z hz => Or.inl ⟨hz |> fun hz' hzW => hzW.1 hz', by
      refine mem_closedBall_zero_iff.mpr ?_
      have := hRF z hz
      have h0 := norm_nonneg (ι 0)
      linarith⟩
    have hAK : A ⊆ K := fun z hz => hFK z (hAF hz)
    have hval1 : l (ι v) - lD (ι v) = l (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hApre ((hlc.mono hAK).sub (hlDc.mono hAD))
        (fun z hz => exp_sub_eq_one (hl z (hAK hz)) (hlD z (hAD hz))) hvA huA
    let S := ι '' Icc u v
    have hSpre : IsPreconnected S := isPreconnected_Icc.image _ hιc.continuousOn
    have hSI : S ⊆ I := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, ⟨huQ.1.trans hr.1, hr.2.trans hvQ.2⟩, rfl⟩
    have hSD : S ⊆ D := by
      rintro _ ⟨r, hr, rfl⟩
      rw [hD, mem_closedBall, hdistι, abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.2]
    have hval2 : g (ι v) - lD (ι v) = g (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hSpre ((hgc.mono hSI).sub (hlDc.mono hSD))
        (fun z hz => exp_sub_eq_one (hg z (hSI hz)) (hlD z (hSD hz)))
        ⟨v, ⟨huv.le, le_rfl⟩, rfl⟩ ⟨u, ⟨le_rfl, huv.le⟩, rfl⟩
    have hnuv : n v = n u := by
      simp only [n]
      linear_combination hval1 - hval2
    have hdv : d v = d u := by simp only [d, hnuv]
    exact hdisj u hu.1.2 (by
      have : d u ∈ Ici (2 * Real.pi) := hdv ▸ hv.1.2
      exact this)
  -- The two logarithms paste.
  have hlog : HasLogOn (K ∪ I) f := by
    refine hasLogOn_union (gA := l) (gB := fun z => g z + n₀) hKc.isClosed hIc.isClosed hlc
      (hgc.add continuousOn_const) hl (fun z hz => ?_) ?_
    · rw [exp_add, show exp n₀ = 1 from hnexp _ hstart, mul_one]
      exact hg z hz
    · rintro _ ⟨hzK, r, hrQ, rfl⟩
      have hrP : r ∈ P := by
        refine ⟨?_, hrQ⟩
        rcases hzK with h | ⟨r', hr', he⟩
        · exact Or.inl h.1
        · rw [← hιi he]
          exact hr'.1
      have := hconst r hrP
      simp only [n] at this
      linear_combination this
  have hUc : IsCompact (K ∪ I) := hKc.union hIc
  have hy₁U : y₁ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₁ h
    · exact hy₁L r h
  have hy₂U : y₂ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₂ h
    · exact hy₂L r h
  have heq := component_eq_of_hasLogOn hUc hy₁U hy₂U (hlog.inv.congr fun z _ =>
      by simp only [f, inv_div])
  have hin₂ : y₂ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := heq ▸ mem_connectedComponentIn hy₂U
  have hin₁ : y₁ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := mem_connectedComponentIn hy₁U
  have hCpre : IsPreconnected (connectedComponentIn (K ∪ I)ᶜ y₁) :=
      isPreconnected_connectedComponentIn
  have hsph : ∀ z, ‖z‖ = R → z ∈ K := fun z hz => Or.inl ⟨fun hzW => (hRW z hzW).ne hz, by
    refine mem_closedBall_zero_iff.mpr ?_
    rw [hz]
    linarith [norm_nonneg (ι 0)]⟩
  have hCball : ∀ z ∈ connectedComponentIn (K ∪ I)ᶜ y₁, ‖z‖ < R := by
    intro z hz
    by_contra hc
    obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball (0 : ℂ) R) hCpre
      ⟨y₁, hin₁, mem_ball_zero_iff.mpr (hRW _ (hGW hy₁))⟩
      ⟨z, hz, fun h => hc (mem_ball_zero_iff.mp h)⟩
    have hwn : ‖w‖ = R := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw2)
    exact connectedComponentIn_subset _ _ hw1 (Or.inl (hsph w hwn))
  obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := {z | ℓ z < t}) hCpre
    ⟨y₁, hin₁, show ℓ y₁ < t by linarith⟩ ⟨y₂, hin₂, fun h => by
      have : ℓ y₂ < t := h
      linarith⟩
  have hwt : ℓ w = t := frontier_lt_subset_eq hℓ continuous_const hw2
  obtain ⟨r, rfl⟩ := hline w hwt
  have hrN : |r| ≤ N := by
    have h3 := hCball _ hw1
    have h4 := hnorm_ge r
    linarith
  exact connectedComponentIn_subset _ _ hw1 (Or.inr ⟨r, abs_le.mp hrN, rfl⟩)

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Mesh.lean line 21
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric Complex


/-- Disjoint segments of a line that lie inside `G` or outside it can be cut one after the other. -/
theorem tree_segments {ι : ℝ → ℂ} (hι : Isometry ι) (L : List (ℝ × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → (∀ x ∈ L, x.1 < x.2) →
      L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) →
      (∀ x ∈ L, ι x.1 ∉ inner G ∧ ι x.2 ∉ inner G) →
      (∀ x ∈ L, ι '' Ioo x.1 x.2 ⊆ inner G ∨ Disjoint (ι '' Ioo x.1 x.2) (inner G)) →
      CutTree (fun U => ∀ x ∈ L, Disjoint (ι '' Ioo x.1 x.2) U) G := by
  induction L with
  | nil =>
    intro G _ _ _ _ _
    exact .leaf (by simp)
  | cons x L ih =>
    intro G hG hlt hpair hend hside
    obtain ⟨φ⟩ := id hG
    have J := isJordanParts φ
    have hanti : ∀ {U V : Set ℂ}, U ⊆ V → Disjoint (ι '' Ioo x.1 x.2) V →
        Disjoint (ι '' Ioo x.1 x.2) U := fun h hd => hd.mono_right h
    have hmap : ∀ {H : Set ℂ}, Nonempty (Circle ≃ₜ H) →
        CutTree (fun U => Disjoint (ι '' Ioo x.1 x.2) U ∧ ∀ y ∈ L, Disjoint (ι '' Ioo y.1 y.2) U) H
            →
        CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) H := fun hH t =>
      t.map hH fun H' _ hp y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hp.1
        · exact hp.2 y hy
    have hxlt := hlt x (List.mem_cons_self)
    have hrest : ∀ y ∈ L, y ∈ x :: L := fun y hy => List.mem_cons_of_mem _ hy
    obtain ⟨hpx, hpL⟩ := List.pairwise_cons.mp hpair
    rcases hside x List.mem_cons_self with hin | hout
    · -- Cut along the segment.
      let e : unitInterval → ℂ := fun s => ι (x.1 + (x.2 - x.1) * s)
      have hgap : 0 < x.2 - x.1 := by linarith [hxlt]
      have hec : Continuous e := hι.continuous.comp (by fun_prop)
      have hei : Function.Injective e := fun s s' h => by
        have h1 := hι.injective h
        exact Subtype.ext (mul_left_cancel₀ hgap.ne' (add_left_cancel h1))
      have he0 : e 0 = ι x.1 := by simp [e]
      have he1 : e 1 = ι x.2 := by simp [e]
      have hmemIcc : ∀ s : unitInterval, x.1 + (x.2 - x.1) * s ∈ Icc x.1 x.2 := fun s => by
        have h0 : 0 ≤ (s : ℝ) := s.2.1
        have h1 : (s : ℝ) ≤ 1 := s.2.2
        constructor <;> nlinarith
      have hrange : range e = ι '' Icc x.1 x.2 := by
        ext z
        constructor
        · rintro ⟨s, rfl⟩
          exact ⟨_, hmemIcc s, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨(r - x.1) / (x.2 - x.1), div_nonneg (by linarith [hr.1]) hgap.le,
            (div_le_one hgap).mpr (by linarith [hr.2])⟩, ?_⟩
          simp only [e]
          rw [mul_div_cancel₀ _ hgap.ne']
          congr 1
          ring
      have hend' : ∀ r ∈ Icc x.1 x.2, ι r ∉ inner G → ι r ∈ G := by
        intro r hr hrn
        have h3 : ι r ∈ closure (ι '' Ioo x.1 x.2) := by
          have h4 : r ∈ closure (Ioo x.1 x.2) := by rw [closure_Ioo hxlt.ne]; exact hr
          exact image_closure_subset_closure_image hι.continuous ⟨r, h4, rfl⟩
        have h6 := closure_mono hin h3
        rw [J.closure_inner] at h6
        exact h6.resolve_left hrn
      have hx12 := hend x List.mem_cons_self
      have h0G : e 0 ∈ G := he0 ▸ hend' _ ⟨le_rfl, hxlt.le⟩ hx12.1
      have h1G : e 1 ∈ G := he1 ▸ hend' _ ⟨hxlt.le, le_rfl⟩ hx12.2
      have hne : e 0 ≠ e 1 := fun h => by
        have := hei h
        exact absurd (congrArg Subtype.val this) (by simp)
      have hinside : ∀ s, s ≠ 0 → s ≠ 1 → e s ∈ inner G := by
        intro s h0 h1
        have h0' : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => h0 (Subtype.ext h.symm)
        have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h)
        refine hin ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> nlinarith
      obtain ⟨a, b, hc⟩ := exists_isCut φ ⟨hec, hei⟩ hne h0G h1G hinside
      have hT := hc.isTheta J
      have hsplit : ∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G →
          ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∨ ι '' Ioo y.1 y.2 ⊆ inner (side b e) := by
        intro y hy hyin
        have hdisj : Disjoint (ι '' Ioo y.1 y.2) (range e) := by
          rw [hrange]
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', he⟩
          have hrr : r' = r := hι.injective he
          subst hrr
          rcases eq_or_lt_of_le hr'.1 with h | h
          · exact hx12.1 (h ▸ hyin ⟨_, hr, rfl⟩)
          · rcases eq_or_lt_of_le hr'.2 with h' | h'
            · exact hx12.2 (h' ▸ hyin ⟨_, hr, rfl⟩)
            · exact Set.disjoint_left.mp (hpx y hy) ⟨h, h'⟩ hr
        have hsub : ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∪ inner (side b e) := by
          rw [← hT.inner_sdiff]
          exact fun z hz => ⟨hyin hz, Set.disjoint_left.mp hdisj hz⟩
        have hpre : IsPreconnected (ι '' Ioo y.1 y.2) :=
          isPreconnected_Ioo.image _ hι.continuous.continuousOn
        have hJa := hT.parts₁
        have hJb := hT.parts₂
        by_cases hemp : (ι '' Ioo y.1 y.2 ∩ inner (side a e)).Nonempty
        · exact Or.inl (hpre.subset_left_of_subset_union hJa.isOpen_inner hJb.isOpen_inner
            hT.disjoint_inner hsub hemp)
        · right
          intro z hz
          exact (hsub hz).resolve_left fun hz' => hemp ⟨z, hz, hz'⟩
      have hchild : ∀ {c : unitInterval → ℂ} {d : unitInterval → ℂ}, IsCut G c d e →
          (∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G → ι '' Ioo y.1 y.2 ⊆ inner (side c e) ∨
            ι '' Ioo y.1 y.2 ⊆ inner (side d e)) →
          (Disjoint (inner (side c e)) (inner (side d e))) →
          CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) (side c e) := by
        intro c d hcd hsp hdj
        have hsub' := (hcd.inner_side_subset J).1
        have hoa := hcd.oArc_side
        have ht := ih (side c e) hoa (fun y hy => hlt y (hrest y hy)) hpL
          (fun y hy => ⟨fun h => (hend y (hrest y hy)).1 (hsub' h),
            fun h => (hend y (hrest y hy)).2 (hsub' h)⟩)
          (fun y hy => by
            rcases hside y (hrest y hy) with h | h
            · rcases hsp y hy h with h' | h'
              · exact Or.inl h'
              · right
                exact (Set.disjoint_of_subset_left h' hdj.symm)
            · exact Or.inr (h.mono_right hsub'))
        refine hmap hoa (ht.strengthen hanti hoa ?_)
        refine Set.disjoint_left.mpr fun z hz hzin => ?_
        have hzr : z ∈ range e := by
          rw [hrange]
          obtain ⟨r, hr, rfl⟩ := hz
          exact ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
        exact hzin.1 (Or.inr hzr)
      refine .node hc (hchild hc hsplit hT.disjoint_inner)
        (hchild hc.symm (fun y hy h => (hsplit y hy h).symm) hT.disjoint_inner.symm)
    · have ht := ih G hG (fun y hy => hlt y (hrest y hy)) hpL (fun y hy => hend y (hrest y hy))
        (fun y hy => hside y (hrest y hy))
      exact hmap hG (ht.strengthen hanti hG hout)

/-- Cutting along the long segments of a line leaves pieces on one side of it, up to a margin. -/
theorem line_tree {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) {ι : ℝ → ℂ} (hι : Isometry ι)
    {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ} (hline : ∀ z, ℓ z = t → z ∈ range ι)
    (hℓι : ∀ r, ℓ (ι r) = t) (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) :
    CutTree (fun U => ∀ y₁ ∈ U, ∀ y₂ ∈ U, ℓ y₁ < t - ρ → ℓ y₂ ≤ t + ρ) F := by
  classical
  have J := isJordanParts φ
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_small_arc φ hρ
  set δ := min δ₀ ρ with hδ
  have hδpos : 0 < δ := lt_min hδ₀ hρ
  set V := ι ⁻¹' inner F with hV
  have hVb : Bornology.IsBounded V := by
    obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + ‖ι 0‖)).subset fun r hr => ?_
    have h3 : ‖ι r‖ < R := mem_ball_zero_iff.mp (hR hr)
    have h4 := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hι.dist_eq, Real.dist_eq, sub_zero] at h4
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  obtain ⟨N, hN⟩ := hVb.subset_closedBall 0
  let C : Set (ℝ × ℝ) := {x | Ioo x.1 x.2 ⊆ V ∧ x.1 ∉ V ∧ x.2 ∉ V ∧ δ ≤ x.2 - x.1}
  let κ : ℝ × ℝ → ℤ := fun x => ⌊2 * x.1 / δ⌋ + 1
  have hpoint : ∀ x ∈ C, (κ x : ℝ) * δ / 2 ∈ Ioo x.1 x.2 := by
    intro x hx
    have h1 := Int.floor_le (2 * x.1 / δ)
    have h2 := Int.lt_floor_add_one (2 * x.1 / δ)
    have h3 : (⌊2 * x.1 / δ⌋ : ℝ) * δ ≤ 2 * x.1 := by
      rwa [le_div_iff₀ hδpos] at h1
    have h4 : 2 * x.1 < ((⌊2 * x.1 / δ⌋ : ℝ) + 1) * δ := by
      rwa [div_lt_iff₀ hδpos] at h2
    have h5 := hx.2.2.2
    simp only [κ]
    push_cast
    constructor <;> nlinarith
  have hfin : C.Finite := by
    set K : ℤ := ⌈2 * N / δ⌉ + 1 with hK
    refine Set.Finite.of_injOn (f := κ) (t := Icc (-K) K) ?_ ?_ (Set.finite_Icc _ _)
    · intro x hx
      have h1 : (κ x : ℝ) * δ / 2 ∈ V := hx.1 (hpoint x hx)
      have h2 := hN h1
      rw [mem_closedBall, Real.dist_eq, sub_zero] at h2
      have h3 := abs_le.mp h2
      have h4 := Int.le_ceil (2 * N / δ)
      have h5 : 2 * N ≤ (⌈2 * N / δ⌉ : ℝ) * δ := by rwa [div_le_iff₀ hδpos] at h4
      have h6 : (κ x : ℝ) ≤ K := by
        have : (κ x : ℝ) * δ ≤ (K : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.2]
        exact le_of_mul_le_mul_right this hδpos
      have h7 : (-K : ℝ) ≤ κ x := by
        have : (-(K : ℝ)) * δ ≤ (κ x : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.1]
        exact le_of_mul_le_mul_right this hδpos
      exact ⟨by exact_mod_cast h7, by exact_mod_cast h6⟩
    · intro x hx y hy hxy
      have hp := hpoint x hx
      have hp' := hpoint y hy
      rw [show (κ x : ℝ) = κ y by rw [hxy]] at hp
      obtain ⟨h1, h2⟩ := interval_unique hx.1 hy.1 hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1 hp hp'
      exact Prod.ext h1 h2
  let L : List (ℝ × ℝ) := hfin.toFinset.toList
  have hL : ∀ x, x ∈ L ↔ x ∈ C := fun x => by simp [L]
  have hlt : ∀ x ∈ L, x.1 < x.2 := fun x hx => by
    have := ((hL x).mp hx).2.2.2
    linarith
  have hpair : L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) := by
    refine (hfin.toFinset.nodup_toList).imp_of_mem ?_
    intro x y hx hy hne
    have hx' := (hL x).mp hx
    have hy' := (hL y).mp hy
    refine Set.disjoint_left.mpr fun r h1 h2 => hne ?_
    obtain ⟨h3, h4⟩ := interval_unique hx'.1 hy'.1 hx'.2.1 hx'.2.2.1 hy'.2.1 hy'.2.2.1 h1 h2
    exact Prod.ext h3 h4
  have ht := tree_segments hι L F ⟨φ⟩ hlt hpair
    (fun x hx => ⟨((hL x).mp hx).2.1, ((hL x).mp hx).2.2.1⟩)
    (fun x hx => Or.inl (image_subset_iff.mpr ((hL x).mp hx).1))
  have hanti : ∀ {U W : Set ℂ}, U ⊆ W → W ⊆ inner F → U ⊆ inner F := fun h h' => h.trans h'
  refine (ht.strengthen hanti ⟨φ⟩ Subset.rfl).map ⟨φ⟩ fun G hG hp y₁ hy₁ y₂ hy₂ h1 => ?_
  obtain ⟨ψ⟩ := hG
  by_contra hc
  rw [not_le] at hc
  refine no_cross φ hρ (min_le_right _ _) (fun u hu v hv huv => hsmall u hu v hv
    (lt_of_lt_of_le huv (min_le_left _ _))) hι hℓ hline hℓι hlip
    (isJordanParts ψ).isConnected_inner.isPreconnected hp.1 ?_ hy₁ hy₂ h1 hc
  intro a b hsub ha hb hl r hr hrG
  have hx : (a, b) ∈ L := (hL _).mpr ⟨hsub, ha, hb, hl⟩
  exact Set.disjoint_left.mp (hp.2 _ hx) ⟨r, hr, rfl⟩ hrG

/-- The two kinds of lines of the grid. -/
private def lineMap (b : Bool) (t r : ℝ) : ℂ := if b then ⟨t, r⟩ else ⟨r, t⟩

private def lineCoord (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

private theorem isometry_lineMap (b : Bool) (t : ℝ) : Isometry (lineMap b t) := by
  refine Isometry.of_dist_eq fun r s => ?_
  cases b
  · simp only [lineMap, Bool.false_eq_true, ite_false]
    exact Complex.dist_of_im_eq (z := ⟨r, t⟩) (w := ⟨s, t⟩) rfl
  · simp only [lineMap, ite_true]
    exact Complex.dist_of_re_eq (z := ⟨t, r⟩) (w := ⟨t, s⟩) rfl

private theorem lineCoord_lip (b : Bool) (t : ℝ) (z : ℂ) (r : ℝ) :
    |lineCoord b z - t| ≤ dist z (lineMap b t r) := by
  rw [dist_eq_norm]
  cases b
  · simpa [lineCoord, lineMap] using Complex.abs_im_le_norm (z - ⟨r, t⟩)
  · simpa [lineCoord, lineMap] using Complex.abs_re_le_norm (z - ⟨t, r⟩)

private theorem tree_lines (ρ : ℝ) (hρ : 0 < ρ) (Ls : List (Bool × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree (fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ) G := by
  induction Ls with
  | nil =>
    intro G _
    exact .leaf (by simp)
  | cons p Ls ih =>
    intro G hG
    obtain ⟨φ⟩ := id hG
    have hc : Continuous (lineCoord p.1) := by
      cases hb : p.1
      · exact Complex.continuous_im
      · exact Complex.continuous_re
    have ht := line_tree (t := p.2) φ hρ (isometry_lineMap p.1 p.2) hc
      (fun z hz => by
        cases hb : p.1
        · simp only [hb, lineCoord, Bool.false_eq_true, ite_false] at hz
          refine ⟨z.re, ?_⟩
          simp only [lineMap, Bool.false_eq_true, ite_false]
          exact Complex.ext rfl hz.symm
        · simp only [hb, lineCoord, ite_true] at hz
          refine ⟨z.im, ?_⟩
          simp only [lineMap, ite_true]
          exact Complex.ext hz.symm rfl)
      (fun r => by
        cases hb : p.1 <;> simp [lineCoord, lineMap])
      (lineCoord_lip p.1 p.2)
    have hbound := ht.bind (P := fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ)
      (fun h hq y₁ h1 y₂ h2 => hq y₁ (h h1) y₂ (h h2)) hG ih
    refine hbound.map hG fun H _ hp q hq => ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.1
    · exact hp.2 q hq

/-- **Small pieces.** Every Jordan domain can be cut into pieces of diameter below `ε` by a finite
tree of cuts. -/
theorem cutTree_small {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) {ε : ℝ} (hε : 0 < ε) :
    CutTree (fun U => ∀ x ∈ U, ∀ y ∈ U, dist x y < ε) F := by
  classical
  obtain ⟨φ⟩ := id hF
  have J := isJordanParts φ
  obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
  set η := ε / 8 with hη
  have hηpos : 0 < η := by positivity
  set K : ℤ := ⌈R / η⌉ + 3 with hK
  let Ls : List (Bool × ℝ) := (Finset.Icc (-K) K).toList.flatMap fun k =>
    [(true, (k : ℝ) * η), (false, (k : ℝ) * η)]
  have hLs : ∀ (b : Bool) (k : ℤ), k ∈ Icc (-K) K → (b, (k : ℝ) * η) ∈ Ls := by
    intro b k hk
    refine List.mem_flatMap.mpr ⟨k, by simpa using hk, ?_⟩
    cases b <;> simp
  have ht := tree_lines η hηpos Ls F hF
  refine ((ht.strengthen (Q := fun U => U ⊆ inner F) (fun h h' => h.trans h') hF
    Subset.rfl)).map hF fun G _ hp x hx y hy => ?_
  -- In each direction the two points are close.
  have hclose : ∀ (b : Bool) (x y : ℂ), x ∈ inner G → y ∈ inner G →
      lineCoord b y - lineCoord b x ≤ 3 * η := by
    intro b x y hx hy
    by_contra hc
    rw [not_le] at hc
    set A := lineCoord b x with hA
    have hxn : ‖x‖ < R := mem_ball_zero_iff.mp (hR (hp.1 hx))
    have hAabs : |A| < R := by
      refine lt_of_le_of_lt ?_ hxn
      cases b
      · exact Complex.abs_im_le_norm x
      · exact Complex.abs_re_le_norm x
    set k : ℤ := ⌊(A + η) / η⌋ + 1 with hkdef
    have h1 := Int.floor_le ((A + η) / η)
    have h2 := Int.lt_floor_add_one ((A + η) / η)
    have h3 : (⌊(A + η) / η⌋ : ℝ) * η ≤ A + η := by rwa [le_div_iff₀ hηpos] at h1
    have h4 : A + η < ((⌊(A + η) / η⌋ : ℝ) + 1) * η := by rwa [div_lt_iff₀ hηpos] at h2
    have hkc : (k : ℝ) = (⌊(A + η) / η⌋ : ℝ) + 1 := by rw [hkdef]; push_cast; ring
    have h5 : A + η < (k : ℝ) * η := by rw [hkc]; exact h4
    have h6 : (k : ℝ) * η ≤ A + 2 * η := by rw [hkc]; nlinarith
    have hRK := Int.le_ceil (R / η)
    have hRK' : R ≤ (⌈R / η⌉ : ℝ) * η := by rwa [div_le_iff₀ hηpos] at hRK
    have hKη : (K : ℝ) * η = (⌈R / η⌉ : ℝ) * η + 3 * η := by rw [hK]; push_cast; ring
    have hAb := abs_lt.mp hAabs
    have hkU : k ≤ K := by
      have : (k : ℝ) * η ≤ (K : ℝ) * η := by rw [hKη]; linarith [hAb.2]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkL : -K ≤ k := by
      have : (-(K : ℝ)) * η ≤ (k : ℝ) * η := by
        have : (-(K : ℝ)) * η = -((K : ℝ) * η) := by ring
        rw [this, hKη]
        linarith [hAb.1]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkey := hp.2 (b, (k : ℝ) * η) (hLs b k ⟨hkL, hkU⟩) x hx y hy (by simp only; linarith)
    simp only at hkey
    linarith
  have hre : |x.re - y.re| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose true x y hx hy
    simp only [lineCoord, ite_true] at this
    linarith, by
    have := hclose true y x hy hx
    simp only [lineCoord, ite_true] at this
    linarith⟩
  have him : |x.im - y.im| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose false x y hx hy
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith, by
    have := hclose false y x hy hx
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith⟩
  rw [dist_eq_norm]
  have hn := Complex.norm_le_abs_re_add_abs_im (x - y)
  simp only [Complex.sub_re, Complex.sub_im] at hn
  rw [hη] at hre him
  linarith

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/DomainPair.lean line 22
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric


/-- `h` and `k` are inverse homeomorphisms between `F` and `F'`. -/
def BdMatch (F F' : Set ℂ) (h k : ℂ → ℂ) : Prop :=
  MapsTo h F F' ∧ MapsTo k F' F ∧ LeftInvOn k h F ∧ RightInvOn k h F' ∧
    ContinuousOn h F ∧ ContinuousOn k F'

theorem BdMatch.symm {F F' : Set ℂ} {h k : ℂ → ℂ} (m : BdMatch F F' h k) : BdMatch F' F k h :=
  ⟨m.2.1, m.1, m.2.2.2.1, m.2.2.1, m.2.2.2.2.2, m.2.2.2.2.1⟩

theorem BdMatch.congr {F F' : Set ℂ} {h k h' k' : ℂ → ℂ} (m : BdMatch F F' h k) (e : EqOn h' h F)
    (e' : EqOn k' k F') : BdMatch F F' h' k' := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := m
  refine ⟨fun x hx => e hx ▸ m1 hx, fun x hx => e' hx ▸ m2 hx, ?_, ?_, m5.congr e, m6.congr e'⟩
  · intro x hx
    show k' (h' x) = x
    rw [e hx, e' (m1 hx)]
    exact m3 hx
  · intro x hx
    show h' (k' x) = x
    rw [e' hx, e (m2 hx)]
    exact m4 hx

/-- An injective path has a continuous inverse on its range. -/
theorem IsArcMap.exists_inv {e : unitInterval → ℂ} (he : IsArcMap e) :
    ∃ ι : ℂ → unitInterval, (∀ t, ι (e t) = t) ∧ ContinuousOn ι (range e) := by
  classical
  have hemb := (he.1.isClosedEmbedding he.2).isEmbedding
  let E := hemb.toHomeomorph
  refine ⟨fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0, fun t => ?_, ?_⟩
  · have hm : e t ∈ range e := ⟨t, rfl⟩
    simp only [hm, dite_true]
    exact E.symm_apply_apply t
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range e).domRestrict (fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0) =
        fun z : range e => E.symm z := by
      ext z
      simp [Set.domRestrict, z.2]
    rw [this]
    exact E.symm.continuous

/-- Two arcs with values prescribed along them give a homeomorphism of their unions. -/
theorem bdMatch_of_arcs {c e c' e' : unitInterval → ℂ} (hc : IsArcMap c) (he : IsArcMap e) (hc' : IsArcMap c')
    (he' : IsArcMap e') {h k : ℂ → ℂ} (h1 : ∀ s, h (c s) = c' s) (h2 : ∀ s, h (e s) = e' s)
    (k1 : ∀ s, k (c' s) = c s) (k2 : ∀ s, k (e' s) = e s) :
    BdMatch (range c ∪ range e) (range c' ∪ range e') h k := by
  have hclosed : ∀ {d : unitInterval → ℂ}, IsArcMap d → IsClosed (range d) := fun hd =>
    (isCompact_range hd.1).isClosed
  have hcont : ∀ {d d' : unitInterval → ℂ} {f : ℂ → ℂ}, IsArcMap d → IsArcMap d' → (∀ s, f (d s) = d' s) →
      ContinuousOn f (range d) := by
    intro d d' f hd hd' hf
    obtain ⟨ι, hι, hιc⟩ := hd.exists_inv
    refine (hd'.1.comp_continuousOn hιc).congr ?_
    rintro _ ⟨s, rfl⟩
    change f (d s) = d' (ι (d s))
    rw [hι, hf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (h1 s).symm⟩
    · exact Or.inr ⟨s, (h2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (k1 s).symm⟩
    · exact Or.inr ⟨s, (k2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show k (h (c s)) = c s
      rw [h1, k1]
    · show k (h (e s)) = e s
      rw [h2, k2]
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show h (k (c' s)) = c' s
      rw [k1, h1]
    · show h (k (e' s)) = e' s
      rw [k2, h2]
  · exact (hcont hc hc' h1).union_of_isClosed (hcont he he' h2) (hclosed hc) (hclosed he)
  · exact (hcont hc' hc k1).union_of_isClosed (hcont he' he k2) (hclosed hc') (hclosed he')

/-- The state of the construction, for fixed outer curves and boundary maps. -/
structure IsPairing (F₀ F₀' : Set ℂ) (h₀ k₀ : ℂ → ℂ) (S : Set (Set ℂ × Set ℂ)) (h k : ℂ → ℂ) :
    Prop where
  fin : S.Finite
  oarc : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.1)
  oarc' : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.2)
  bd : ∀ q ∈ S, BdMatch q.1 q.2 h k
  cov : ⋃ q ∈ S, closedInner q.1 = closedInner F₀
  cov' : ⋃ q ∈ S, closedInner q.2 = closedInner F₀'
  meet : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.1 ∩ closedInner q'.1 ⊆ q.1 ∩ q'.1
  meet' : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.2 ∩ closedInner q'.2 ⊆ q.2 ∩ q'.2
  top : ∀ q ∈ S, closedInner q.1 ∩ F₀ ⊆ q.1
  top' : ∀ q ∈ S, closedInner q.2 ∩ F₀' ⊆ q.2
  ext : EqOn h h₀ F₀
  ext' : EqOn k k₀ F₀'

variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ} {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}

/-- The state seen from the other side. -/
theorem IsPairing.swap (P : IsPairing F₀ F₀' h₀ k₀ S h k) :
    IsPairing F₀' F₀ k₀ h₀ (Prod.swap '' S) k h := by
  refine ⟨P.fin.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.ext', P.ext⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact (P.bd q hq).symm
  · rw [biUnion_image]
    exact P.cov'
  · rw [biUnion_image]
    exact P.cov
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet' q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top q hq

/-- The closed domain of a side of a cut lies in the closed domain, and the sides fill it. -/
theorem IsCut.closedInner_facts {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e)
    (J : IsJordanParts F) :
    closedInner (side a e) ∪ closedInner (side b e) = closedInner F ∧
    closedInner (side a e) ⊆ closedInner F ∧ closedInner (side b e) ⊆ closedInner F ∧
    closedInner (side a e) ∩ closedInner (side b e) ⊆ range e ∧
    closedInner (side a e) ∩ F ⊆ range a ∧ closedInner (side b e) ∩ F ⊆ range b := by
  have T := c.isTheta J
  have hrange : range e ⊆ closedInner F := by
    rintro _ ⟨t, rfl⟩
    by_cases h0 : t = 0
    · exact Or.inr (by rw [h0, ← c.a_zero]; exact c.a_mem 0)
    · by_cases h1 : t = 1
      · exact Or.inr (by rw [h1, ← c.a_one]; exact c.a_mem 1)
      · exact Or.inl (c.inside t h0 h1)
  have hsub : ∀ {d : unitInterval → ℂ}, (range d ⊆ F) → inner (side d e) ⊆ inner F →
      closedInner (side d e) ⊆ closedInner F := by
    intro d hd hin z hz
    rcases hz with hz | hz | hz
    · exact Or.inl (hin hz)
    · exact Or.inr (hd hz)
    · exact hrange hz
  have ha : range a ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.a_mem s
  have hb : range b ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.b_mem s
  have h1 := hsub ha T.inner_subset₁
  have h2 := hsub hb T.symm.inner_subset₁
  have hnotF : ∀ {d : unitInterval → ℂ} {z : ℂ}, z ∈ closedInner (side d e) → z ∈ F → z ∉ inner (side d e) →
      z ∈ range d ∨ z ∈ range e := fun hz _ hn => hz.resolve_left hn
  refine ⟨?_, h1, h2, ?_, ?_, ?_⟩
  · refine Subset.antisymm (union_subset h1 h2) ?_
    intro z hz
    by_cases hze : z ∈ range e
    · exact Or.inl (Or.inr (Or.inr hze))
    rcases hz with hz | hz
    · have hmem : z ∈ inner F \ range e := ⟨hz, hze⟩
      rw [T.inner_sdiff] at hmem
      rcases hmem with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
    · rw [← c.union] at hz
      rcases hz with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inl h'))
  · rintro z ⟨hz1, hz2⟩
    rcases hz1 with hz1 | hz1 | hz1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd hz2 (Set.disjoint_left.mp T.disjoint_inner hz1)
      · exact absurd (hb hz2) (Set.disjoint_left.mp T.inner_disjoint_F hz1)
      · exact absurd (Or.inr hz2) hz1.1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd (ha hz1) (Set.disjoint_left.mp T.symm.inner_disjoint_F hz2)
      · rcases c.meet _ _ (show a (Classical.choose hz1) = b (Classical.choose hz2) by
          rw [Classical.choose_spec hz1, Classical.choose_spec hz2]) with ⟨h3, -⟩ | ⟨h3, -⟩
        · refine ⟨0, ?_⟩
          rw [← c.a_zero, ← h3, Classical.choose_spec hz1]
        · refine ⟨1, ?_⟩
          rw [← c.a_one, ← h3, Classical.choose_spec hz1]
      · exact hz2
    · exact hz1
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.a_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.a_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.symm.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.b_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.b_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)

/-- The side of a cut meets an outside set only on the side. -/
theorem IsCut.meet_side {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F)
    {G : Set ℂ} (hG : closedInner F ∩ closedInner G ⊆ F ∩ G) :
    closedInner (side a e) ∩ closedInner G ⊆ side a e ∩ G := by
  obtain ⟨-, h1, -, -, h5, -⟩ := c.closedInner_facts J
  rintro z ⟨hz1, hz2⟩
  have hz := hG ⟨h1 hz1, hz2⟩
  exact ⟨Or.inl (h5 ⟨hz1, hz.1⟩), hz.2⟩

theorem IsCut.meet_sides {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F) :
    closedInner (side a e) ∩ closedInner (side b e) ⊆ side a e ∩ side b e := by
  obtain ⟨-, -, -, h4, -, -⟩ := c.closedInner_facts J
  exact fun z hz => ⟨Or.inr (h4 hz), Or.inr (h4 hz)⟩

theorem IsCut.mem_range_of_mem {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) {z : ℂ} (hz : z ∈ F)
    (he : z ∈ range e) : z = e 0 ∨ z = e 1 := by
  obtain ⟨t, rfl⟩ := he
  by_cases h0 : t = 0
  · left
    rw [h0]
  · by_cases h1 : t = 1
    · right
      rw [h1]
    · exact absurd hz (c.e_notMem h0 h1)

/-- The cut of one pair of a state, in terms of the maps. -/
theorem IsPairing.cut (P : IsPairing F₀ F₀' h₀ k₀ S h k) {F F' : Set ℂ} (hq : (F, F') ∈ S)
    {a b e : unitInterval → ℂ} (c : IsCut F a b e) :
    ∃ (e' : unitInterval → ℂ) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀
      (insert (side a e, side (h ∘ a) e') (insert (side b e, side (h ∘ b) e') (S \ {(F, F')})))
      h' k' ∧
      closedInner (side (h ∘ a) e') ⊆ closedInner F' ∧ closedInner (side (h ∘ b) e') ⊆
          closedInner F' ∧
      (side a e, side (h ∘ a) e') ≠ (side b e, side (h ∘ b) e') ∧
      (side a e, side (h ∘ a) e') ∉ S \ {(F, F')} ∧ (side b e, side (h ∘ b) e') ∉ S \ {(F, F')} :=
          by
  classical
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := P.bd _ hq
  obtain ⟨φ⟩ := P.oarc _ hq
  obtain ⟨φ'⟩ := P.oarc' _ hq
  simp only at m1 m2 m3 m4 m5 m6 φ φ'
  have J := isJordanParts φ
  have J' := isJordanParts φ'
  have harc : ∀ {d : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → IsArcMap (h ∘ d) := by
    intro d hd hmem
    refine ⟨m5.comp_continuous hd.1 hmem, fun s s' he => hd.2 ?_⟩
    have := congrArg k he
    simp only [Function.comp] at this
    rwa [m3 (hmem s), m3 (hmem s')] at this
  have hae : ∀ s, a s ∈ F := c.a_mem
  have hbe : ∀ s, b s ∈ F := c.b_mem
  have he0 : e 0 ∈ F := c.a_zero ▸ hae 0
  have he1 : e 1 ∈ F := c.a_one ▸ hae 1
  have hne' : h (e 0) ≠ h (e 1) := fun he => c.ne (by
    have := congrArg k he
    rwa [m3 he0, m3 he1] at this)
  obtain ⟨x', hx'⟩ := J'.isConnected_inner.nonempty
  have hx'F : x' ∉ F' := hx'.1
  obtain ⟨e', he'c, he'i, he'0, he'1, he'in⟩ := exists_crossCut φ' hx'F (m1 he0) (m1 he1) hne'
  have he'inner : ∀ t, t ≠ 0 → t ≠ 1 → e' t ∈ inner F' := fun t h0 h1 =>
    J'.subset_inner isPreconnected_connectedComponentIn
      (Set.disjoint_left.mpr fun z hz hzF => connectedComponentIn_subset F'ᶜ x' hz hzF)
      ⟨x', mem_connectedComponentIn hx'F, hx'⟩ (he'in t h0 h1)
  have he'arc : IsArcMap e' := ⟨he'c, he'i⟩
  have c' : IsCut F' (h ∘ a) (h ∘ b) e' := by
    refine ⟨harc c.arc_a hae, harc c.arc_b hbe, he'arc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, he'inner⟩
    · simp only [Function.comp, c.a_zero, he'0]
    · simp only [Function.comp, c.a_one, he'1]
    · simp only [Function.comp, c.b_zero, he'0]
    · simp only [Function.comp, c.b_one, he'1]
    · rw [he'0, he'1]
      exact hne'
    · ext w
      constructor
      · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
        · exact m1 (hae s)
        · exact m1 (hbe s)
      · intro hw
        have hkw : k w ∈ F := m2 hw
        rw [← c.union] at hkw
        rcases hkw with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact Or.inl ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
        · exact Or.inr ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
    · intro s t hst
      refine c.meet s t ?_
      have := congrArg k hst
      simp only [Function.comp] at this
      rwa [m3 (hae s), m3 (hbe t)] at this
  obtain ⟨ι, hι, -⟩ := c.arc_e.exists_inv
  obtain ⟨ι', hι', -⟩ := he'arc.exists_inv
  let H : ℂ → ℂ := fun z => if z ∈ range e then e' (ι z) else h z
  let K : ℂ → ℂ := fun w => if w ∈ range e' then e (ι' w) else k w
  have Hrange : ∀ t, H (e t) = e' t := fun t => by
    have : e t ∈ range e := ⟨t, rfl⟩
    simp only [H, this, ite_true, hι]
  have Krange : ∀ t, K (e' t) = e t := fun t => by
    have : e' t ∈ range e' := ⟨t, rfl⟩
    simp only [K, this, ite_true, hι']
  have HF : EqOn H h F := by
    intro z hz
    by_cases hze : z ∈ range e
    · rcases c.mem_range_of_mem hz hze with rfl | rfl
      · rw [Hrange, he'0]
      · rw [Hrange, he'1]
    · simp only [H, hze, ite_false]
  have KF : EqOn K k F' := by
    intro w hw
    by_cases hwe : w ∈ range e'
    · rcases c'.mem_range_of_mem hw hwe with rfl | rfl
      · rw [Krange, he'0, m3 he0]
      · rw [Krange, he'1, m3 he1]
    · simp only [K, hwe, ite_false]
  have hbdside : ∀ {d d' : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → d' = h ∘ d →
      BdMatch (side d e) (side d' e') H K := by
    rintro d _ hd hmem rfl
    refine bdMatch_of_arcs hd c.arc_e (harc hd hmem) he'arc (fun s => HF (hmem s)) Hrange
      (fun s => ?_) Krange
    change K (h (d s)) = d s
    rw [KF (m1 (hmem s))]
    exact m3 (hmem s)
  have hrangesub : range e ⊆ closedInner F := by
    obtain ⟨-, h1, -, -, -, -⟩ := c.closedInner_facts J
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hrangesub' : range e' ⊆ closedInner F' := by
    obtain ⟨-, h1, -, -, -, -⟩ := c'.closedInner_facts J'
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hother : ∀ {G : Set ℂ}, closedInner F ∩ G ⊆ F → EqOn H h G := by
    intro G hG z hz
    by_cases hze : z ∈ range e
    · exact HF (hG ⟨hrangesub hze, hz⟩)
    · simp only [H, hze, ite_false]
  have hother' : ∀ {G : Set ℂ}, closedInner F' ∩ G ⊆ F' → EqOn K k G := by
    intro G hG z hz
    by_cases hze : z ∈ range e'
    · exact KF (hG ⟨hrangesub' hze, hz⟩)
    · simp only [K, hze, ite_false]
  have hp1 : (F, F').1 = F := rfl
  have hsubq : ∀ q ∈ S \ {(F, F')}, closedInner F ∩ closedInner q.1 ⊆ F ∩ q.1 ∧
      closedInner F' ∩ closedInner q.2 ⊆ F' ∩ q.2 := by
    rintro q ⟨hqS, hne⟩
    have hne' : (F, F') ≠ q := fun he => hne he.symm
    exact ⟨P.meet _ hq q hqS hne', P.meet' _ hq q hqS hne'⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := c.closedInner_facts J
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := c'.closedInner_facts J'
  have T := c.isTheta J
  obtain ⟨z₁, hz₁⟩ := T.parts₁.isConnected_inner.nonempty
  obtain ⟨z₂, hz₂⟩ := T.parts₂.isConnected_inner.nonempty
  refine ⟨e', H, K, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g2, g3, ?_, ?_, ?_⟩
  · exact ((P.fin.subset sdiff_subset).insert _).insert _
  · rintro q (rfl | rfl | hq')
    · exact c.oArc_side
    · exact c.symm.oArc_side
    · exact P.oarc q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact c'.oArc_side
    · exact c'.symm.oArc_side
    · exact P.oarc' q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact hbdside c.arc_a hae rfl
    · exact hbdside c.arc_b hbe rfl
    · have hs := hsubq q hq'
      have hz1 : ∀ {G : Set ℂ} {Z : Set ℂ}, closedInner F ∩ closedInner Z ⊆ F ∩ Z → G ⊆ Z →
          closedInner F ∩ G ⊆ F := by
        intro G Z h1 h2 z hz
        exact (h1 ⟨hz.1, Or.inr (h2 hz.2)⟩).1
      have h3 : closedInner F ∩ q.1 ⊆ F := fun z hz => (hs.1 ⟨hz.1, Or.inr hz.2⟩).1
      have h4 : closedInner F' ∩ q.2 ⊆ F' := fun z hz => (hs.2 ⟨hz.1, Or.inr hz.2⟩).1
      exact (P.bd q hq'.1).congr (hother h3) (hother' h4)
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact f2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact f3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov.subset
    · rw [← P.cov]
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side a e) ∪ closedInner (side b e) := f1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact g2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact g3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov'.subset
    · rw [← P.cov']
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side (h ∘ a) e') ∪ closedInner (side (h ∘ b) e') := g1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c.meet_sides J
    · exact c.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm (side b e)]
      exact c.meet_sides J
    · exact absurd rfl hne
    · exact c.symm.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm q.1]
      exact c.meet_side J (hsubq _ hq1).1
    · rw [inter_comm, inter_comm q.1]
      exact c.symm.meet_side J (hsubq _ hq1).1
    · exact P.meet q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c'.meet_sides J'
    · exact c'.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm (side (h ∘ b) e')]
      exact c'.meet_sides J'
    · exact absurd rfl hne
    · exact c'.symm.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.meet_side J' (hsubq _ hq1).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.symm.meet_side J' (hsubq _ hq1).2
    · exact P.meet' q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (f5 ⟨hz1, P.top _ hq ⟨f2 hz1, hz2⟩⟩)
    · exact Or.inl (f6 ⟨hz1, P.top _ hq ⟨f3 hz1, hz2⟩⟩)
    · exact P.top q hq'.1 ⟨hz1, hz2⟩
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (g5 ⟨hz1, P.top' _ hq ⟨g2 hz1, hz2⟩⟩)
    · exact Or.inl (g6 ⟨hz1, P.top' _ hq ⟨g3 hz1, hz2⟩⟩)
    · exact P.top' q hq'.1 ⟨hz1, hz2⟩
  · refine (hother fun z hz => ?_).trans P.ext
    exact P.top _ hq ⟨hz.1, hz.2⟩
  · refine (hother' fun z hz => ?_).trans P.ext'
    exact P.top' _ hq ⟨hz.1, hz.2⟩
  · intro he
    have h1 : side a e = side b e := congrArg Prod.fst he
    have hin : z₁ ∈ inner (side b e) := h1 ▸ hz₁
    exact Set.disjoint_left.mp T.disjoint_inner hz₁ hin
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f2 (Or.inl hz₁), Or.inl hz₁⟩
    exact Set.disjoint_left.mp T.inner_disjoint_F hz₁ hz.1
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f3 (Or.inl hz₂), Or.inl hz₂⟩
    exact Set.disjoint_left.mp T.symm.inner_disjoint_F hz₂ hz.1

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/DomainHomeo.lean line 27
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric

variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ}

/-- Each pair of `S'` lies in a pair of `S`. -/
def Refines (S' S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S', ∃ r ∈ S, closedInner q.1 ⊆ closedInner r.1 ∧ closedInner q.2 ⊆ closedInner r.2

theorem Refines.trans {S₁ S₂ S₃ : Set (Set ℂ × Set ℂ)} (h : Refines S₁ S₂) (h' : Refines S₂ S₃) :
    Refines S₁ S₃ := by
  intro q hq
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  obtain ⟨s, hs, h3, h4⟩ := h' r hr
  exact ⟨s, hs, h1.trans h3, h2.trans h4⟩

theorem Refines.refl (S : Set (Set ℂ × Set ℂ)) : Refines S S :=
  fun q hq => ⟨q, hq, Subset.rfl, Subset.rfl⟩

theorem Refines.swap {S' S : Set (Set ℂ × Set ℂ)} (h : Refines S' S) :
    Refines (Prod.swap '' S') (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  exact ⟨_, ⟨r, hr, rfl⟩, h2, h1⟩

/-- Following a tree of cuts from one pair of a state. -/
theorem IsPairing.refine {P : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F) :
    ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k → ∀ {F' : Set ℂ},
      (F, F') ∈ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        (∀ q ∈ S, q ≠ (F, F') → q ∈ S') ∧
        ∀ q ∈ S', (q ∈ S ∧ q ≠ (F, F')) ∨
          (P (inner q.1) ∧ closedInner q.1 ⊆ closedInner F ∧ closedInner q.2 ⊆ closedInner F') := by
  induction ht with
  | @leaf F hp =>
    intro S h k P' F' hq
    refine ⟨S, h, k, P', fun q hq' _ => hq', fun q hq' => ?_⟩
    by_cases he : q = (F, F')
    · subst he
      exact Or.inr ⟨hp, Subset.rfl, Subset.rfl⟩
    · exact Or.inl ⟨hq', he⟩
  | @node F a b e c _ _ ih₁ ih₂ =>
    intro S h k P' F' hq
    obtain ⟨φ⟩ := P'.oarc _ hq
    have J := isJordanParts φ
    obtain ⟨e', h₁, k₁, P₁, g2, g3, hne, hn1, hn2⟩ := P'.cut hq c
    obtain ⟨-, f2, f3, -, -, -⟩ := c.closedInner_facts J
    obtain ⟨S₂, h₂, k₂, P₂, h21, h22⟩ := ih₁ P₁ (Or.inl rfl)
    have hb₂ : (side b e, side (h ∘ b) e') ∈ S₂ := h21 _ (Or.inr (Or.inl rfl)) (Ne.symm hne)
    obtain ⟨S₃, h₃, k₃, P₃, h31, h32⟩ := ih₂ P₂ hb₂
    refine ⟨S₃, h₃, k₃, P₃, ?_, ?_⟩
    · intro q hqS hqne
      have hq1 : q ∈ S \ {(F, F')} := ⟨hqS, hqne⟩
      refine h31 q (h21 q (Or.inr (Or.inr hq1)) fun he => hn1 (he ▸ hq1)) fun he => hn2 (he ▸ hq1)
    · intro q hqS
      rcases h32 q hqS with ⟨hq2, hne2⟩ | ⟨hp, h1, h2⟩
      · rcases h22 q hq2 with ⟨hq1, hne1⟩ | ⟨hp, h1, h2⟩
        · rcases hq1 with he | he | he
          · exact absurd he hne1
          · exact absurd he hne2
          · exact Or.inl he
        · exact Or.inr ⟨hp, h1.trans f2, h2.trans g2⟩
      · exact Or.inr ⟨hp, h1.trans f3, h2.trans g3⟩

/-- All left domains of a finite part of a state can be made small. -/
private theorem IsPairing.make_small_aux {ε : ℝ} (hε : 0 < ε) {T : Set (Set ℂ × Set ℂ)}
    (hT : T.Finite) : ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k →
      T ⊆ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        Refines S' S ∧ ∀ q ∈ S', q ∈ S \ T ∨ ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := by
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro S h k P _
    exact ⟨S, h, k, P, Refines.refl S, fun q hq => Or.inl ⟨hq, fun h => h⟩⟩
  | @insert p T hpT _ ih =>
    intro S h k P hsub
    have hpS : p ∈ S := hsub (mem_insert _ _)
    have hpS' : (p.1, p.2) ∈ S := hpS
    obtain ⟨S₁, h₁, k₁, P₁, h1, h2⟩ := P.refine (cutTree_small (P.oarc p hpS) hε) hpS'
    have hTS₁ : T ⊆ S₁ := fun q hq => h1 q (hsub (mem_insert_of_mem _ hq))
      (fun he => hpT (by
        have he' : q = p := he
        exact he' ▸ hq))
    obtain ⟨S₂, h₂, k₂, P₂, h3, h4⟩ := ih P₁ hTS₁
    refine ⟨S₂, h₂, k₂, P₂, h3.trans ?_, fun q hq => ?_⟩
    · intro q hq
      rcases h2 q hq with ⟨hqS, -⟩ | ⟨-, h5, h6⟩
      · exact ⟨q, hqS, Subset.rfl, Subset.rfl⟩
      · exact ⟨p, hpS, h5, h6⟩
    · rcases h4 q hq with ⟨hq1, hq2⟩ | hsm
      · rcases h2 q hq1 with ⟨hqS, hne⟩ | ⟨hp, -, -⟩
        · left
          refine ⟨hqS, ?_⟩
          rintro (he | he)
          · exact hne he
          · exact hq2 he
        · exact Or.inr hp
      · exact Or.inr hsm

/-- Two points of the closure of a set of small diameter are close. -/
private theorem dist_le_of_closure {U : Set ℂ} {ε : ℝ} (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y < ε)
    {x y : ℂ} (hx : x ∈ closure U) (hy : y ∈ closure U) : dist x y ≤ ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨x', hx', h1⟩ := Metric.mem_closure_iff.mp hx (η / 2) (half_pos hη)
  obtain ⟨y', hy', h2⟩ := Metric.mem_closure_iff.mp hy (η / 2) (half_pos hη)
  have h3 := hU x' hx' y' hy'
  have h4 := dist_triangle x x' y
  have h5 := dist_triangle x' y' y
  rw [dist_comm y' y] at h5
  linarith

/-- The diameters of the domains of a state are at most `ε`. -/
def Mesh (ε : ℝ) (S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S, (∀ x ∈ closedInner q.1, ∀ y ∈ closedInner q.1, dist x y ≤ ε) ∧
    ∀ x ∈ closedInner q.2, ∀ y ∈ closedInner q.2, dist x y ≤ ε

/-- A state can be refined to one of mesh at most `ε`. -/
theorem IsPairing.exists_mesh {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
      Refines S' S ∧ Mesh ε S' := by
  have hsmall : ∀ {G : Set ℂ}, Nonempty (Circle ≃ₜ G) →
      (∀ x ∈ inner G, ∀ y ∈ inner G, dist x y < ε) →
      ∀ x ∈ closedInner G, ∀ y ∈ closedInner G, dist x y ≤ ε := by
    rintro G ⟨φ⟩ hs x hx y hy
    have h1 : closedInner G = closure (inner G) := (isJordanParts φ).closure_inner.symm
    rw [h1] at hx hy
    exact dist_le_of_closure hs hx hy
  obtain ⟨S₁, h₁, k₁, P₁, r1, s1⟩ := P.make_small_aux hε P.fin Subset.rfl
  have hs1 : ∀ q ∈ S₁, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s1 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  obtain ⟨S₂, h₂, k₂, P₂, r2, s2⟩ := P₁.swap.make_small_aux hε P₁.swap.fin Subset.rfl
  have hs2 : ∀ q ∈ S₂, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s2 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  have P₃ := P₂.swap
  refine ⟨Prod.swap '' S₂, k₂, h₂, P₃, ?_, ?_⟩
  · refine Refines.trans ?_ r1
    have hsw := r2.swap
    rwa [image_image, show (fun x : Set ℂ × Set ℂ => Prod.swap (Prod.swap x)) = id from
      funext Prod.swap_swap, image_id] at hsw
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, hsmall (P₂.oarc q hq) (hs2 q hq)⟩
    obtain ⟨r, ⟨r', hr', rfl⟩, h3, h4⟩ := r2 q hq
    exact fun x hx y hy => hsmall (P₁.oarc r' hr') (hs1 r' hr') x (h4 hx) y (h4 hy)

/-- The relation of a state. -/
def stateRel (S : Set (Set ℂ × Set ℂ)) : Set (ℂ × ℂ) :=
  ⋃ q ∈ S, closedInner q.1 ×ˢ closedInner q.2

/-- Two partners of one point are close. -/
theorem IsPairing.dist_le {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hm : Mesh ε S) {x y y' : ℂ}
    (hy : (x, y) ∈ stateRel S) (hy' : (x, y') ∈ stateRel S) : dist y y' ≤ 2 * ε := by
  obtain ⟨q, hq, hxy⟩ := mem_iUnion₂.mp hy
  obtain ⟨q', hq', hxy'⟩ := mem_iUnion₂.mp hy'
  have hε : 0 ≤ ε := by
    have := (hm q hq).2 y hxy.2 y hxy.2
    rwa [dist_self] at this
  by_cases he : q = q'
  · subst he
    have := (hm q hq).2 y hxy.2 y' hxy'.2
    linarith
  · have hz := P.meet q hq q' hq' he ⟨hxy.1, hxy'.1⟩
    have h1 : h x ∈ q.2 := (P.bd q hq).1 hz.1
    have h2 : h x ∈ q'.2 := (P.bd q' hq').1 hz.2
    have h3 := (hm q hq).2 y hxy.2 (h x) (Or.inr h1)
    have h4 := (hm q' hq').2 (h x) (Or.inr h2) y' hxy'.2
    have h5 := dist_triangle y (h x) y'
    linarith

theorem stateRel_swap {S : Set (Set ℂ × Set ℂ)} {x y : ℂ} :
    (x, y) ∈ stateRel S ↔ (y, x) ∈ stateRel (Prod.swap '' S) := by
  constructor
  · intro hxy
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨_, ⟨q, hq, rfl⟩, h1.2, h1.1⟩
  · intro hxy
    obtain ⟨_, ⟨q, hq, rfl⟩, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨q, hq, h1.2, h1.1⟩

theorem Mesh.swap {ε : ℝ} {S : Set (Set ℂ × Set ℂ)} (h : Mesh ε S) : Mesh ε (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(h q hq).2, (h q hq).1⟩

private theorem IsPairing.exists_partner {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {x : ℂ} (hx : x ∈ closedInner F₀) :
    ∃ y, (x, y) ∈ stateRel S := by
  rw [← P.cov] at hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
  obtain ⟨φ⟩ := P.oarc' q hq
  obtain ⟨y, hy⟩ := (isJordanParts φ).isConnected_inner.nonempty
  exact ⟨y, mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inl hy⟩⟩

private theorem isCompact_closedInner {G : Set ℂ} (hG : Nonempty (Circle ≃ₜ G)) :
    IsCompact (closedInner G) := by
  obtain ⟨φ⟩ := hG
  exact (isJordanParts φ).isCompact_closure_inner

private theorem IsPairing.isCompact_stateRel {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) : IsCompact (stateRel S) :=
  P.fin.isCompact_biUnion fun q hq =>
    (isCompact_closedInner (P.oarc q hq)).prod (isCompact_closedInner (P.oarc' q hq))

private theorem nested_inter {R : ℕ → Set (ℂ × ℂ)} (hanti : Antitone R)
    (hc : ∀ n, IsCompact (R n)) {A : Set (ℂ × ℂ)} (hA : IsClosed A)
    (hne : ∀ n, (R n ∩ A).Nonempty) : ((⋂ n, R n) ∩ A).Nonempty := by
  have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => R n ∩ A) (fun n => inter_subset_inter_left _ (hanti (Nat.le_succ n))) hne
    ((hc 0).inter_right hA) (fun n => (hc n).isClosed.inter hA)
  obtain ⟨z, hz⟩ := h
  exact ⟨z, mem_iInter.mpr fun n => (mem_iInter.mp hz n).1, (mem_iInter.mp hz 0).2⟩

/-- A sequence of states, each refining the last, with mesh tending to `0`. -/
private theorem exists_state_seq {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ (S : ℕ → Set (Set ℂ × Set ℂ)) (h k : ℕ → ℂ → ℂ),
      (∀ n, IsPairing F F' h₀ k₀ (S n) (h n) (k n)) ∧ (∀ n, Refines (S (n + 1)) (S n)) ∧
      ∀ n : ℕ, Mesh (1 / ((n : ℝ) + 1)) (S (n + 1)) := by
  classical
  have P₀ : IsPairing F F' h₀ k₀ {(F, F')} h₀ k₀ := by
    refine ⟨finite_singleton _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro _ rfl
      exact hF
    · rintro _ rfl
      exact hF'
    · rintro _ rfl
      exact m
    · simp
    · simp
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl z hz
      exact hz.2
    · rintro _ rfl z hz
      exact hz.2
  let St := {x : Set (Set ℂ × Set ℂ) × (ℂ → ℂ) × (ℂ → ℂ) // IsPairing F F' h₀ k₀ x.1 x.2.1 x.2.2}
  have hstep : ∀ (n : ℕ) (x : St), ∃ y : St, Refines y.1.1 x.1.1 ∧ Mesh (1 / ((n : ℝ) + 1)) y.1.1 :=
      by
    intro n x
    obtain ⟨S', h', k', P', r, hm⟩ := x.2.exists_mesh (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨(S', h', k'), P'⟩, r, hm⟩
  choose next hnext1 hnext2 using hstep
  let X : ℕ → St := fun n => Nat.rec ⟨({(F, F')}, h₀, k₀), P₀⟩ next n
  have hXs : ∀ n, X (n + 1) = next n (X n) := fun n => rfl
  refine ⟨fun n => (X n).1.1, fun n => (X n).1.2.1, fun n => (X n).1.2.2, fun n => (X n).2,
    fun n => ?_, fun n => ?_⟩
  · change Refines (X (n + 1)).1.1 (X n).1.1
    rw [hXs]
    exact hnext1 n (X n)
  · change Mesh _ (X (n + 1)).1.1
    rw [hXs]
    exact hnext2 n (X n)

/-- **Extension to the closed domains.** Every homeomorphism between two `O`-arcs of the plane
extends to a homeomorphism between their closed domains. See the module docstring for the route. -/
theorem exists_homeomorph_closedInner {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ Ψ : closedInner F ≃ₜ closedInner F', ∀ x : closedInner F, x.1 ∈ F → (Ψ x).1 = h₀ x.1 := by
  classical
  obtain ⟨S, hs, ks, hP, hRef, hMesh⟩ := exists_state_seq hF hF' m
  let R : ℕ → Set (ℂ × ℂ) := fun n => stateRel (S n)
  have hRanti : Antitone R := antitone_nat_of_succ_le fun n z hz => by
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    obtain ⟨r, hr, h2, h3⟩ := hRef n q hq
    exact mem_iUnion₂.mpr ⟨r, hr, h2 h1.1, h3 h1.2⟩
  have hRc : ∀ n, IsCompact (R n) := fun n => (hP n).isCompact_stateRel
  have hsub : ∀ n, ∀ z ∈ R n, z.1 ∈ closedInner F ∧ z.2 ∈ closedInner F' := by
    intro n z hz
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    exact ⟨(hP n).cov ▸ mem_iUnion₂.mpr ⟨q, hq, h1.1⟩, (hP n).cov' ▸ mem_iUnion₂.mpr ⟨q, hq, h1.2⟩⟩
  set Rinf := ⋂ n, R n with hRinf
  have hRinfc : IsCompact Rinf :=
    (hRc 0).of_isClosed_subset (isClosed_iInter fun n => (hRc n).isClosed) (iInter_subset _ 0)
  have hmemR : ∀ {z}, z ∈ Rinf → ∀ n, z ∈ R n := fun hz n => mem_iInter.mp hz n
  have hsmall : ∀ {a b : ℂ}, (∀ n : ℕ, dist a b ≤ 2 * (1 / ((n : ℝ) + 1))) → a = b := by
    intro a b hab
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    refine (hab n).trans ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 2 / ε < (n : ℝ) + 1 := by linarith
    rw [mul_one_div, div_le_iff₀ hpos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  have huniq : ∀ {x y y' : ℂ}, (x, y) ∈ Rinf → (x, y') ∈ Rinf → y = y' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).dist_le (hMesh n) (hmemR hy _) (hmemR hy' _)
  have huniq' : ∀ {x x' y : ℂ}, (x, y) ∈ Rinf → (x', y) ∈ Rinf → x = x' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).swap.dist_le (hMesh n).swap (stateRel_swap.mp (hmemR hy _))
      (stateRel_swap.mp (hmemR hy' _))
  have hex : ∀ x ∈ closedInner F, ∃ y, (x, y) ∈ Rinf := by
    intro x hx
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := {x} ×ˢ univ)
      (isClosed_singleton.prod isClosed_univ) (fun n => by
        obtain ⟨y, hy⟩ := (hP n).exists_partner hx
        exact ⟨(x, y), hy, rfl, mem_univ _⟩)
    obtain ⟨z1, z2⟩ := z
    have : z1 = x := hzA.1
    subst this
    exact ⟨z2, hz⟩
  have hex' : ∀ y ∈ closedInner F', ∃ x, (x, y) ∈ Rinf := by
    intro y hy
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := univ ×ˢ {y})
      (isClosed_univ.prod isClosed_singleton) (fun n => by
        obtain ⟨x, hx⟩ := (hP n).swap.exists_partner hy
        exact ⟨(x, y), stateRel_swap.mpr hx, mem_univ _, rfl⟩)
    obtain ⟨z1, z2⟩ := z
    have : z2 = y := hzA.2
    subst this
    exact ⟨z1, hz⟩
  have : CompactSpace Rinf := isCompact_iff_compactSpace.mp hRinfc
  have hmem₀ : ∀ z : Rinf, z.1.1 ∈ closedInner F ∧ z.1.2 ∈ closedInner F' := fun z =>
    hsub 0 z.1 (hmemR z.2 0)
  let π₁ : Rinf → closedInner F := fun z => ⟨z.1.1, (hmem₀ z).1⟩
  let π₂ : Rinf → closedInner F' := fun z => ⟨z.1.2, (hmem₀ z).2⟩
  have hπ₁c : Continuous π₁ :=
    Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  have hπ₂c : Continuous π₂ :=
    Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _
  have hπ₁b : Function.Bijective π₁ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : x = x' := congrArg Subtype.val he
      subst h1
      have h2 := huniq hz hz'
      subst h2
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hex x hx
      exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hπ₂b : Function.Bijective π₂ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : y = y' := congrArg Subtype.val he
      subst h1
      have h2 := huniq' hz hz'
      subst h2
      rfl
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hex' y hy
      exact ⟨⟨(x, y), hx⟩, rfl⟩
  have : CompactSpace (closedInner F) := isCompact_iff_compactSpace.mp (isCompact_closedInner hF)
  have : CompactSpace (closedInner F') := isCompact_iff_compactSpace.mp (isCompact_closedInner hF')
  let E₁ : Rinf ≃ₜ closedInner F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₁ hπ₁b) hπ₁c
  let E₂ : Rinf ≃ₜ closedInner F' :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₂ hπ₂b) hπ₂c
  refine ⟨E₁.symm.trans E₂, fun x hxF => ?_⟩
  -- A point of `F` and its image lie in the limit relation.
  have hin : (x.1, h₀ x.1) ∈ Rinf := by
    refine mem_iInter.mpr fun n => ?_
    have hx : x.1 ∈ ⋃ q ∈ S n, closedInner q.1 := by
      rw [(hP n).cov]
      exact x.2
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    have hxq1 : x.1 ∈ q.1 := (hP n).top q hq ⟨hxq, hxF⟩
    have h1 := (hP n).bd q hq |>.1 hxq1
    rw [(hP n).ext hxF] at h1
    exact mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inr h1⟩
  obtain ⟨z, hz⟩ := hπ₁b.2 x
  have hzs : E₁.symm x = z := by
    apply E₁.injective
    rw [E₁.apply_symm_apply]
    exact hz.symm
  change (E₂ (E₁.symm x)).1 = h₀ x.1
  rw [hzs]
  have h1 : z.1.1 = x.1 := congrArg Subtype.val hz
  have h2 : (z.1.1, z.1.2) ∈ Rinf := z.2
  rw [h1] at h2
  exact huniq h2 hin

end OMA.PlanarSchoenfliesSource

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphMinor/RobertsonSeymour/Surface/Schoenflies.lean line 34
namespace OMA.PlanarSchoenfliesSource

open Set Topology Metric Complex

/-- If open sets `O, I` split the complement of `G`, and `O` is bounded and not empty, then they are
the two parts of the complement. -/
theorem IsJordanParts.eq_of_cover {G : Set ℂ} (J : IsJordanParts G) {O I : Set ℂ} (hO : IsOpen O)
    (hI : IsOpen I) (hdis : Disjoint O I) (hcov : O ∪ I = Gᶜ) (hne : O.Nonempty)
    (hb : Bornology.IsBounded O) : inner G = O ∧ outer G = I := by
  have hsplit : ∀ {C : Set ℂ}, IsPreconnected C → C ⊆ Gᶜ → C ⊆ O ∨ C ⊆ I := by
    intro C hC hsub
    have hsub' : C ⊆ O ∪ I := hcov ▸ hsub
    by_cases hemp : (C ∩ O).Nonempty
    · exact Or.inl (hC.subset_left_of_subset_union hO hI hdis hsub' hemp)
    · right
      exact fun z hz => (hsub' hz).resolve_left fun h => hemp ⟨z, hz, h⟩
  have houter : outer G ⊆ I := by
    rcases hsplit J.isConnected_outer.isPreconnected J.outer_subset_compl with h | h
    · exact absurd (hb.subset h) J.not_isBounded_outer
    · exact h
  have hinner : inner G ⊆ O := by
    rcases hsplit J.isConnected_inner.isPreconnected J.inner_subset_compl with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := hne
      have hz' : z ∈ Gᶜ := hcov ▸ Or.inl hz
      rw [← J.union_eq] at hz'
      rcases hz' with h' | h'
      · exact Set.disjoint_left.mp hdis hz (h h')
      · exact Set.disjoint_left.mp hdis hz (houter h')
  constructor
  · refine Subset.antisymm hinner fun z hz => ?_
    have hz' : z ∈ Gᶜ := hcov ▸ Or.inl hz
    rw [← J.union_eq] at hz'
    exact hz'.resolve_right fun h => Set.disjoint_left.mp hdis hz (houter h)
  · refine Subset.antisymm houter fun z hz => ?_
    have hz' : z ∈ Gᶜ := hcov ▸ Or.inr hz
    rw [← J.union_eq] at hz'
    exact hz'.resolve_left fun h => Set.disjoint_left.mp hdis (hinner h) hz

/-- The unit circle of `ℂ` as an `O`-arc. -/
theorem oArc_sphere : Nonempty (Circle ≃ₜ sphere (0 : ℂ) 1) := by
  have hemb : IsEmbedding fun w : Circle => (w : ℂ) := IsEmbedding.subtypeVal
  have hr : range (fun w : Circle => (w : ℂ)) = sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w)
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

theorem inner_sphere : inner (sphere (0 : ℂ) 1) = ball 0 1 := by
  obtain ⟨φ⟩ := oArc_sphere
  refine ((isJordanParts φ).eq_of_cover (I := (closedBall 0 1)ᶜ) isOpen_ball
    isClosed_closedBall.isOpen_compl ?_ ?_ ⟨0, by simp⟩ isBounded_ball).1
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2 (ball_subset_closedBall h1)
  · ext z
    simp only [mem_union, mem_ball_zero_iff, mem_compl_iff, mem_closedBall_zero_iff,
      mem_sphere_zero_iff_norm]
    constructor
    · rintro (h | h) <;> intro h' <;> linarith
    · intro h
      rcases lt_trichotomy ‖z‖ 1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1 h
      · exact Or.inr (not_le.mpr h1)

theorem closedInner_sphere : closedInner (sphere (0 : ℂ) 1) = closedBall 0 1 := by
  rw [closedInner, inner_sphere, ball_union_sphere]

/-- A push of the closed disc that fixes the circle and takes the centre to a given point. -/
theorem exists_disc_push {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ θ : ℂ → ℂ, Continuous θ ∧ BijOn θ (closedBall 0 1) (closedBall 0 1) ∧ θ 0 = c ∧
      ∀ z ∈ sphere (0 : ℂ) 1, θ z = z := by
  let θ : ℂ → ℂ := fun z => z + ((1 - ‖z‖ : ℝ) : ℂ) * c
  have hθc : Continuous θ := by fun_prop
  have hnorm : ∀ z, ‖z‖ ≤ 1 → ‖θ z‖ ≤ ‖z‖ + (1 - ‖z‖) * ‖c‖ := fun z hz => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hinj : InjOn θ univ := by
    intro z _ z' _ h
    by_contra hne
    have h1 : z - z' = ((‖z‖ - ‖z'‖ : ℝ) : ℂ) * c := by
      have : z + ((1 - ‖z‖ : ℝ) : ℂ) * c = z' + ((1 - ‖z'‖ : ℝ) : ℂ) * c := h
      push_cast at this ⊢
      linear_combination this
    have h2 : ‖z - z'‖ = |‖z‖ - ‖z'‖| * ‖c‖ := by
      rw [h1, norm_mul, norm_real, Real.norm_eq_abs]
    have h3 : |‖z‖ - ‖z'‖| ≤ ‖z - z'‖ := abs_norm_sub_norm_le z z'
    have h4 : 0 < ‖z - z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h5 : |‖z‖ - ‖z'‖| * ‖c‖ ≤ ‖z - z'‖ * ‖c‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg c)
    nlinarith
  have hfix : ∀ z ∈ sphere (0 : ℂ) 1, θ z = z := fun z hz => by
    have : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    simp [θ, this]
  have hmaps : MapsTo θ (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    refine mem_closedBall_zero_iff.mpr ((hnorm z hz').trans ?_)
    nlinarith [norm_nonneg c]
  have hopen : MapsTo θ (ball 0 1) (ball 0 1) := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    refine mem_ball_zero_iff.mpr (lt_of_le_of_lt (hnorm z hz'.le) ?_)
    nlinarith [norm_nonneg c]
  have hzero : θ 0 = c := by simp [θ]
  refine ⟨θ, hθc, ⟨hmaps, hinj.mono (subset_univ _), ?_⟩, hzero, hfix⟩
  have hU : IsOpen (θ '' ball 0 1) :=
    isOpen_image_of_injOn isOpen_ball hθc.continuousOn (hinj.mono (subset_univ _))
  have hclosed : IsClosed (θ '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image hθc).isClosed
  have hball : ball (0 : ℂ) 1 ⊆ θ '' ball 0 1 := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hU
      ⟨c, mem_ball_zero_iff.mpr hc, 0, by simp, hzero⟩ ?_
    rintro y ⟨hy1, hy2⟩
    have hy3 : y ∈ θ '' closedBall 0 1 :=
      hclosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall) hy1
    obtain ⟨z, hz, rfl⟩ := hy3
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with h | h
    · exact ⟨z, mem_ball_zero_iff.mpr h, rfl⟩
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h
      rw [hfix z hzs] at hy2
      exact absurd h (mem_ball_zero_iff.mp hy2).ne
  intro y hy
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hy) with h | h
  · obtain ⟨z, hz, rfl⟩ := hball (mem_ball_zero_iff.mpr h)
    exact ⟨z, ball_subset_closedBall hz, rfl⟩
  · exact ⟨y, hy, hfix y (mem_sphere_zero_iff_norm.mpr h)⟩

/-- A homeomorphism of subsets is given by a pair of functions on the plane. -/
theorem exists_bdMatch {A B : Set ℂ} (e : A ≃ₜ B) :
    ∃ h k : ℂ → ℂ, BdMatch A B h k ∧ ∀ x : A, h x.1 = (e x).1 := by
  classical
  let h : ℂ → ℂ := fun z => if hz : z ∈ A then (e ⟨z, hz⟩).1 else 0
  let k : ℂ → ℂ := fun z => if hz : z ∈ B then (e.symm ⟨z, hz⟩).1 else 0
  have hv : ∀ x : A, h x.1 = (e x).1 := fun x => by simp [h]
  have kv : ∀ x : B, k x.1 = (e.symm x).1 := fun x => by simp [k]
  refine ⟨h, k, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hv⟩
  · intro z hz
    rw [hv ⟨z, hz⟩]
    exact (e _).2
  · intro z hz
    rw [kv ⟨z, hz⟩]
    exact (e.symm _).2
  · intro z hz
    show k (h z) = z
    rw [hv ⟨z, hz⟩, kv]
    simp
  · intro z hz
    show h (k z) = z
    rw [kv ⟨z, hz⟩, hv]
    simp
  · rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict h = fun x => (e x).1 := funext hv
    rw [this]
    exact continuous_subtype_val.comp e.continuous
  · rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict k = fun x => (e.symm x).1 := funext kv
    rw [this]
    exact continuous_subtype_val.comp e.symm.continuous

/-- `exists_homeomorph_closedInner` in terms of functions on the plane. -/
theorem exists_extension {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ (closedInner F) ∧ BijOn ψ (closedInner F) (closedInner F') ∧
      EqOn ψ h₀ F := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_closedInner hF hF' m
  obtain ⟨ψ, χ, ⟨h1, h2, h3, h4, h5, -⟩, hv⟩ := exists_bdMatch Ψ
  have hsub : F ⊆ closedInner F := subset_union_right
  refine ⟨ψ, h5, ⟨h1, h3.injOn, h4.surjOn h2⟩, fun z hz => ?_⟩
  rw [hv ⟨z, hsub hz⟩]
  exact hΨ ⟨z, hsub hz⟩ hz

/-- The inversion about `a`, as a bijection of the plane that exchanges `a` and `0`. -/
private noncomputable def invAt (a z : ℂ) : ℂ := a + z⁻¹

private theorem invAt_eq_iff {a z w : ℂ} : invAt a w = z ↔ w = (z - a)⁻¹ := by
  simp only [invAt]
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp

private theorem invAt_invAt {a z : ℂ} : invAt a (z - a)⁻¹ = z := invAt_eq_iff.mpr rfl

private theorem invAt_injective (a : ℂ) : Function.Injective (invAt a) := by
  intro w w' h
  have := invAt_eq_iff.mp h
  simpa [invAt] using this

private theorem invAt_zero (a : ℂ) : invAt a 0 = a := by simp [invAt]

private theorem continuousOn_invAt (a : ℂ) {A : Set ℂ} (hA : (0 : ℂ) ∉ A) :
    ContinuousOn (invAt a) A :=
  continuousOn_const.add (continuousOn_id.inv₀ fun _ hz h => hA (h ▸ hz))

/-- The image of a curve under inversion about a point off it. -/
private theorem oArc_preimage_invAt {F : Set ℂ} (φ : Circle ≃ₜ F) {a : ℂ} (ha : a ∉ F) :
    Nonempty (Circle ≃ₜ invAt a ⁻¹' F) := by
  let f : Circle → ℂ := fun w => ((φ w).1 - a)⁻¹
  have hne : ∀ w, (φ w).1 - a ≠ 0 := fun w h => ha (sub_eq_zero.mp h ▸ (φ w).2)
  have hc : Continuous f :=
    ((continuous_subtype_val.comp φ.continuous).sub continuous_const).inv₀ hne
  have hi : Function.Injective f := by
    intro w w' h
    have h1 : (φ w).1 - a = (φ w').1 - a := inv_injective h
    exact φ.injective (Subtype.ext (sub_left_inj.mp h1))
  have hr : range f = invAt a ⁻¹' F := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      change invAt a _ ∈ F
      rw [invAt_invAt]
      exact (φ v).2
    · intro hw
      obtain ⟨v, hv⟩ := φ.surjective ⟨_, hw⟩
      refine ⟨v, ?_⟩
      change ((φ v).1 - a)⁻¹ = w
      rw [hv]
      exact (invAt_eq_iff.mp rfl).symm
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- Inversion about a point of the inside exchanges the two sides of a curve. -/
private theorem inner_preimage_invAt {F : Set ℂ} (φ : Circle ≃ₜ F) {a : ℂ} (ha : a ∈ inner F) :
    inner (invAt a ⁻¹' F) = invAt a ⁻¹' outer F ∪ {0} := by
  have J := isJordanParts φ
  have haF : a ∉ F := J.inner_subset_compl ha
  obtain ⟨φ'⟩ := oArc_preimage_invAt φ haF
  have J' := isJordanParts φ'
  have hdisj : ∀ {z}, z ∈ inner F → z ∉ outer F := fun h h' => Set.disjoint_left.mp J.disjoint h h'
  have hsplit : ∀ {z}, z ∉ F → z ∈ inner F ∨ z ∈ outer F := fun {z} hz => by
    have : z ∈ Fᶜ := hz
    rwa [← J.union_eq] at this
  have hopen : ∀ {U : Set ℂ}, IsOpen U → IsOpen ((invAt a ⁻¹' U) \ {0}) := by
    intro U hU
    have h1 := (continuousOn_invAt a (A := {0}ᶜ) (by simp)).isOpen_inter_preimage
      isOpen_compl_singleton hU
    have h2 : {0}ᶜ ∩ invAt a ⁻¹' U = (invAt a ⁻¹' U) \ {0} := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
      tauto
    rwa [h2] at h1
  have hd : ∀ w : ℂ, dist (invAt a w) a = ‖w‖⁻¹ := fun w => by
    rw [dist_eq_norm, invAt, add_sub_cancel_left, norm_inv]
  obtain ⟨R₀, hR₀⟩ := J.isCompact_closure_inner.isBounded.subset_closedBall a
  have hR : 0 < max R₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set R := max R₀ 1 with hRdef
  have hfar : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 / R → invAt a w ∈ outer F := by
    intro w hw hwR
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have h2 : ‖w‖ * R < 1 := (lt_div_iff₀ hR).mp hwR
    have h3 : R < ‖w‖⁻¹ := by
      by_contra hn
      have := mul_le_mul_of_nonneg_left (not_lt.mp hn) hpos.le
      linarith
    have h4 : invAt a w ∉ inner F ∪ F := fun hin => by
      have h5 := hR₀ hin
      rw [mem_closedBall, hd] at h5
      exact absurd (h5.trans (le_max_left _ _)) (not_le.mpr h3)
    exact (hsplit fun h => h4 (Or.inr h)).resolve_left fun h => h4 (Or.inl h)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp J.isOpen_inner a ha
  have hOopen : IsOpen (invAt a ⁻¹' outer F ∪ {0}) := by
    have heq : invAt a ⁻¹' outer F ∪ {0} = (invAt a ⁻¹' outer F \ {0}) ∪ ball 0 (1 / R) := by
      ext w
      by_cases hw : w = 0
      · subst hw
        simp [hR]
      · have h1 := hfar w hw
        simp only [mem_union, mem_preimage, mem_singleton_iff, hw, or_false, mem_sdiff,
          not_false_eq_true, and_true, mem_ball_zero_iff]
        tauto
    rw [heq]
    exact (hopen J.isOpen_outer).union isOpen_ball
  refine (J'.eq_of_cover (I := invAt a ⁻¹' inner F \ {0}) hOopen (hopen J.isOpen_inner) ?_ ?_
    ⟨0, Or.inr rfl⟩ ?_).1
  · refine Set.disjoint_left.mpr ?_
    rintro w (h1 | h1) ⟨h2, h3⟩
    · exact hdisj h2 h1
    · exact h3 h1
  · ext w
    constructor
    · rintro ((h1 | h1) | ⟨h1, -⟩)
      · exact fun h => J.outer_subset_compl h1 h
      · rw [mem_singleton_iff.mp h1]
        change invAt a 0 ∉ F
        rwa [invAt_zero]
      · exact fun h => J.inner_subset_compl h1 h
    · intro hw
      by_cases h0 : w = 0
      · exact Or.inl (Or.inr h0)
      · rcases hsplit hw with h | h
        · exact Or.inr ⟨h, h0⟩
        · exact Or.inl (Or.inl h)
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 / δ)).subset ?_
    rintro w (h1 | h1)
    · by_cases h0 : w = 0
      · subst h0
        simp [hδ.le]
      · rw [mem_closedBall_zero_iff, le_div_iff₀ hδ]
        have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
        have h2 : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
        have h3 : δ ≤ ‖w‖⁻¹ := by
          by_contra hn
          have h4 : invAt a w ∈ ball a δ := by
            rw [mem_ball, hd]
            exact not_le.mp hn
          exact hdisj (hball h4) h1
        have := mul_le_mul_of_nonneg_left h3 hpos.le
        linarith
    · rw [mem_singleton_iff.mp h1]
      simp [hδ.le]

/-- **Extension to the plane.** A homeomorphism from the unit circle of `ℂ` onto an `O`-arc extends
to a homeomorphism of `ℂ`. See the module docstring for the route. -/
theorem exists_homeomorph_of_bdMatch {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) {h₀ k₀ : ℂ → ℂ}
    (m : BdMatch (sphere 0 1) F h₀ k₀) : ∃ G : ℂ ≃ₜ ℂ, EqOn G h₀ (sphere 0 1) := by
  classical
  obtain ⟨φ⟩ := id hF
  have J := isJordanParts φ
  obtain ⟨a, ha⟩ := J.isConnected_inner.nonempty
  have haF : a ∉ F := J.inner_subset_compl ha
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := id m
  obtain ⟨ψ, ψc, ψb, ψe⟩ := exists_extension oArc_sphere hF m
  rw [closedInner_sphere] at ψc ψb
  set Fs := invAt a ⁻¹' F with hFs
  have h0F : (0 : ℂ) ∉ Fs := by
    change invAt a 0 ∉ F
    rwa [invAt_zero]
  have hs : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z⁻¹ ∈ sphere (0 : ℂ) 1 := fun {z} hz => by
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_inv, hz, inv_one]
  have hs0 : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z ≠ 0 := fun {z} hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact zero_ne_one hz
  let hs' : ℂ → ℂ := fun z => (h₀ z⁻¹ - a)⁻¹
  let ks' : ℂ → ℂ := fun w => (k₀ (invAt a w))⁻¹
  have hmem : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → invAt a (hs' z) = h₀ z⁻¹ := fun _ => invAt_invAt
  have hc1 : ContinuousOn (fun z : ℂ => h₀ z⁻¹) (sphere 0 1) :=
    m5.comp (continuousOn_id.inv₀ fun z hz => hs0 hz) fun z hz => hs hz
  have ms : BdMatch (sphere 0 1) Fs hs' ks' := by
    refine ⟨fun z hz => ?_, fun w hw => hs (m2 hw), fun z hz => ?_, fun w hw => ?_, ?_, ?_⟩
    · change invAt a (hs' z) ∈ F
      rw [hmem hz]
      exact m1 (hs hz)
    · show ks' (hs' z) = z
      simp only [ks']
      rw [hmem hz, m3 (hs hz), inv_inv]
    · show hs' (ks' w) = w
      simp only [hs', ks']
      rw [inv_inv, m4 hw]
      exact (invAt_eq_iff.mp rfl).symm
    · exact (hc1.sub continuousOn_const).inv₀ fun z hz h =>
        haF (by
          have h' : h₀ z⁻¹ = a := sub_eq_zero.mp h
          rw [← h']
          exact m1 (hs hz))
    · exact (m6.comp (continuousOn_invAt a h0F) fun w hw => hw).inv₀ fun w hw => hs0 (m2 hw)
  have hFs' := oArc_preimage_invAt φ haF
  obtain ⟨ψ', ψ'c, ψ'b, ψ'e⟩ := exists_extension oArc_sphere hFs' ms
  rw [closedInner_sphere] at ψ'c ψ'b
  obtain ⟨φ'⟩ := id hFs'
  have hin : inner Fs = invAt a ⁻¹' outer F ∪ {0} := inner_preimage_invAt φ ha
  have h0in : (0 : ℂ) ∈ closedInner Fs := Or.inl (hin ▸ Or.inr rfl)
  obtain ⟨c, hc, hc0⟩ := ψ'b.2.2 h0in
  have hclt : ‖c‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hc) fun h => h0F ?_
    have hcs : c ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h
    rw [← hc0, ψ'e hcs]
    exact ms.1 hcs
  obtain ⟨θ, θc, θb, θ0, θe⟩ := exists_disc_push hclt
  let χ : ℂ → ℂ := ψ' ∘ θ
  have χc : ContinuousOn χ (closedBall 0 1) := ψ'c.comp θc.continuousOn θb.1
  have χb : BijOn χ (closedBall 0 1) (closedInner Fs) := ψ'b.comp θb
  have χ0 : χ 0 = 0 := by
    change ψ' (θ 0) = 0
    rw [θ0, hc0]
  have χe : EqOn χ hs' (sphere 0 1) := fun z hz => by
    change ψ' (θ z) = hs' z
    rw [θe z hz, ψ'e hz]
  have hinv : ∀ {z : ℂ}, 1 ≤ ‖z‖ → z⁻¹ ∈ closedBall (0 : ℂ) 1 ∧ z⁻¹ ≠ 0 := fun {z} hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
    refine ⟨?_, inv_ne_zero hz0⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hχne : ∀ {v : ℂ}, v ∈ closedBall (0 : ℂ) 1 → v ≠ 0 → χ v ≠ 0 := fun hv hv0 h =>
    hv0 (χb.2.1 hv h00 (h.trans χ0.symm))
  have hχF : ∀ {v : ℂ}, v ∈ closedBall (0 : ℂ) 1 → χ v ∈ Fs → v ∈ sphere (0 : ℂ) 1 := by
    intro v hv hvF
    have hk : ks' (χ v) ∈ sphere (0 : ℂ) 1 := ms.2.1 hvF
    have h1 : χ (ks' (χ v)) = χ v := by
      rw [χe hk]
      exact ms.2.2.2.1 hvF
    have h2 := χb.2.1 (sphere_subset_closedBall hk) hv h1
    rwa [h2] at hk
  have hout : ∀ {z : ℂ}, 1 < ‖z‖ → invAt a (χ z⁻¹) ∈ outer F := by
    intro z hz
    obtain ⟨hv, hv0⟩ := hinv hz.le
    have hvs : z⁻¹ ∉ sphere (0 : ℂ) 1 := fun h => by
      rw [mem_sphere_zero_iff_norm, norm_inv] at h
      have := inv_lt_one_of_one_lt₀ hz
      linarith
    rcases χb.1 hv with h | h
    · rw [hin] at h
      exact h.resolve_right (hχne hv hv0)
    · exact absurd (hχF hv h) hvs
  let G : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then ψ z else invAt a (χ z⁻¹)
  have Gin : ∀ {z : ℂ}, ‖z‖ ≤ 1 → G z = ψ z := fun {z} hz => by simp only [G, hz, ite_true]
  have Gout : ∀ {z : ℂ}, 1 < ‖z‖ → G z = invAt a (χ z⁻¹) := fun {z} hz => by
    simp only [G, not_le.mpr hz, ite_false]
  have hGe : EqOn G h₀ (sphere 0 1) := fun z hz => by
    rw [Gin (mem_sphere_zero_iff_norm.mp hz).le]
    exact ψe hz
  have hagree : ∀ {z : ℂ}, 1 ≤ ‖z‖ → G z = invAt a (χ z⁻¹) := by
    intro z hz
    rcases lt_or_eq_of_le hz with h | h
    · exact Gout h
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h.symm
      rw [hGe hzs, χe (hs hzs), hmem (hs hzs), inv_inv]
  have Gc : Continuous G := by
    have hc1 : ContinuousOn G (closedBall 0 1) :=
      ψc.congr fun z hz => Gin (mem_closedBall_zero_iff.mp hz)
    have hc2 : ContinuousOn G {z : ℂ | 1 ≤ ‖z‖} := by
      refine ContinuousOn.congr ?_ fun z hz => hagree hz
      have hi : ContinuousOn (fun z : ℂ => z⁻¹) {z : ℂ | 1 ≤ ‖z‖} :=
        continuousOn_id.inv₀ fun z hz => norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
      have hχi : ContinuousOn (fun z : ℂ => χ z⁻¹) {z : ℂ | 1 ≤ ‖z‖} :=
        χc.comp hi fun z hz => (hinv hz).1
      exact (continuousOn_invAt a (A := {0}ᶜ) (by simp)).comp hχi fun z hz =>
        hχne (hinv hz).1 (hinv hz).2
    have hcl : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have hun := hc1.union_of_isClosed hc2 isClosed_closedBall hcl
    have hu : closedBall (0 : ℂ) 1 ∪ {z : ℂ | 1 ≤ ‖z‖} = univ := by
      ext z
      simp only [mem_union, mem_closedBall_zero_iff, mem_ofPred_eq, mem_univ, iff_true]
      exact le_total _ _
    rwa [hu, continuousOn_univ] at hun
  have hdisj : ∀ {z}, z ∈ closedInner F → z ∉ outer F := by
    rintro z (h | h) h'
    · exact Set.disjoint_left.mp J.disjoint h h'
    · exact J.outer_subset_compl h' h
  have Gi : Function.Injective G := by
    intro z z' he
    rcases le_or_gt ‖z‖ 1 with h1 | h1 <;> rcases le_or_gt ‖z'‖ 1 with h2 | h2
    · rw [Gin h1, Gin h2] at he
      exact ψb.2.1 (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2) he
    · rw [Gin h1, Gout h2] at he
      exact absurd (hout h2) (he ▸ hdisj (ψb.1 (mem_closedBall_zero_iff.mpr h1)))
    · rw [Gout h1, Gin h2] at he
      exact absurd (hout h1) (he.symm ▸ hdisj (ψb.1 (mem_closedBall_zero_iff.mpr h2)))
    · rw [Gout h1, Gout h2] at he
      have h3 := χb.2.1 (hinv h1.le).1 (hinv h2.le).1 (invAt_injective a he)
      exact inv_injective h3
  have Gs : Function.Surjective G := by
    intro y
    by_cases hy : y ∈ closedInner F
    · obtain ⟨z, hz, rfl⟩ := ψb.2.2 hy
      exact ⟨z, Gin (mem_closedBall_zero_iff.mp hz)⟩
    have hyF : y ∉ F := fun h => hy (Or.inr h)
    have hyo : y ∈ outer F := by
      have : y ∈ Fᶜ := hyF
      rw [← J.union_eq] at this
      exact this.resolve_left fun h => hy (Or.inl h)
    let w := (y - a)⁻¹
    have hwy : invAt a w = y := invAt_invAt
    have hw : w ∈ closedInner Fs := Or.inl (by
      rw [hin]
      exact Or.inl (show invAt a w ∈ outer F by rwa [hwy]))
    obtain ⟨v, hv, hvw⟩ := χb.2.2 hw
    have hw0 : w ≠ 0 := fun h => by
      rw [h, invAt_zero] at hwy
      exact hdisj (Or.inl ha) (hwy ▸ hyo)
    have hv0 : v ≠ 0 := fun h => hw0 (by rw [← hvw, h, χ0])
    have hvs : v ∉ sphere (0 : ℂ) 1 := fun h => by
      have h1 : χ v ∈ Fs := by
        rw [χe h]
        exact ms.1 h
      rw [hvw] at h1
      exact hyF (hwy ▸ h1)
    have hvn : ‖v‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv)
      fun h => hvs (mem_sphere_zero_iff_norm.mpr h)
    have hz : 1 < ‖v⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hv0)).mpr hvn
    refine ⟨v⁻¹, ?_⟩
    rw [Gout hz, inv_inv, hvw, hwy]
  have Go : IsOpenMap G := fun U hU =>
    isOpen_image_of_injOn hU Gc.continuousOn Gi.injOn
  exact ⟨(Equiv.ofBijective G ⟨Gi, Gs⟩).toHomeomorphOfContinuousOpen Gc Go, hGe⟩

end OMA.PlanarSchoenfliesSource


namespace Outer
open Set Topology Metric
theorem schoenflies (k : sphere (0 : ℂ) 1 → ℂ) (hk : IsEmbedding k) :
    ∃ G : ℂ ≃ₜ ℂ, ∀ z : sphere (0 : ℂ) 1, G z.val = k z := by
  let t : sphere (0 : ℂ) 1 ≃ₜ range k := hk.toHomeomorph
  obtain ⟨c⟩ := OMA.PlanarSchoenfliesSource.oArc_sphere
  obtain ⟨f, _, hf, hft⟩ := OMA.PlanarSchoenfliesSource.exists_bdMatch t
  obtain ⟨G, hG⟩ := OMA.PlanarSchoenfliesSource.exists_homeomorph_of_bdMatch ⟨c.trans t⟩ hf
  exact ⟨G, fun z => (hG z.property).trans (hft z)⟩
end Outer

end
end

section
/-! ## Riemann mapping theorem for bounded domains -/
open Set Metric Filter Topology Complex
namespace Outer

/-- Local Hurwitz: a locally uniform limit of zero-free holomorphic functions has no isolated zero. -/
lemma hurwitz {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set ℂ} (hU : IsOpen U) {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) U) (hlim : TendstoLocallyUniformlyOn f g l U)
    (h0 : ∀ i, ∀ z ∈ U, f i z ≠ 0) {b : ℂ} (hb : b ∈ U) (hne : ∀ᶠ z in 𝓝[≠] b, g z ≠ 0) : g b ≠ 0 := by
  intro hgb
  have hgc : ContinuousOn g U :=
    hlim.continuousOn (Frequently.of_forall fun i => (hf i).continuousOn)
  rw [eventually_nhdsWithin_iff] at hne
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (hU.mem_nhds hb) hne)
  have hsub : closedBall b r ⊆ U := fun z hz => (hrs hz).1
  have hsph : (sphere b r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere b r).exists_isMinOn hsph
    ((hgc.mono (sphere_subset_closedBall.trans hsub)).norm)
  have hm : 0 < ‖g z₀‖ := norm_pos_iff.mpr ((hrs (sphere_subset_closedBall hz₀)).2 (by
    rintro rfl
    have : dist z₀ z₀ = r := hz₀
    simp at this; exact hr.ne this))
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim _ hsub (isCompact_closedBall b r)
  obtain ⟨i, hi⟩ := ((Metric.tendstoUniformlyOn_iff.mp hunif) (‖g z₀‖ / 4) (by positivity)).exists
  have hinv : DiffContOnCl ℂ (fun z => (f i z)⁻¹) (ball b r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball b hr.ne']
    exact ((hf i).mono hsub).inv (fun z hz => h0 i z (hsub hz))
  have hbd := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv
    (C := (3 * ‖g z₀‖ / 4)⁻¹) (by
      intro z hz
      rw [frontier_ball b hr.ne'] at hz
      have h1 := hi z (sphere_subset_closedBall hz)
      have h2 : ‖g z₀‖ ≤ ‖g z‖ := hmin hz
      rw [dist_eq_norm] at h1
      have h3 := norm_sub_norm_le (g z) (f i z)
      rw [norm_inv]
      gcongr
      linarith) (z := b) (subset_closure (mem_ball_self hr))
  have h1 := hi b (mem_closedBall_self hr.le)
  rw [hgb, dist_zero_left] at h1
  have h2 : 0 < ‖f i b‖ := norm_pos_iff.mpr (h0 i b hb)
  rw [norm_inv, inv_le_inv₀ h2 (by positivity)] at hbd
  linarith

/-- Pointwise limits of bounded holomorphic functions are locally uniform. -/
lemma locUnif {ι : Type*} {l : Filter ι} {U : Set ℂ} (hU : IsOpen U) {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) U) (hb : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ 1)
    (hlim : ∀ z ∈ U, Tendsto (fun i => f i z) l (𝓝 (g z))) : TendstoLocallyUniformlyOn f g l U := by
  rcases l.eq_or_neBot with rfl | hl
  · intro u _ x _; exact ⟨univ, univ_mem, by simp⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hU x hx
  have key : ∀ i, ∀ y ∈ ball x r, dist (f i y) (f i x) ≤ 2 / r * dist y x := by
    intro i y hy
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hf i).mono hrs) _ hy
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f i z) (f i x), hb i z (hrs hz), hb i x hx]
  have keyg : ∀ y ∈ ball x r, dist (g y) (g x) ≤ 2 / r * dist y x := fun y hy =>
    le_of_tendsto ((hlim y (hrs hy)).dist (hlim x hx)) (Eventually.of_forall fun i => key i y hy)
  let d := min r (ε * r / 6)
  have hd : 0 < d := by positivity
  refine ⟨ball x d, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hd), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hlim x hx) (ε / 3) (by positivity)] with i hi y hy
  have hy1 : y ∈ ball x r := ball_subset_ball (min_le_left _ _) hy
  have hy2 : dist y x < ε * r / 6 := lt_of_lt_of_le hy (min_le_right _ _)
  have h3 : 2 / r * dist y x < ε / 3 := by
    calc 2 / r * dist y x < 2 / r * (ε * r / 6) := by gcongr
      _ = ε / 3 := by field_simp; norm_num
  have h1 := key i y hy1
  have h2 := keyg y hy1
  calc dist (g y) (f i y) ≤ dist (g y) (g x) + dist (g x) (f i x) + dist (f i x) (f i y) := dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm (g x), dist_comm (f i x) (f i y)]; linarith

/-- The disc automorphism moving `a` to 0. -/
noncomputable def mob (a z : ℂ) : ℂ := (z - a) / (1 - (starRingEnd ℂ) a * z)

lemma mob_den {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - (starRingEnd ℂ) a * z ≠ 0 := by
  intro h
  have h1 : ‖(starRingEnd ℂ) a * z‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

lemma mob_norm {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  have hd := norm_pos_iff.mpr (mob_den ha hz)
  rw [mob, norm_div, div_lt_one hd, ← sq_lt_sq₀ (norm_nonneg _) hd.le, Complex.sq_norm, Complex.sq_norm]
  have h1 : normSq a < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg a]
  have h2 : normSq z < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
  have : normSq (1 - (starRingEnd ℂ) a * z) - normSq (z - a) = (1 - normSq a) * (1 - normSq z) := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]; ring
  nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

lemma mob_inj {a z w : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (h : mob a z = mob a w) : z = w := by
  rw [mob, mob, div_eq_div_iff (mob_den ha hz) (mob_den ha hw)] at h
  have h3 : (z - w) * (1 - (starRingEnd ℂ) a * a) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact sub_eq_zero.mp h4
  · exact absurd h4 (mob_den ha ha)

lemma mob_deriv {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mob a) ((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) ^ 2) z := by
  have h := ((hasDerivAt_id z).sub_const a).div
    (((hasDerivAt_id z).const_mul ((starRingEnd ℂ) a)).const_sub 1) (mob_den ha hz)
  refine h.congr_deriv ?_
  have e : ∀ x y c : ℂ, x = y → x / c = y / c := fun x y c h => by rw [h]
  apply e; simp only [id]; ring

structure Fam (D : Set ℂ) (p : ℂ) (g : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ g D
  maps : ∀ z ∈ D, ‖g z‖ < 1
  inj : InjOn g D
  der : ∀ z ∈ D, deriv g z ≠ 0
  base : g p = 0

/-- Koebe step: a member that misses a point of the disc is not extremal. -/
lemma koebe {D : Set ℂ} (hDo : IsOpen D) (hDc : IsSimplyConnected D) {p : ℂ} (hp : p ∈ D) {g : ℂ → ℂ}
    (hg : Fam D p g) {w : ℂ} (hw : ‖w‖ < 1) (hmiss : ∀ z ∈ D, g z ≠ w) :
    ∃ q, Fam D p q ∧ ‖deriv g p‖ < ‖deriv q p‖ := by
  have hw0 : w ≠ 0 := fun h => hmiss p hp (by rw [hg.base, h])
  have hgd : ∀ z ∈ D, HasDerivAt g (deriv g z) z := fun z hz =>
    (hg.diff.differentiableAt (hDo.mem_nhds hz)).hasDerivAt
  have hmd : ∀ z ∈ D, HasDerivAt (fun z => mob w (g z))
      ((1 - (starRingEnd ℂ) w * w) / (1 - (starRingEnd ℂ) w * g z) ^ 2 * deriv g z) z := fun z hz =>
    (mob_deriv hw (hg.maps z hz)).comp z (hgd z hz)
  obtain ⟨s, hsc, hs⟩ := exists_continuousOn_pow_eq hDc hDo (g := fun z => mob w (g z))
    (fun z hz => (hmd z hz).continuousAt.continuousWithinAt) (by
      rintro ⟨z, hz, h⟩
      rcases div_eq_zero_iff.mp h with h | h
      · exact hmiss z hz (sub_eq_zero.mp h)
      · exact mob_den hw (hg.maps z hz) h) (two_ne_zero)
  have hs1 : ∀ z ∈ D, ‖s z‖ < 1 := by
    intro z hz
    have h1 := mob_norm hw (hg.maps z hz)
    rw [← hs z, norm_pow] at h1
    nlinarith [norm_nonneg (s z)]
  have hm0 : ∀ z ∈ D, mob w (g z) ≠ 0 := by
    intro z hz h
    rcases div_eq_zero_iff.mp h with h | h
    · exact hmiss z hz (sub_eq_zero.mp h)
    · exact mob_den hw (hg.maps z hz) h
  have hs0 : ∀ z ∈ D, s z ≠ 0 := fun z hz h => hm0 z hz (by rw [← hs z, h]; simp)
  have hsd : ∀ z ∈ D, HasDerivAt s
      ((2 * s z)⁻¹ * ((1 - (starRingEnd ℂ) w * w) / (1 - (starRingEnd ℂ) w * g z) ^ 2 * deriv g z)) z := by
    intro z hz
    have hsq : HasDerivAt (fun x : ℂ => x ^ 2) (2 * s z) (s z) := by simpa using hasDerivAt_pow 2 (s z)
    have h2 : (2 * s z) ≠ 0 := mul_ne_zero two_ne_zero (hs0 z hz)
    have hca : ContinuousAt s z := hsc.continuousAt (hDo.mem_nhds hz)
    have hloc := (HasStrictDerivAt.hasStrictFDerivAt_equiv
      (by simpa using (hasStrictDerivAt_pow 2 (s z)) : HasStrictDerivAt (fun x : ℂ => x ^ 2) (2 * s z) (s z)) h2)
    have hL := (by simpa using (hasStrictDerivAt_pow 2 (s z)) :
      HasStrictDerivAt (fun x : ℂ => x ^ 2) (2 * s z) (s z)).to_localInverse h2
    have hev : ∀ᶠ y in 𝓝 z, hloc.localInverse _ _ _ (mob w (g y)) = s y := by
      have := hca.eventually hloc.eventually_left_inverse
      filter_upwards [this] with y hy
      rw [← hs y]; exact hy
    have hL' : HasDerivAt (hloc.localInverse _ _ _) (2 * s z)⁻¹ (mob w (g z)) := by
      rw [← hs z]; exact hL.hasDerivAt
    exact (hL'.comp z (hmd z hz)).congr_of_eventuallyEq (hev.mono fun y hy => hy.symm)
  have hqd : ∀ z ∈ D, HasDerivAt (fun z => mob (s p) (s z)) _ z := fun z hz =>
    (mob_deriv (hs1 p hp) (hs1 z hz)).comp z (hsd z hz)
  have hself : ∀ a : ℂ, ‖a‖ < 1 → 1 - (starRingEnd ℂ) a * a ≠ 0 := fun a ha => mob_den ha ha
  refine ⟨fun z => mob (s p) (s z), ⟨fun z hz => (hqd z hz).differentiableAt.differentiableWithinAt,
    fun z hz => mob_norm (hs1 p hp) (hs1 z hz), ?_, ?_, by simp [mob]⟩, ?_⟩
  · intro x hx y hy h
    have h1 := mob_inj (hs1 p hp) (hs1 x hx) (hs1 y hy) h
    have h2 : mob w (g x) = mob w (g y) := by rw [← hs x, ← hs y, h1]
    exact hg.inj hx hy (mob_inj hw (hg.maps x hx) (hg.maps y hy) h2)
  · intro z hz
    rw [(hqd z hz).deriv]
    exact mul_ne_zero (div_ne_zero (hself _ (hs1 p hp)) (pow_ne_zero _ (mob_den (hs1 p hp) (hs1 z hz))))
      (mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero (hs0 z hz)))
        (mul_ne_zero (div_ne_zero (hself _ hw) (pow_ne_zero _ (mob_den hw (hg.maps z hz)))) (hg.der z hz)))
  · rw [(hqd p hp).deriv, hg.base]
    have hsp : ‖s p‖ ^ 2 = ‖w‖ := by
      rw [← norm_pow, hs p, hg.base]; simp [mob]
    have hc : ∀ a : ℂ, ‖a‖ < 1 → ‖1 - (starRingEnd ℂ) a * a‖ = 1 - ‖a‖ ^ 2 := by
      intro a ha
      rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg]
      nlinarith [norm_nonneg a]
    set t := ‖s p‖ with ht
    have ht0 : 0 < t := norm_pos_iff.mpr (hs0 p hp)
    have ht1 : t < 1 := hs1 p hp
    have hder : 0 < ‖deriv g p‖ := norm_pos_iff.mpr (hg.der p hp)
    have hval : ‖(1 - (starRingEnd ℂ) (s p) * s p) / (1 - (starRingEnd ℂ) (s p) * s p) ^ 2 *
        ((2 * s p)⁻¹ * ((1 - (starRingEnd ℂ) w * w) / (1 - (starRingEnd ℂ) w * 0) ^ 2 * deriv g p))‖
        = (1 + t ^ 2) / (2 * t) * ‖deriv g p‖ := by
      simp only [norm_mul, norm_div, norm_pow, norm_inv, hc _ (hs1 p hp), hc _ hw, mul_zero, sub_zero,
        one_pow, div_one, Complex.norm_ofNat, ← ht, ← hsp]
      have : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp
      ring
    rw [hval]
    have : 1 < (1 + t ^ 2) / (2 * t) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos (sub_pos.mpr ht1)]
    nlinarith

theorem exists_extremal {D : Set ℂ} (hDo : IsOpen D) (hDc : IsPreconnected D) (hDb : Bornology.IsBounded D)
    {p : ℂ} (hp : p ∈ D) : ∃ g, Fam D p g ∧ ∀ q, Fam D p q → ‖deriv q p‖ ≤ ‖deriv g p‖ := by
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hDo p hp
  obtain ⟨R, hR⟩ := hDb.subset_ball p
  have hR0 : 0 < R := by simpa using hR hp
  let A : Set ℝ := {x | ∃ q, Fam D p q ∧ x = ‖deriv q p‖}
  have hbdd : BddAbove A := by
    refine ⟨1 / r, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    apply Complex.norm_deriv_le_div_of_mapsTo_ball (hq.diff.mono hrs) _ hr
    intro z hz
    rw [hq.base, mem_closedBall, dist_zero_right]
    exact (hq.maps z (hrs hz)).le
  have h0d : ∀ z, HasDerivAt (fun z : ℂ => (z - p) / (R : ℂ)) (1 / R) z := fun z =>
    ((hasDerivAt_id z).sub_const p).div_const _
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have h0 : Fam D p (fun z => (z - p) / R) := by
    refine ⟨fun z _ => (h0d z).differentiableAt.differentiableWithinAt, ?_, ?_, ?_, by simp⟩
    · intro z hz
      have := hR hz
      rw [mem_ball, dist_eq_norm] at this
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le, div_lt_one hR0]; exact this
    · intro x _ y _ h
      have := (div_left_inj' hRc).mp h
      exact sub_left_injective this
    · intro z _; rw [(h0d z).deriv]; exact one_div_ne_zero hRc
  have hAne : A.Nonempty := ⟨_, _, h0, rfl⟩
  have hsup : 0 < sSup A := lt_of_lt_of_le (norm_pos_iff.mpr (h0.der p hp)) (le_csSup hbdd ⟨_, h0, rfl⟩)
  obtain ⟨u, -, hulim, huA⟩ := exists_seq_tendsto_sSup hAne hbdd
  choose f hf hfu using huA
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hUt : (U : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hex : ∀ z, ∃ y, z ∈ D → Tendsto (fun n => f n z) U (𝓝 y) ∧ ‖y‖ ≤ 1 := by
    intro z
    by_cases hz : z ∈ D
    · obtain ⟨y, hy, hle⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (U.map fun n => f n z) (by
        rw [le_principal_iff]
        exact Filter.mem_map.mpr (Eventually.of_forall fun n => by simpa using ((hf n).maps z hz).le))
      exact ⟨y, fun _ => ⟨hle, by simpa using hy⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose g hg using hex
  have hlu := locUnif hDo (fun n => (hf n).diff) (fun n z hz => ((hf n).maps z hz).le) (fun z hz => (hg z hz).1)
  have hgd : DifferentiableOn ℂ g D := hlu.differentiableOn (Eventually.of_forall fun n => (hf n).diff) hDo
  have hdl := hlu.deriv (Eventually.of_forall fun n => (hf n).diff) hDo
  have hgp : ‖deriv g p‖ = sSup A := by
    have h1 := (hdl.tendsto_at hp).norm
    have h2 := (hulim.mono_left hUt).congr hfu
    exact tendsto_nhds_unique h1 h2
  have hgan : AnalyticOnNhd ℂ g D := hgd.analyticOnNhd hDo
  have hdp : deriv g p ≠ 0 := norm_pos_iff.mp (hgp ▸ hsup)
  have hbase : g p = 0 := tendsto_nhds_unique (hg p hp).1 (by simp only [(hf _).base]; exact tendsto_const_nhds)
  have hnc : ∀ a ∈ D, ∀ c, ∀ᶠ z in 𝓝[≠] a, g z ≠ c := by
    intro a ha c
    rcases ((hgan a ha).sub (analyticAt_const (v := c))).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have h1 := (hgan.sub analyticOnNhd_const).eqOn_zero_of_preconnected_of_eventuallyEq_zero hDc ha h
      have h2 : g =ᶠ[𝓝 p] fun _ => c := by
        filter_upwards [hDo.mem_nhds hp] with z hz using sub_eq_zero.mp (h1 hz)
      exact hdp (by rw [h2.deriv_eq]; simp)
    · exact h.mono fun z hz => sub_ne_zero.mp hz
  have hinj : InjOn g D := by
    intro a ha b hb hab
    by_contra hne
    have hU' : IsOpen (D \ {a}) := hDo.sdiff isClosed_singleton
    have hlim' : TendstoLocallyUniformlyOn (fun n z => f n z - f n a) (fun z => g z - g a) U (D \ {a}) := by
      have h1 : TendstoLocallyUniformlyOn (fun n (_ : ℂ) => f n a) (fun _ => g a) U (D \ {a}) := by
        rw [Metric.tendstoLocallyUniformlyOn_iff]
        intro ε hε x _
        refine ⟨univ, univ_mem, ?_⟩
        filter_upwards [Metric.tendsto_nhds.mp (hg a ha).1 ε hε] with n hn y _
        rw [dist_comm]; exact hn
      exact (hlu.mono sdiff_subset).sub h1
    refine hurwitz hU' (fun n => ((hf n).diff.mono sdiff_subset).sub_const _) hlim' ?_ (b := b) ⟨hb, fun h => hne h.symm⟩ ?_
      (by simp [hab])
    · intro n z hz h
      exact hz.2 ((hf n).inj hz.1 ha (sub_eq_zero.mp h))
    · exact (hnc b hb (g a)).mono fun z hz => sub_ne_zero.mpr hz
  have hder : ∀ z ∈ D, deriv g z ≠ 0 := by
    intro z hz
    have hdan : AnalyticOnNhd ℂ (deriv g) D := hgan.deriv
    rcases (hdan z hz).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hdan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDc hz h hp) hdp
    · exact hurwitz hDo (fun n => ((hf n).diff.analyticOnNhd hDo).deriv.differentiableOn) hdl
        (fun n => (hf n).der) hz h
  have hmaps : ∀ z ∈ D, ‖g z‖ < 1 := by
    have hop := (hgan.is_constant_or_isOpen hDc).resolve_left (by
      rintro ⟨w, hw⟩
      obtain ⟨z, hz1, hz2⟩ := ((hnc p hp w).and (mem_nhdsWithin_of_mem_nhds (hDo.mem_nhds hp))).exists
      exact hz1 (hw z hz2)) D Subset.rfl hDo
    have hsub : g '' D ⊆ closedBall 0 1 := by
      rintro _ ⟨z, hz, rfl⟩; simpa using (hg z hz).2
    intro z hz
    have := interior_maximal hsub hop (mem_image_of_mem g hz)
    rw [interior_closedBall _ one_ne_zero] at this
    simpa using this
  refine ⟨g, ⟨hgd, hmaps, hinj, hder, hbase⟩, fun q hq => ?_⟩
  rw [hgp]; exact le_csSup hbdd ⟨q, hq, rfl⟩

/-- Riemann mapping theorem for bounded simply connected domains, in the direction disc to domain. -/
theorem riemann {D : Set ℂ} (hDo : IsOpen D) (hDc : IsSimplyConnected D) (hDb : Bornology.IsBounded D)
    {p : ℂ} (hp : p ∈ D) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ InjOn F (ball 0 1) ∧
      F '' ball 0 1 = D ∧ F 0 = p ∧ (∀ z ∈ ball (0 : ℂ) 1, deriv F z ≠ 0) ∧
      ∃ g : ℂ → ℂ, ContinuousOn g D ∧ ∀ z ∈ ball (0 : ℂ) 1, g (F z) = z := by
  have hpre : IsPreconnected D := hDc.isPathConnected.isConnected.isPreconnected
  obtain ⟨g, hg, hmax⟩ := exists_extremal hDo hpre hDb hp
  have hsurj : ∀ w ∈ ball (0 : ℂ) 1, ∃ z ∈ D, g z = w := by
    intro w hw
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq, hlt⟩ := koebe hDo hDc hp hg (by simpa using hw) hcon
    exact absurd (hmax q hq) (not_le.mpr hlt)
  choose! F hFD hFg using hsurj
  have hFl : ∀ z ∈ D, F (g z) = z := fun z hz => by
    have hm : g z ∈ ball (0 : ℂ) 1 := by simpa using hg.maps z hz
    exact hg.inj (hFD _ hm) hz (hFg _ hm)
  have hgan : AnalyticOnNhd ℂ g D := hg.diff.analyticOnNhd hDo
  have hop : ∀ s ⊆ D, IsOpen s → IsOpen (g '' s) := by
    refine (hgan.is_constant_or_isOpen hpre).resolve_left ?_
    rintro ⟨w, hw⟩
    apply hg.der p hp
    have h2 : g =ᶠ[𝓝 p] fun _ => w := by
      filter_upwards [hDo.mem_nhds hp] with z hz using hw z hz
    rw [h2.deriv_eq]; simp
  have hd : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt F (deriv g (F w))⁻¹ w := by
    intro w hw
    have hc : ContinuousAt F w := by
      intro V hV
      obtain ⟨V', hV'V, hV'o, hV'm⟩ := _root_.mem_nhds_iff.mp hV
      have h1 := hop (D ∩ V') inter_subset_left (hDo.inter hV'o)
      refine Filter.mem_map.mpr (mem_of_superset (h1.mem_nhds ⟨F w, ⟨hFD w hw, hV'm⟩, hFg w hw⟩) ?_)
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hFl z hz.1]; exact hV'V hz.2
    exact HasDerivAt.of_local_left_inverse hc
      ((hg.diff.differentiableAt (hDo.mem_nhds (hFD w hw))).hasDerivAt) (hg.der _ (hFD w hw))
      (by filter_upwards [isOpen_ball.mem_nhds hw] with y hy using hFg y hy)
  refine ⟨F, fun w hw => (hd w hw).differentiableAt.differentiableWithinAt, ?_, ?_, ?_, ?_, g, hg.diff.continuousOn, hFg⟩
  · intro a ha b hb h
    rw [← hFg a ha, ← hFg b hb, h]
  · ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact hFD w hw
    · intro hz; exact ⟨g z, by simpa using hg.maps z hz, hFl z hz⟩
  · rw [← hg.base]; exact hFl p hp
  · intro w hw; rw [(hd w hw).deriv]; exact inv_ne_zero (hg.der _ (hFD w hw))

end Outer
end

section
/-! ## Length-area lemma -/
open Set Metric Filter Topology MeasureTheory
open scoped ENNReal
namespace Outer

noncomputable def pt (r t : ℝ) : ℂ := 1 - r * Complex.exp (t * Complex.I)

lemma pt_norm (r t : ℝ) : ‖pt r t‖ ^ 2 = 1 - 2 * r * Real.cos t + r ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, pt, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t

lemma pt_mem {r t : ℝ} (hr : 0 < r) : pt r t ∈ ball (0 : ℂ) 1 ↔ r / 2 < Real.cos t := by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), pt_norm]
  constructor <;> intro h
  · by_contra hc; push Not at hc; nlinarith
  · nlinarith

lemma exists_pt {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz1 : z ∈ sphere (1 : ℂ) r) :
    ∃ t ∈ Ioo (-Real.pi) Real.pi, pt r t = z := by
  have hn : ‖1 - z‖ = r := by rw [← dist_eq_norm, dist_comm]; exact hz1
  have he : pt r (1 - z).arg = z := by
    have := Complex.norm_mul_exp_arg_mul_I (1 - z)
    rw [hn] at this; rw [pt, this]; ring
  refine ⟨_, ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun h => ?_⟩, he⟩
  have h2 := (pt_mem (t := (1 - z).arg) hr).mp (by rw [he]; exact hz)
  rw [h, Real.cos_pi] at h2; linarith

lemma pt_arc {r a b t : ℝ} (hr : 0 < r) (ha : a ∈ Ioo (-Real.pi) Real.pi) (hb : b ∈ Ioo (-Real.pi) Real.pi)
    (hpa : pt r a ∈ ball (0 : ℂ) 1) (hpb : pt r b ∈ ball (0 : ℂ) 1) (ht : t ∈ Icc a b) : pt r t ∈ ball (0 : ℂ) 1 := by
  rw [pt_mem hr] at *
  have hm : |t| ≤ max |a| |b| := abs_le_max_abs_abs ht.1 ht.2
  rcases le_max_iff.mp hm with h | h
  · refine hpa.trans_le ?_
    rw [← Real.cos_abs t, ← Real.cos_abs a]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (abs_lt.mpr ha).le h
  · refine hpb.trans_le ?_
    rw [← Real.cos_abs t, ← Real.cos_abs b]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (abs_lt.mpr hb).le h

noncomputable def dens (F : ℂ → ℂ) : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator fun z => ENNReal.ofReal (‖deriv F z‖ ^ 2)

lemma dens_meas (F : ℂ → ℂ) : Measurable (dens F) :=
  (((measurable_deriv F).norm.pow_const 2).ennreal_ofReal).indicator measurableSet_ball

lemma dens_int {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1)) (hi : InjOn F (ball 0 1)) :
    ∫⁻ z, dens F z = volume (F '' ball 0 1) := by
  rw [dens, lintegral_indicator measurableSet_ball, ← lintegral_abs_det_fderiv_eq_addHaar_image volume measurableSet_ball
    (f' := fun z => ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ)) _ hi]
  · refine lintegral_congr fun z => ?_
    congr 1
    have h : ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ).det = ‖deriv F z‖ ^ 2 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, Complex.sq_norm,
        Complex.normSq_apply]
      simp [LinearMap.toMatrix_apply]
    rw [h, abs_of_nonneg (by positivity)]
  · intro z hz
    exact ((hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- Energy on one arc controls the oscillation there. -/
lemma arc_bound {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1)) {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    {a b : ℝ} (hab : a ≤ b) (ha : a ∈ Ioo (-Real.pi) Real.pi) (hb : b ∈ Ioo (-Real.pi) Real.pi)
    (hpa : pt r a ∈ ball (0 : ℂ) 1) (hpb : pt r b ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal ‖F (pt r b) - F (pt r a)‖ ≤ ENNReal.ofReal (2 * Real.pi * η) +
      ENNReal.ofReal (r ^ 2 / η) * ∫⁻ t in Ioo (-Real.pi) Real.pi, dens F (pt r t) := by
  have hmem : ∀ t ∈ Icc a b, pt r t ∈ ball (0 : ℂ) 1 := fun t ht => pt_arc hr ha hb hpa hpb ht
  have hpd : ∀ t : ℝ, HasDerivAt (pt r) (-(r * (Complex.exp (t * Complex.I) * Complex.I))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) (Complex.exp (t * Complex.I) * (1 * Complex.I)) t :=
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
    rw [one_mul] at h1
    exact (h1.const_mul (r : ℂ)).const_sub 1
  have hFd : ∀ t ∈ Icc a b, HasDerivAt (fun t => F (pt r t))
      (deriv F (pt r t) * -(r * (Complex.exp (t * Complex.I) * Complex.I))) t := fun t ht =>
    ((hd.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt.scomp t (hpd t)).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have hcd : ContDiffOn ℝ 1 (fun t => F (pt r t)) (Icc a b) := by
    have h1 : ContDiffOn ℝ 1 F (ball 0 1) := (hd.contDiffOn isOpen_ball).restrict_scalars ℝ
    have h2 : ContDiff ℝ 1 (pt r) := by
      unfold pt
      exact contDiff_const.sub (contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))
    exact h1.comp h2.contDiffOn hmem
  have h1 := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcd hab
  rw [← ofReal_norm] at h1
  refine h1.trans ?_
  have h2 : ∀ t ∈ Icc a b, ‖deriv (fun t => F (pt r t)) t‖ₑ ≤
      ENNReal.ofReal η + ENNReal.ofReal (r ^ 2 / η) * dens F (pt r t) := by
    intro t ht
    rw [(hFd t ht).deriv, ← ofReal_norm, dens, indicator_of_mem (hmem t ht), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hη.le (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have : ‖deriv F (pt r t) * -(r * (Complex.exp (t * Complex.I) * Complex.I))‖ = r * ‖deriv F (pt r t)‖ := by
      rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg hr.le]; ring
    rw [this]
    have e : r ^ 2 / η * ‖deriv F (pt r t)‖ ^ 2 = (r * ‖deriv F (pt r t)‖) ^ 2 / η := by ring
    rw [e, ← sub_nonneg]
    set x := r * ‖deriv F (pt r t)‖
    have : η + x ^ 2 / η - x = ((x - η / 2) ^ 2 + 3 / 4 * η ^ 2) / η := by field_simp; ring
    rw [this]; positivity
  have hsub : Icc a b ⊆ Ioo (-Real.pi) Real.pi := fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  have hm : Measurable fun t => dens F (pt r t) :=
    (dens_meas F).comp (by unfold pt; fun_prop)
  calc ∫⁻ t in Icc a b, ‖deriv (fun t => F (pt r t)) t‖ₑ
      ≤ ∫⁻ t in Icc a b, (ENNReal.ofReal η + ENNReal.ofReal (r ^ 2 / η) * dens F (pt r t)) :=
        setLIntegral_mono (measurable_const.add (hm.const_mul _)) h2
    _ ≤ ∫⁻ t in Ioo (-Real.pi) Real.pi, (ENNReal.ofReal η + ENNReal.ofReal (r ^ 2 / η) * dens F (pt r t)) :=
        lintegral_mono_set hsub
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ hm]
        congr 1
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hη.le]; congr 1; ring

lemma inv_top {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) : ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (c / r) = ⊤ := by
  by_contra h
  have h1 : IntegrableOn (fun r : ℝ => c / r) (Ioo 0 δ) := by
    refine ⟨(measurable_const.div measurable_id).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact lt_top_iff_ne_top.mpr h
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr using (div_pos hc hr.1).le
  have h2 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le]
    have := h1.const_mul c⁻¹
    refine IntegrableOn.congr_fun this (fun r _ => ?_) measurableSet_Ioo
    field_simp
  rcases intervalIntegrable_inv_iff.mp h2 with h3 | h3
  · exact hδ.ne h3
  · exact h3 (by simp)

lemma la_one {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1)) (hi : InjOn F (ball 0 1))
    (hv : volume (F '' ball 0 1) ≠ ⊤) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r ∈ Ioo 0 δ, ∀ z ∈ ball (0 : ℂ) 1 ∩ sphere 1 r, ∀ w ∈ ball (0 : ℂ) 1 ∩ sphere 1 r, ‖F z - F w‖ ≤ ε := by
  by_contra hcon
  push Not at hcon
  let η := ε / (4 * Real.pi)
  have hη : 0 < η := by positivity
  let A : ℝ → ℝ≥0∞ := fun r => ∫⁻ t in Ioo (-Real.pi) Real.pi, dens F (pt r t)
  have hlow : ∀ r ∈ Ioo 0 δ, ENNReal.ofReal (η * ε / 2 / r) ≤ ENNReal.ofReal r * A r := by
    intro r hr
    obtain ⟨z, hz, w, hw, hlt⟩ := hcon r hr
    obtain ⟨a, ha, rfl⟩ := exists_pt hr.1 hz.1 hz.2
    obtain ⟨b, hb, rfl⟩ := exists_pt hr.1 hw.1 hw.2
    have key : ENNReal.ofReal ε ≤ ENNReal.ofReal (2 * Real.pi * η) + ENNReal.ofReal (r ^ 2 / η) * A r := by
      rcases le_total a b with h | h
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (arc_bound hd hr.1 hη h ha hb hz.1 hw.1)
        rw [norm_sub_rev]; exact hlt.le
      · exact le_trans (ENNReal.ofReal_le_ofReal hlt.le) (arc_bound hd hr.1 hη h hb ha hw.1 hz.1)
    have e1 : 2 * Real.pi * η = ε / 2 := by simp only [η]; field_simp; ring
    rw [e1] at key
    have h2 : ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal (r ^ 2 / η) * A r := by
      have e2 : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      rw [e2] at key
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp key
    have hr0 := hr.1
    calc ENNReal.ofReal (η * ε / 2 / r) = ENNReal.ofReal (η / r) * ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (η / r) * (ENNReal.ofReal (r ^ 2 / η) * A r) := by gcongr
      _ = ENNReal.ofReal r * A r := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * dens F (pt p.1 p.2) :=
    (measurable_fst.ennreal_ofReal).mul ((dens_meas F).comp (by unfold pt; fun_prop))
  have hpolar : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * A r = ∫⁻ z, dens F z := by
    rw [← lintegral_sub_left_eq_self (dens F) 1, ← Complex.lintegral_comp_polarCoord_symm]
    have e : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
    have e2 : ∀ p : ℝ × ℝ, ENNReal.ofReal p.1 • dens F (1 - Complex.polarCoord.symm p)
        = ENNReal.ofReal p.1 * dens F (pt p.1 p.2) := by
      intro p
      rw [Complex.polarCoord_symm_apply, pt, Complex.exp_mul_I]; simp
    simp only [e2, e]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun r => ?_
    exact (lintegral_const_mul _ ((dens_meas F).comp (by unfold pt; fun_prop))).symm
  have : (⊤ : ℝ≥0∞) ≤ volume (F '' ball 0 1) := by
    rw [← dens_int hd hi, ← hpolar, ← inv_top hδ (c := η * ε / 2) (by positivity)]
    exact (setLIntegral_mono' measurableSet_Ioo hlow).trans (lintegral_mono_set Ioo_subset_Ioi_self)
  exact hv (top_le_iff.mp this)

/-- Length-area lemma: arbitrarily small circular arcs at a boundary point have small images. -/
theorem length_area {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1)) (hi : InjOn F (ball 0 1))
    (hv : volume (F '' ball 0 1) ≠ ⊤) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r ∈ Ioo 0 δ, ∀ z ∈ ball (0 : ℂ) 1 ∩ sphere ζ r, ∀ w ∈ ball (0 : ℂ) 1 ∩ sphere ζ r, ‖F z - F w‖ ≤ ε := by
  have h0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ]; exact one_pos)
  have hmaps : MapsTo (fun z => ζ * z) (ball (0 : ℂ) 1) (ball 0 1) := by
    intro z hz; simpa [hζ] using hz
  have himg : (fun z => F (ζ * z)) '' ball 0 1 ⊆ F '' ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hmaps hz, rfl⟩
  obtain ⟨r, hr, h⟩ := la_one (F := fun z => F (ζ * z))
    (hd.comp ((differentiable_id.const_mul ζ).differentiableOn) hmaps)
    (fun x hx y hy hxy => mul_left_cancel₀ h0 (hi (hmaps hx) (hmaps hy) hxy))
    (ne_top_of_le_ne_top hv (measure_mono himg)) hε hδ
  have hback : ∀ z ∈ ball (0 : ℂ) 1 ∩ sphere ζ r, ζ⁻¹ * z ∈ ball (0 : ℂ) 1 ∩ sphere 1 r := by
    intro z hz
    refine ⟨by simpa [hζ] using hz.1, ?_⟩
    have : ζ⁻¹ * z - 1 = ζ⁻¹ * (z - ζ) := by field_simp
    rw [mem_sphere, dist_eq_norm, this, norm_mul, norm_inv, hζ, inv_one, one_mul, ← dist_eq_norm]; exact hz.2
  refine ⟨r, hr, fun z hz w hw => ?_⟩
  have := h _ (hback z hz) _ (hback w hw)
  simpa [mul_inv_cancel_left₀ h0] using this

end Outer
end

section
/-! ## Boundary extension (Carathéodory) -/
open Set Metric Filter Topology MeasureTheory
namespace Outer

lemma crossing {T : Set ℂ} (hT : IsPreconnected T) {ζ a b : ℂ} {r : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (h1 : dist a ζ < r) (h2 : r < dist b ζ) : ∃ c ∈ T, dist c ζ = r :=
  hT.intermediate_value ha hb (f := fun z => dist z ζ) (by fun_prop) ⟨h1.le, h2.le⟩

lemma avoid {x y : ℂ} {η s : ℝ} (hy : ‖y‖ < 1) (hx : 1 - η / 2 < ‖x‖) (hxy : 3 * η / 2 ≤ ‖y - x‖)
    (h1 : s ≤ 1) (h0 : 0 ≤ s) : η / 2 ≤ ‖s • y - x‖ := by
  by_contra hc
  push Not at hc
  have a := norm_sub_norm_le x (s • y)
  rw [norm_sub_rev] at a
  have b : ‖y - s • y‖ = ‖y‖ - ‖s • y‖ := by
    rw [show y - s • y = (1 - s) • y by rw [sub_smul, one_smul], norm_smul, norm_smul,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]; ring
  have c := norm_sub_le_norm_sub_add_norm_sub y (s • y) x
  linarith

/-- Data of a conformal parametrization of a Jordan domain `h '' ball`. -/
structure Dat (h : ℂ ≃ₜ ℂ) (F g : ℂ → ℂ) : Prop where
  hd : DifferentiableOn ℂ F (ball 0 1)
  hi : InjOn F (ball 0 1)
  him : F '' ball 0 1 = h '' ball 0 1
  hg : ContinuousOn g (h '' ball 0 1)
  hgF : ∀ z ∈ ball (0 : ℂ) 1, g (F z) = z

namespace Dat
variable {h : ℂ ≃ₜ ℂ} {F g : ℂ → ℂ} (D : Dat h F g)
include D

lemma f_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : h.symm (F z) ∈ ball (0 : ℂ) 1 := by
  obtain ⟨y, hy, e⟩ := D.him.subset (mem_image_of_mem F hz)
  rw [← e, h.symm_apply_apply]; exact hy

lemma k_spec {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) : g (h y) ∈ ball (0 : ℂ) 1 ∧ F (g (h y)) = h y := by
  obtain ⟨z, hz, e⟩ := D.him.symm.subset (mem_image_of_mem h hy)
  rw [← e, D.hgF z hz]; exact ⟨hz, rfl⟩

lemma k_cont : ContinuousOn (fun y => g (h y)) (ball 0 1) :=
  D.hg.comp h.continuous.continuousOn (fun _ hy => mem_image_of_mem h hy)

lemma proper {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) 1, 1 - δ < ‖z‖ → 1 - η < ‖h.symm (F z)‖ := by
  have hsub : closedBall (0 : ℂ) (1 - η) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have hc := ((isCompact_closedBall (0 : ℂ) (1 - η)).image_of_continuousOn (D.k_cont.mono hsub)).isClosed
  obtain ⟨r, hr, hs⟩ := exists_lt_subset_ball hc (x := 0) (r := 1)
    (by rintro _ ⟨y, hy, rfl⟩; exact (D.k_spec (hsub hy)).1)
  refine ⟨1 - r, by linarith, fun z hz hzr => ?_⟩
  by_contra hcon
  push Not at hcon
  have hm : z ∈ (fun y => g (h y)) '' closedBall (0 : ℂ) (1 - η) :=
    ⟨h.symm (F z), by simpa using hcon, by simp only [h.apply_symm_apply]; exact D.hgF z hz⟩
  have := hs hm
  rw [mem_ball_zero_iff] at this; linarith

lemma small_side {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z ∈ ball (0 : ℂ) 1 ∩ ball ζ r, ∀ w ∈ ball (0 : ℂ) 1 ∩ ball ζ r, dist (F z) (F w) < ε := by
  have hK := isCompact_closedBall (0 : ℂ) 1
  obtain ⟨τ, hτ, uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous h.continuous.continuousOn) ε hε
  let η := min (τ / 4) (1 / 4)
  have hη : 0 < η := by positivity
  have hη1 : η ≤ τ / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 4 := min_le_right _ _
  obtain ⟨ε', hε', uc'⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.image h.continuous).uniformContinuousOn_of_continuous h.symm.continuous.continuousOn) (η / 2) (by positivity)
  obtain ⟨δ, hδ, hprop⟩ := D.proper (η := η / 2) (by positivity)
  have hFm : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ h '' closedBall 0 1 := fun z hz =>
    image_mono ball_subset_closedBall (D.him.subset (mem_image_of_mem F hz))
  have hvol : volume (F '' ball 0 1) ≠ ⊤ := by
    rw [D.him]
    exact ne_top_of_le_ne_top (hK.image h.continuous).measure_lt_top.ne (measure_mono (image_mono ball_subset_closedBall))
  obtain ⟨r, hr, harc⟩ := length_area D.hd D.hi hvol hζ (half_pos hε') hδ
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hbase : r < dist (g (h 0)) ζ := by
    have h1 : ‖g (h 0)‖ ≤ 1 - δ := by
      by_contra hc
      push Not at hc
      have := hprop _ (D.k_spec h0b).1 hc
      rw [(D.k_spec h0b).2, h.symm_apply_apply, norm_zero] at this; linarith
    have h2 := norm_sub_norm_le ζ (g (h 0))
    rw [dist_comm, dist_eq_norm]; linarith [hr.2]
  have hfar : ∀ z₀ ∈ ball (0 : ℂ) 1 ∩ sphere ζ r, ∀ z ∈ ball (0 : ℂ) 1 ∩ ball ζ r,
      ‖h.symm (F z) - h.symm (F z₀)‖ < 3 * η / 2 := by
    intro z₀ hz₀ z hz
    by_contra hc
    push Not at hc
    have hx : 1 - η / 2 < ‖h.symm (F z₀)‖ := by
      apply hprop _ hz₀.1
      have h2 := norm_sub_norm_le ζ z₀
      have h3 : ‖ζ - z₀‖ = r := by rw [← dist_eq_norm, dist_comm]; exact hz₀.2
      linarith [hr.2]
    have hy := D.f_mem hz.1
    rw [mem_ball_zero_iff] at hy
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, s • h.symm (F z) ∈ ball (0 : ℂ) 1 := by
      intro s hs
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
      nlinarith [norm_nonneg (h.symm (F z)), hs.2]
    have hT : IsPreconnected ((fun s : ℝ => g (h (s • h.symm (F z)))) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (D.k_cont.comp (by fun_prop) hseg)
    obtain ⟨_, ⟨s, hs, rfl⟩, hcr⟩ := crossing hT (a := z) (b := g (h 0))
      ⟨1, by simp, by simp [D.hgF z hz.1]⟩ ⟨0, by simp, by simp⟩ hz.2 hbase
    obtain ⟨m1, m2⟩ := D.k_spec (hseg s hs)
    have hle := avoid hy hx hc hs.2 hs.1
    have h4 := uc' _ (hFm _ m1) _ (hFm _ hz₀.1) (by
      rw [dist_eq_norm]; linarith [harc _ ⟨m1, hcr⟩ z₀ hz₀])
    rw [m2, h.symm_apply_apply, dist_eq_norm] at h4
    linarith
  refine ⟨r, hr.1, fun z hz w hw => ?_⟩
  obtain ⟨z₀, hz₀, hz₀'⟩ := crossing (convex_ball (0 : ℂ) 1).isPreconnected hz.1 (D.k_spec h0b).1 hz.2 hbase
  have a := hfar z₀ ⟨hz₀, hz₀'⟩ z hz
  have b := hfar z₀ ⟨hz₀, hz₀'⟩ w hw
  have := uc _ (ball_subset_closedBall (D.f_mem hz.1)) _ (ball_subset_closedBall (D.f_mem hw.1)) (by
    rw [dist_eq_norm]
    calc ‖h.symm (F z) - h.symm (F w)‖ = ‖(h.symm (F z) - h.symm (F z₀)) - (h.symm (F w) - h.symm (F z₀))‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ < τ := by linarith)
  simpa using this

lemma exists_ext : ∃ G : ℂ → ℂ, ContinuousOn G (closedBall 0 1) ∧ EqOn G F (ball 0 1) ∧
    ∀ z ∈ sphere (0 : ℂ) 1, ‖h.symm (G z)‖ = 1 := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hin : ∀ z ∈ ball (0 : ℂ) 1, Tendsto F (𝓝[ball 0 1] z) (𝓝 (F z)) := fun z hz => D.hd.continuousOn z hz
  have hlim : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ y, Tendsto F (𝓝[ball 0 1] z) (𝓝 y) := by
    intro z hz
    rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with h1 | h1
    · exact ⟨_, hin z (by simpa using h1)⟩
    have : (𝓝[ball (0 : ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ hz)
    rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨r, hr, hs⟩ := D.small_side h1 hε
    refine ⟨F '' (ball 0 1 ∩ ball z r), image_mem_map (inter_mem_nhdsWithin _ (ball_mem_nhds z hr)), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hs a ha b hb
  refine ⟨extendFrom (ball 0 1) F, continuousOn_extendFrom (by rw [hcl]) hlim, fun z hz =>
    extendFrom_eq (subset_closure hz) (hin z hz), fun z hz => ?_⟩
  have hz' := sphere_subset_closedBall hz
  have : (𝓝[ball (0 : ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ hz')
  have ht := tendsto_extendFrom (hlim z hz')
  have ht2 : Tendsto (fun w => ‖h.symm (F w)‖) (𝓝[ball 0 1] z) (𝓝 ‖h.symm (extendFrom (ball 0 1) F z)‖) :=
    ((h.symm.continuous.tendsto _).comp ht).norm
  apply le_antisymm
  · exact le_of_tendsto ht2 (by
      filter_upwards [self_mem_nhdsWithin] with w hw using (mem_ball_zero_iff.mp (D.f_mem hw)).le)
  · refine le_of_forall_sub_le fun η hη => ?_
    obtain ⟨δ, hδ, hp⟩ := D.proper hη
    refine ge_of_tendsto ht2 ?_
    have hn : ∀ᶠ w in 𝓝[ball (0 : ℂ) 1] z, 1 - δ < ‖w‖ :=
      (continuous_norm.continuousWithinAt).eventually (lt_mem_nhds (by
        show 1 - δ < ‖z‖
        rw [mem_sphere_zero_iff_norm.mp hz]; linarith))
    filter_upwards [self_mem_nhdsWithin, hn] with w hw hw2 using (hp w hw hw2).le

end Dat

/-- A function continuous on the disc and holomorphic inside is not equal on an open part of the circle to a value
it omits at the centre. -/
lemma no_const_arc {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G (ball 0 1)) {O : Set ℂ} (hO : IsOpen O) {ζ q : ℂ}
    (hζ : ‖ζ‖ = 1) (hζO : ζ ∈ O) (hq : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ O → G z = q) : G 0 = q := by
  have hcov : sphere (0 : ℂ) 1 ⊆ ⋃ a : sphere (0 : ℂ) 1, (fun z => (a : ℂ) * z) ⁻¹' O := by
    intro z hz
    have hz1 := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz1]; exact one_pos)
    exact mem_iUnion.mpr ⟨⟨ζ / z, by simp [hζ, hz1]⟩, by simpa [hz0] using hζO⟩
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover _ (fun a => hO.preimage (by fun_prop)) hcov
  have hP : DiffContOnCl ℂ (fun z => ∏ a ∈ t, (G ((a : ℂ) * z) - q)) (ball 0 1) := by
    have hm : ∀ a : sphere (0 : ℂ) 1, MapsTo (fun z => (a : ℂ) * z) (ball (0 : ℂ) 1) (ball 0 1) := by
      intro a z hz
      have := mem_sphere_zero_iff_norm.mp a.2
      simpa [this] using hz
    have hf : ∀ a : sphere (0 : ℂ) 1, DiffContOnCl ℂ (fun z => G ((a : ℂ) * z) - q) (ball 0 1) := fun a =>
      (hG.comp ((differentiable_id.const_mul (a : ℂ)).diffContOnCl) (hm a)).sub_const q
    refine ⟨DifferentiableOn.fun_finsetProd fun a _ => (hf a).1, continuousOn_finsetProd _ fun a _ => (hf a).2⟩
  have h0 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hP (C := 0) (by
    intro z hz
    rw [frontier_ball _ one_ne_zero] at hz
    obtain ⟨a, ha, haO⟩ := mem_iUnion₂.mp (ht hz)
    rw [Finset.prod_eq_zero ha, norm_zero]
    rw [hq _ _ haO, sub_self]
    have h1 := mem_sphere_zero_iff_norm.mp a.2
    simpa [h1] using hz) (z := 0) (subset_closure (mem_ball_self one_pos))
  obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.mp (norm_le_zero_iff.mp h0)
  simpa [sub_eq_zero] using ha

noncomputable def side (a b z : ℂ) : ℝ := ((z - a) * (starRingEnd ℂ) (b - a)).im

lemma side_zero {a b z : ℂ} (hab : a ≠ b) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1) (h : side a b z = 0) :
    z = a ∨ z = b := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hN : 0 < Complex.normSq (b - a) := Complex.normSq_pos.mpr hd
  let t : ℝ := ((z - a) * (starRingEnd ℂ) (b - a)).re / Complex.normSq (b - a)
  have ht : z - a = t * (b - a) := by
    have h1 : (z - a) * (starRingEnd ℂ) (b - a) = ((t * Complex.normSq (b - a) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [t, Complex.ofReal_re]; field_simp
      · simpa [side] using h
    have h2 : (z - a) * ((starRingEnd ℂ) (b - a) * (b - a)) = t * (b - a) * ((starRingEnd ℂ) (b - a) * (b - a)) := by
      rw [← mul_assoc, h1]; push_cast; rw [Complex.normSq_eq_conj_mul_self]; ring
    exact mul_right_cancel₀ (mul_ne_zero ((map_ne_zero _).mpr hd) hd) h2
  have n1 : a.re * a.re + a.im * a.im = 1 := by rw [← Complex.normSq_apply, ← Complex.sq_norm, ha]; norm_num
  have n2 : b.re * b.re + b.im * b.im = 1 := by rw [← Complex.normSq_apply, ← Complex.sq_norm, hb]; norm_num
  have n3 : z.re * z.re + z.im * z.im = 1 := by rw [← Complex.normSq_apply, ← Complex.sq_norm, hz]; norm_num
  have r1 : z.re = a.re + t * (b.re - a.re) := by have := congrArg Complex.re ht; simp at this; linarith
  have r2 : z.im = a.im + t * (b.im - a.im) := by have := congrArg Complex.im ht; simp at this; linarith
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hN
  rw [r1, r2] at n3
  have : t * (t - 1) * ((b.re - a.re) * (b.re - a.re) + (b.im - a.im) * (b.im - a.im)) = 0 := by
    linear_combination n3 - (1 - t) * n1 - t * n2
  rcases mul_eq_zero.mp this with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · left; rw [h4] at ht; simpa [sub_eq_zero] using ht
    · right
      have h5 : t = 1 := by linarith
      rw [h5] at ht; simpa using ht
  · exact absurd h3 hN.ne'

lemma side_both {a b : ℂ} (hab : a ≠ b) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (∃ z, ‖z‖ = 1 ∧ 0 < side a b z) ∧ ∃ z, ‖z‖ = 1 ∧ side a b z < 0 := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  set d := b - a with hdd
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have n1 : a.re * a.re + a.im * a.im = 1 := by rw [← Complex.normSq_apply, ← Complex.sq_norm, ha]; norm_num
  have n2 : (a.re + d.re) * (a.re + d.re) + (a.im + d.im) * (a.im + d.im) = 1 := by
    have : b = a + d := by rw [hdd]; ring
    rw [← Complex.add_re, ← Complex.add_im, ← this, ← Complex.normSq_apply, ← Complex.sq_norm, hb]; norm_num
  have n3 : ‖d‖ ^ 2 = d.re * d.re + d.im * d.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  let R := a.re * d.re + a.im * d.im
  let J := a.im * d.re - a.re * d.im
  have hR : R = -‖d‖ ^ 2 / 2 := by simp only [R]; rw [n3]; linarith
  have hJ : R ^ 2 + J ^ 2 = ‖d‖ ^ 2 := by
    simp only [R, J]; rw [n3]; linear_combination (d.re * d.re + d.im * d.im) * n1
  have hJ2 : J ^ 2 < ‖d‖ ^ 2 := by
    have : 0 < R ^ 2 := by
      have h1 : R ≠ 0 := by rw [hR]; have := pow_pos hn 2; intro h2; linarith
      positivity
    linarith
  have hJ3 := abs_lt_of_sq_lt_sq' hJ2 hn.le
  have hu : ∀ s : ℝ, side a b (s * Complex.I * d / ‖d‖) = s * ‖d‖ - J := by
    intro s
    have e : (s * Complex.I * d / ‖d‖ - a) * (starRingEnd ℂ) d = (s * ‖d‖ : ℝ) * Complex.I - a * (starRingEnd ℂ) d := by
      have h1 : d * (starRingEnd ℂ) d = (‖d‖ : ℂ) ^ 2 := by rw [Complex.mul_conj, ← Complex.sq_norm]; push_cast; rfl
      have h2 : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      push_cast
      linear_combination (s : ℂ) * Complex.I * h1
    rw [side, ← hdd, e]
    simp [J]; ring
  have hone : ∀ s : ℝ, |s| = 1 → ‖(s * Complex.I * d / ‖d‖ : ℂ)‖ = 1 := by
    intro s hs; simp [hs, hn.ne']
  refine ⟨⟨_, hone 1 (by simp), ?_⟩, ⟨_, hone (-1) (by simp), ?_⟩⟩
  · rw [hu]; linarith [hJ3.2]
  · rw [hu]; linarith [hJ3.1]

lemma arg_rep {p x : ℂ} (hp : ‖p‖ = 1) : -p * (‖x‖ * Complex.exp (((-x / p).arg : ℝ) * Complex.I)) = x := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (by rw [hp]; exact one_pos)
  have h := Complex.norm_mul_exp_arg_mul_I (-x / p)
  rw [norm_div, norm_neg, hp, div_one] at h
  rw [h]; field_simp

theorem carath {h : ℂ ≃ₜ ℂ} {F g : ℂ → ℂ} (D : Dat h F g) : ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (ball 0 1) ∧
    EqOn G F (ball 0 1) ∧ (∀ z ∈ sphere (0 : ℂ) 1, ‖h.symm (G z)‖ = 1) ∧ InjOn G (sphere 0 1) := by
  obtain ⟨G, hGc, hGF, hG1⟩ := D.exists_ext
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hdc : DiffContOnCl ℂ G (ball 0 1) := ⟨D.hd.congr hGF, by rw [hcl]; exact hGc⟩
  refine ⟨G, hdc, hGF, hG1, ?_⟩
  intro a ha b hb hab
  by_contra hne
  have ha1 := mem_sphere_zero_iff_norm.mp ha
  have hb1 := mem_sphere_zero_iff_norm.mp hb
  let β : ℂ → ℂ := fun z => h.symm (G z)
  have hβc : ContinuousOn β (closedBall 0 1) := h.symm.continuous.comp_continuousOn hGc
  have hβb : ∀ z ∈ ball (0 : ℂ) 1, β z ∈ ball (0 : ℂ) 1 := fun z hz => by
    show h.symm (G z) ∈ _; rw [hGF hz]; exact D.f_mem hz
  set p := β a with hp
  have hp1 : ‖p‖ = 1 := hG1 a ha
  have hp0 : p ≠ 0 := norm_pos_iff.mp (by rw [hp1]; exact one_pos)
  have hpb : β b = p := by simp only [hp, β, hab]
  have hsc : Continuous (side a b) := by unfold side; fun_prop
  -- the value at the boundary is never attained at the centre
  have hcen : G 0 ≠ G a := by
    intro e
    have h1 := hβb 0 (mem_ball_self one_pos)
    have h2 : β 0 = p := by simp only [hp, β, e]
    rw [h2, mem_ball_zero_iff, hp1] at h1; exact lt_irrefl _ h1
  have key : (∀ z ∈ sphere (0 : ℂ) 1, 0 < side a b z → β z = p) ∨ (∀ z ∈ sphere (0 : ℂ) 1, side a b z < 0 → β z = p) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨u, hu, hus, hup⟩, v, hv, hvs, hvp⟩ := hcon
    let K := β '' (closedBall 0 1 ∩ {z | side a b z = 0})
    have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right (isClosed_eq hsc continuous_const)).image_of_continuousOn
      (hβc.mono inter_subset_left)
    have hKp : ∀ x ∈ K, ‖x‖ = 1 → x = p := by
      rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩ hx
      rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with h1 | h1
      · have := mem_ball_zero_iff.mp (hβb z (by simpa using h1)); linarith
      · rcases side_zero hne ha1 hb1 h1 hz0 with rfl | rfl
        · rfl
        · exact hpb
    have hslit : ∀ x : ℂ, ‖x‖ = 1 → x ≠ p → -x / p ∈ Complex.slitPlane := by
      intro x hx hxp
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun e => hxp ?_, div_ne_zero (neg_ne_zero.mpr (norm_pos_iff.mp (by rw [hx]; exact one_pos))) hp0⟩
      have := arg_rep (x := x) hp1
      rw [e, hx, Complex.exp_pi_mul_I] at this
      rw [← this]; simp
    have harg : ∀ x : ℂ, ‖x‖ = 1 → x ≠ p → |(-x / p).arg| < Real.pi := by
      intro x hx hxp
      exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
        (Complex.mem_slitPlane_iff_arg.mp (hslit x hx hxp)).1⟩
    obtain ⟨τ, hτ1, hτ2⟩ := exists_between (max_lt (harg _ (hG1 u hu) hup) (harg _ (hG1 v hv) hvp))
    have hτ0 : 0 ≤ τ := (abs_nonneg _).trans ((le_max_left _ _).trans hτ1.le)
    let m : ℝ × ℝ → ℂ := fun q => -p * (q.1 * Complex.exp (q.2 * Complex.I))
    have hmc : Continuous m := by fun_prop
    let C := (Icc (0 : ℝ) 1 ×ˢ Icc (-τ) τ) ∩ m ⁻¹' K
    have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).inter_right (hK.isClosed.preimage hmc)
    have hC1 : ∀ q ∈ C, q.1 ≠ 1 := by
      rintro ⟨r, t⟩ ⟨⟨_, ht⟩, hq⟩ (rfl : r = 1)
      have e1 := hKp _ hq (by simp [m, hp1])
      have e2 : Complex.exp (t * Complex.I) = -1 := by
        have : -p * (Complex.exp (t * Complex.I) + 1) = 0 := by simp only [m] at e1; push_cast at e1; linear_combination e1
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd h1 (neg_ne_zero.mpr hp0)
        · exact eq_neg_of_add_eq_zero_left h1
      have e3 := Complex.arg_exp_mul_I t
      rw [e2, Complex.arg_neg_one, toIocMod_eq_self _ |>.mpr] at e3
      · linarith [ht.2]
      · constructor <;> linarith [ht.1, ht.2]
    obtain ⟨ρ, hρ, hρC⟩ : ∃ ρ < (1 : ℝ), ∀ q ∈ C, q.1 ≤ ρ := by
      rcases C.eq_empty_or_nonempty with h0 | h0
      · exact ⟨0, one_pos, by simp [h0]⟩
      · obtain ⟨q, hq, hmax⟩ := hC.exists_isMaxOn h0 continuous_fst.continuousOn
        exact ⟨q.1, lt_of_le_of_ne hq.1.1.2 (hC1 q hq), fun x hx => hmax hx⟩
    let T := m '' (Ioo (max ρ 0) 1 ×ˢ Ioo (-τ) τ)
    have hTK : ∀ x ∈ T, x ∈ ball (0 : ℂ) 1 ∧ x ∉ K := by
      rintro _ ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
      have hr0 : 0 < r := (le_max_right _ _).trans_lt hr.1
      refine ⟨?_, fun hk => ?_⟩
      · simp only [m, mem_ball_zero_iff, norm_mul, norm_neg, hp1, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
          Real.norm_of_nonneg hr0.le, one_mul, mul_one]; exact hr.2
      · have := hρC (r, t) ⟨⟨⟨hr0.le, hr.2.le⟩, ⟨ht.1.le, ht.2.le⟩⟩, hk⟩
        exact absurd ((le_max_left _ _).trans_lt hr.1) (not_lt.mpr this)
    have hTc : IsPreconnected ((fun y => g (h y)) '' T) := by
      refine ((isPreconnected_Ioo.prod isPreconnected_Ioo).image m hmc.continuousOn).image _ ?_
      exact D.k_cont.mono fun x hx => (hTK x hx).1
    have near : ∀ w ∈ sphere (0 : ℂ) 1, β w ≠ p → |(-(β w) / p).arg| < τ → ∀ W ∈ 𝓝 w,
        ∃ z ∈ W, z ∈ ball (0 : ℂ) 1 ∧ β z ∈ T := by
      intro w hw hwp hwτ W hW
      have : (𝓝[ball (0 : ℂ) 1] w).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ sphere_subset_closedBall hw)
      have ht : Tendsto β (𝓝[ball 0 1] w) (𝓝 (β w)) :=
        (hβc w (sphere_subset_closedBall hw)).mono ball_subset_closedBall
      have e1 : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] w, |(-(β z) / p).arg| < τ := by
        have hc : ContinuousAt (fun x : ℂ => |(-x / p).arg|) (β w) :=
          (ContinuousAt.comp (f := fun x : ℂ => -x / p) (g := Complex.arg)
            (Complex.continuousAt_arg (hslit _ (hG1 w hw) hwp)) (by fun_prop)).abs
        exact (hc.tendsto.comp ht).eventually (gt_mem_nhds hwτ)
      have e2 : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] w, max ρ 0 < ‖β z‖ :=
        ht.norm.eventually (lt_mem_nhds (by rw [show ‖β w‖ = 1 from hG1 w hw]; exact max_lt hρ one_pos))
      obtain ⟨z, h1, h2, h3, h4⟩ := (e1.and (e2.and ((eventually_mem_nhdsWithin (s := ball (0 : ℂ) 1) (a := w)).and
        (Filter.Eventually.filter_mono nhdsWithin_le_nhds (show ∀ᶠ z in 𝓝 w, z ∈ W from hW))))).exists
      exact ⟨z, h4, h3, ⟨(‖β z‖, (-(β z) / p).arg), ⟨⟨h2, mem_ball_zero_iff.mp (hβb z h3)⟩, abs_lt.mp h1⟩, arg_rep hp1⟩⟩
    obtain ⟨u', hu1, hu2, hu3⟩ := near u hu hup ((le_max_left _ _).trans_lt hτ1) _
      ((isOpen_lt continuous_const hsc).mem_nhds hus)
    obtain ⟨v', hv1, hv2, hv3⟩ := near v hv hvp ((le_max_right _ _).trans_lt hτ1) _
      ((isOpen_lt hsc continuous_const).mem_nhds hvs)
    have hback : ∀ z ∈ ball (0 : ℂ) 1, g (h (β z)) = z := fun z hz => by
      simp only [β, h.apply_symm_apply]; rw [hGF hz]; exact D.hgF z hz
    obtain ⟨_, ⟨y, hy, rfl⟩, hy0⟩ := hTc.intermediate_value ⟨_, hv3, hback v' hv2⟩ ⟨_, hu3, hback u' hu2⟩
      hsc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨le_of_lt hv1, le_of_lt hu1⟩)
    obtain ⟨k1, k2⟩ := D.k_spec (hTK y hy).1
    refine (hTK y hy).2 ⟨g (h y), ⟨ball_subset_closedBall k1, hy0⟩, ?_⟩
    simp only [β]; rw [hGF k1, k2, h.symm_apply_apply]
  obtain ⟨⟨u, hu, hus⟩, v, hv, hvs⟩ := side_both hne ha1 hb1
  have hinv : ∀ z, β z = p → G z = G a := fun z hz => h.symm.injective hz
  rcases key with hk | hk
  · exact hcen (no_const_arc hdc (isOpen_lt continuous_const hsc) hu hus fun z hz hzO => hinv z (hk z hz hzO))
  · exact hcen (no_const_arc hdc (isOpen_lt hsc continuous_const) hv hvs fun z hz hzO => hinv z (hk z hz hzO))

end Outer
end

section
/-! ## Maximum principle for inscribed polygons -/
open Set Metric Filter Topology
namespace Outer

/-- Inscribed polygon lengths of the exterior map, times the radius, obey the maximum principle. -/
theorem poly_bound {G : ℂ → ℂ} (hG : DiffContOnCl ℂ G (ball 0 1)) (h0 : G 0 = 0)
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → G z ≠ 0) (hd : deriv G 0 ≠ 0) {n : ℕ} {ω : ℂ} (hω : ‖ω‖ = 1) {L : ℝ}
    (hL : ∀ z : ℂ, ‖z‖ = 1 → ∑ k : Fin n, ‖(G (z * ω ^ ((k : ℕ) + 1)))⁻¹ - (G (z * ω ^ (k : ℕ)))⁻¹‖ ≤ L)
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) :
    ‖z‖ * ∑ k : Fin n, ‖(G (z * ω ^ ((k : ℕ) + 1)))⁻¹ - (G (z * ω ^ (k : ℕ)))⁻¹‖ ≤ L := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hω0 : ω ≠ 0 := norm_pos_iff.mp (by rw [hω]; exact one_pos)
  have hGc : ContinuousOn G (closedBall 0 1) := hcl ▸ hG.2
  have hSne : ∀ z ∈ closedBall (0 : ℂ) 1, dslope G 0 z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | h
    · rw [dslope_same]; exact hd
    · rw [dslope_of_ne _ h, slope_def_field, h0, sub_zero, sub_zero]; exact div_ne_zero (hne z hz h) h
  have hU : DiffContOnCl ℂ (fun z => (dslope G 0 z)⁻¹) (ball 0 1) := by
    refine ⟨((Complex.differentiableOn_dslope hball).mpr hG.1).inv fun z hz => hSne z (ball_subset_closedBall hz), ?_⟩
    rw [hcl]
    exact ((continuousOn_dslope (closedBall_mem_nhds _ one_pos)).mpr
      ⟨hGc, hG.1.differentiableAt hball⟩).inv₀ hSne
  have hUz : ∀ z, z ≠ 0 → (dslope G 0 z)⁻¹ = z * (G z)⁻¹ := by
    intro z h
    rw [dslope_of_ne _ h, slope_def_field, h0, sub_zero, sub_zero, inv_div]; rfl
  have hm : ∀ k : ℕ, MapsTo (fun z => z * ω ^ k) (ball (0 : ℂ) 1) (ball 0 1) := by
    intro k z hz; simpa [hω] using hz
  have hT : ∀ k : ℕ, DiffContOnCl ℂ (fun z => (ω ^ k)⁻¹ * (dslope G 0 (z * ω ^ k))⁻¹) (ball 0 1) := fun k =>
    (hU.comp ((differentiable_id.mul_const (ω ^ k)).diffContOnCl) (hm k)).const_smul (ω ^ k)⁻¹
  let H : ℂ → PiLp 1 (fun _ : Fin n => ℂ) := fun z => WithLp.toLp 1 fun k =>
    (ω ^ ((k : ℕ) + 1))⁻¹ * (dslope G 0 (z * ω ^ ((k : ℕ) + 1)))⁻¹ - (ω ^ (k : ℕ))⁻¹ * (dslope G 0 (z * ω ^ (k : ℕ)))⁻¹
  have hH : DiffContOnCl ℂ H (ball 0 1) := by
    have h1 : DiffContOnCl ℂ (fun z => fun k : Fin n =>
        (ω ^ ((k : ℕ) + 1))⁻¹ * (dslope G 0 (z * ω ^ ((k : ℕ) + 1)))⁻¹ - (ω ^ (k : ℕ))⁻¹ * (dslope G 0 (z * ω ^ (k : ℕ)))⁻¹)
        (ball 0 1) :=
      ⟨differentiableOn_pi.mpr fun k => ((hT _).sub (hT _)).1, continuousOn_pi.mpr fun k => ((hT _).sub (hT _)).2⟩
    exact ((PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin n => ℂ)).symm.differentiable).comp_diffContOnCl h1
  have hHn : ∀ z, z ≠ 0 → ‖H z‖ = ‖z‖ * ∑ k : Fin n, ‖(G (z * ω ^ ((k : ℕ) + 1)))⁻¹ - (G (z * ω ^ (k : ℕ)))⁻¹‖ := by
    intro z h
    have hp : ∀ k : ℕ, (ω ^ k)⁻¹ * (dslope G 0 (z * ω ^ k))⁻¹ = z * (G (z * ω ^ k))⁻¹ := by
      intro k
      have hk : ω ^ k ≠ 0 := pow_ne_zero _ hω0
      rw [hUz _ (mul_ne_zero h hk)]; field_simp
    rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [H, hp, ← mul_sub, norm_mul]
  rw [← hHn z hz0]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hH (fun w hw => ?_) (by rw [hcl]; simpa using hz)
  rw [frontier_ball _ one_ne_zero] at hw
  have hw1 := mem_sphere_zero_iff_norm.mp hw
  rw [hHn w (norm_pos_iff.mp (by rw [hw1]; exact one_pos)), hw1, one_mul]
  exact hL w hw1

end Outer
end

section
/-! ## Loops and their lengths -/
open Set Metric Filter Topology
open scoped ENNReal
namespace Outer

lemma coe_eq {s t : ℝ} (h : (s : AddCircle (1 : ℝ)) = t) : ∃ k : ℤ, s = t + k := by
  have h1 : ((s - t : ℝ) : AddCircle (1 : ℝ)) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp h1
  exact ⟨k, by simp at hk; linarith⟩

lemma per_int {α : Type*} {γ : ℝ → α} (hp : Function.Periodic γ 1) (t : ℝ) (k : ℤ) : γ (t + k) = γ t := by
  simpa using hp.int_mul k t

lemma inj_mod {α : Type*} {γ : ℝ → α} (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) {s t : ℝ}
    (h : γ s = γ t) : ∃ k : ℤ, s = t + k := by
  have f : ∀ x, γ (Int.fract x) = γ x := fun x => by
    conv_rhs => rw [← Int.fract_add_floor x]
    exact (per_int hp _ _).symm
  have := hi ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ (by rw [f, f, h])
  refine ⟨⌊s⌋ - ⌊t⌋, ?_⟩
  have a := Int.fract_add_floor s
  have b := Int.fract_add_floor t
  push_cast; linarith

lemma coe_add_int (t : ℝ) (k : ℤ) : ((t + k : ℝ) : AddCircle (1 : ℝ)) = t := by
  have : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨k, by simp⟩
  rw [AddCircle.coe_add, this, add_zero]

/-- Two simple loops with the same trace differ by a monotone change of parameter, up to direction. -/
theorem loop_param {α : Type*} [TopologicalSpace α] [T2Space α] {γ e : ℝ → α}
    (hγ : Continuous γ) (hγp : Function.Periodic γ 1) (hγi : InjOn γ (Ico 0 1))
    (he : Continuous e) (hep : Function.Periodic e 1) (hei : InjOn e (Ico 0 1)) (hr : range e = range γ) :
    ∃ b : ℝ → ℝ, Continuous b ∧ StrictMono b ∧ (∀ t, b (t + 1) = b t + 1) ∧
      ((∀ t, e t = γ (b t)) ∨ ∀ t, e (-t) = γ (b t)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let Γ : AddCircle (1 : ℝ) → α := hγp.lift
  have hΓ : ∀ t : ℝ, Γ t = γ t := fun t => hγp.lift_coe t
  have hΓc : Continuous Γ := continuous_coinduced_dom.mpr hγ
  have hΓi : Function.Injective Γ := by
    intro x y
    induction x using QuotientAddGroup.induction_on with | H s =>
    induction y using QuotientAddGroup.induction_on with | H t =>
    intro h
    obtain ⟨k, hk⟩ := inj_mod hγp hγi (show γ s = γ t from h)
    rw [hk]; exact coe_add_int t k
  have hemb := (hΓc.isClosedEmbedding hΓi).isEmbedding
  have hex : ∀ t, ∃ x, Γ x = e t := fun t => by
    obtain ⟨s, hs⟩ := hr.subset (mem_range_self t)
    exact ⟨s, hs⟩
  choose φ hφ using hex
  have hφc : Continuous φ := hemb.continuous_iff.mpr (by convert he using 1; ext t; exact hφ t)
  obtain ⟨x0, hx0⟩ := QuotientAddGroup.mk_surjective (φ 0)
  obtain ⟨b, ⟨-, hb⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts ⟨φ, hφc⟩ 0 x0 hx0
  have hbφ : ∀ t, ((b t : ℝ) : AddCircle (1 : ℝ)) = φ t := fun t => congrFun hb t
  have hbe : ∀ t, e t = γ (b t) := fun t => by rw [← hΓ, hbφ, hφ]
  have hbi : ∀ s t, ∀ k : ℤ, b s = b t + k → ∃ m : ℤ, s = t + m := fun s t k h =>
    inj_mod hep hei (by rw [hbe, hbe, h, per_int hγp])
  have hstep : ∀ t, ∃ k : ℤ, b (t + 1) = b t + k := fun t => coe_eq (by
    rw [hbφ, hbφ]; apply hΓi; rw [hφ, hφ, hep])
  choose d hd using hstep
  have hdc : ∀ t, d t = d 0 := by
    have hc : Continuous fun t => ((d t : ℤ) : ℝ) := by
      have : (fun t => ((d t : ℤ) : ℝ)) = fun t => b (t + 1) - b t := by ext t; rw [hd]; ring
      rw [this]; fun_prop
    have hc' : Continuous d := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr hc
    exact fun t => PreconnectedSpace.constant inferInstance hc'
  have hd1 : ∀ t, b (t + 1) = b t + d 0 := fun t => by rw [hd, hdc]
  have hdn : ∀ t, ∀ m : ℤ, b (t + m) = b t + m * d 0 := by
    intro t m
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => push_cast at ih ⊢; rw [← add_assoc, hd1, ih]; ring
    | pred i ih =>
      have := hd1 (t + ((-(i : ℤ) - 1 : ℤ) : ℝ))
      push_cast at ih this ⊢
      rw [show t + (-(i : ℝ) - 1) + 1 = t + -(i : ℝ) by ring, ih] at this
      linarith
  have hd0 : d 0 ≠ 0 := by
    intro h0
    have hper : ∀ t, b (t + 1) = b t := fun t => by rw [hd1, h0]; simp
    obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) (b.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    have hmax : ∀ s, b s ≤ b t := by
      intro s
      have h1 := hdn (Int.fract s) ⌊s⌋
      rw [Int.fract_add_floor, h0] at h1
      rw [h1]; simpa using ht ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have hlt : ∀ s, (∀ m : ℤ, s ≠ t + m) → b s < b t := fun s hs =>
      lt_of_le_of_ne (hmax s) fun h => by
        obtain ⟨m, hm⟩ := hbi s t 0 (by simpa using h); exact hs m hm
    have hq : ∀ x : ℝ, 0 < x → x < 1 → ∀ m : ℤ, x ≠ m := by
      intro x h1 h2 m h
      rw [h] at h1 h2
      have a : (0 : ℤ) < m := by exact_mod_cast h1
      have b : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    have l1 := hlt (t - 1 / 4) (fun m h => hq (3 / 4) (by norm_num) (by norm_num) (m + 1) (by push_cast; linarith))
    have l2 := hlt (t + 1 / 4) (fun m h => hq (1 / 4) (by norm_num) (by norm_num) m (by linarith))
    obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt l1 l2)
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (by linarith : t - 1 / 4 ≤ t) b.continuous.continuousOn
      ⟨(le_max_left _ _).trans hc1.le, hc2.le⟩
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc' (by linarith : t ≤ t + 1 / 4) b.continuous.continuousOn
      ⟨(le_max_right _ _).trans hc1.le, hc2.le⟩
    have hut : u ≠ t := fun h => by rw [h] at hu'; exact hc2.ne hu'.symm
    have hvt : v ≠ t := fun h => by rw [h] at hv'; exact hc2.ne hv'.symm
    obtain ⟨m, hm⟩ := hbi v u 0 (by simp [hu', hv'])
    exact hq (v - u) (by linarith [lt_of_le_of_ne hu.2 hut, hv.1]) (by linarith [hu.1, hv.2]) m (by linarith)
  have hbinj : Function.Injective b := by
    intro s t h
    obtain ⟨m, hm⟩ := hbi s t 0 (by simpa using h)
    have := hdn t m
    rw [← hm, h] at this
    have h2 : (m : ℝ) * d 0 = 0 := by linarith
    have h3 : (m : ℝ) = 0 := (mul_eq_zero.mp h2).resolve_right (by exact_mod_cast hd0)
    rw [hm, h3, add_zero]
  have hno : ∀ t, 0 < t → t < 1 → ∀ k : ℤ, b t ≠ b 0 + k := by
    intro t h1 h2 k h
    obtain ⟨m, hm⟩ := hbi t 0 k h
    rw [zero_add] at hm
    rw [hm] at h1 h2
    have a : (0 : ℤ) < m := by exact_mod_cast h1
    have b : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hb1 := hd1 0
  rw [zero_add] at hb1
  rcases b.continuous.strictMono_of_inj hbinj with hm | hm
  · have hpos : (0 : ℝ) < d 0 := by have := hm (show (0 : ℝ) < 1 by norm_num); linarith
    have hpos' : 0 < d 0 := by exact_mod_cast hpos
    have : d 0 = 1 := by
      by_contra hne
      have h2 : (2 : ℝ) ≤ d 0 := by exact_mod_cast (by omega : 2 ≤ d 0)
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo (zero_le_one) b.continuous.continuousOn
        (show b 0 + 1 ∈ Ioo (b 0) (b 1) from ⟨by linarith, by linarith⟩)
      exact hno u hu.1 hu.2 1 (by rw [hu']; simp)
    exact ⟨b, b.continuous, hm, fun t => by rw [hd1, this]; simp, Or.inl hbe⟩
  · have hneg : (d 0 : ℝ) < 0 := by have := hm (show (0 : ℝ) < 1 by norm_num); linarith
    have hneg' : d 0 < 0 := by exact_mod_cast hneg
    have : d 0 = -1 := by
      by_contra hne
      have h2 : (d 0 : ℝ) ≤ -2 := by exact_mod_cast (by omega : d 0 ≤ -2)
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo' (zero_le_one) b.continuous.continuousOn
        (show b 0 - 1 ∈ Ioo (b 1) (b 0) from ⟨by linarith, by linarith⟩)
      exact hno u hu.1 hu.2 (-1) (by rw [hu']; push_cast; ring)
    refine ⟨fun t => b (-t), by fun_prop, fun s t h => hm (neg_lt_neg h), fun t => ?_, Or.inr fun t => hbe _⟩
    have := hd1 (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring, ‹d 0 = -1›] at this
    push_cast at this; show b (-(t + 1)) = b (-t) + 1; linarith

/-- Same definition as `partitionLengths` in the statement, for any metric space. -/
def plen {α : Type*} [PseudoMetricSpace α] (γ : ℝ → α) : Set ℝ :=
  {l | ∃ (n : ℕ) (t : Fin (n+1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
    l = ∑ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ))}

lemma to_strict {α : Type*} [PseudoMetricSpace α] (γ : ℝ → α) {u : ℕ → ℝ} (hu : Monotone u) (h0 : u 0 = 0) :
    ∀ n, 0 < u n → ∃ (m : ℕ) (t : Fin (m+1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = u n ∧
      ∑ i ∈ Finset.range n, dist (γ (u i)) (γ (u (i + 1))) = ∑ i : Fin m, dist (γ (t i.castSucc)) (γ (t i.succ)) := by
  intro n
  induction n with
  | zero => intro h; rw [h0] at h; exact absurd h (lt_irrefl _)
  | succ n ih =>
    intro hpos
    rcases (hu (Nat.le_succ n)).eq_or_lt with he | hl
    · obtain ⟨m, t, a, b, c, d⟩ := ih (by rw [he]; exact hpos)
      exact ⟨m, t, a, b, by rw [c, he], by rw [Finset.sum_range_succ, d, he, dist_self, add_zero]⟩
    · have hn : 0 ≤ u n := h0 ▸ hu (Nat.zero_le n)
      rcases hn.eq_or_lt with h1 | h1
      · refine ⟨1, ![0, u (n + 1)], ?_, rfl, rfl, ?_⟩
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; exact hpos
        · have hz : ∀ i ≤ n, u i = 0 := fun i hi => le_antisymm (h1 ▸ hu hi) (h0 ▸ hu (Nat.zero_le i))
          rw [Finset.sum_range_succ, Finset.sum_eq_zero, hz n le_rfl]
          · simp
          · intro i hi
            have := Finset.mem_range.mp hi
            rw [hz i (by omega), hz (i + 1) (by omega), dist_self]
      · obtain ⟨m, t, a, b, c, d⟩ := ih h1
        refine ⟨m + 1, Fin.snoc t (u (n + 1)), ?_, ?_, by simp, ?_⟩
        · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, c]; exact hl
          · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact a (Fin.castSucc_lt_succ)
        · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, b]
        · rw [Finset.sum_range_succ, d, Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, c]

lemma evar_le {α : Type*} [PseudoMetricSpace α] {γ : ℝ → α} (hb : BddAbove (plen γ)) :
    eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (sSup (plen γ)) := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, hus⟩
  let w : ℕ → ℝ := fun i => if i = 0 then 0 else if i ≤ n + 1 then u (i - 1) else 1
  have hw : Monotone w := by
    refine monotone_nat_of_le_succ fun i => ?_
    have hs : w (i + 1) = if i ≤ n then u i else 1 := by simp [w]
    rw [hs]
    rcases Nat.eq_zero_or_pos i with h1 | h1
    · subst h1; simpa [w] using (hus 0).1
    · have hi : w i = if i ≤ n + 1 then u (i - 1) else 1 := by simp [w, h1.ne']
      rw [hi]
      by_cases h2 : i ≤ n
      · rw [if_pos h2, if_pos (by omega)]; exact hu (by omega)
      · rw [if_neg h2]
        split_ifs
        · exact (hus _).2
        · exact le_rfl
  have hw1 : w (n + 2) = 1 := by simp [w]
  obtain ⟨m, t, a, b, c, d⟩ := to_strict γ hw (by simp [w]) (n + 2) (by rw [hw1]; exact one_pos)
  have hle : ∑ i ∈ Finset.range n, dist (γ (u (i + 1))) (γ (u i)) ≤ sSup (plen γ) := by
    refine le_trans ?_ (le_csSup hb ⟨m, t, a, b, by rw [c, hw1], d⟩)
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have : ∑ i ∈ Finset.range n, dist (γ (u (i + 1))) (γ (u i)) =
        ∑ k ∈ Finset.range n, dist (γ (w (k + 1))) (γ (w (k + 1 + 1))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [dist_comm]
      simp [w, show i ≤ n by omega, show i + 1 ≤ n by omega]
    rw [this]
    have h1 := dist_nonneg (x := γ (w 0)) (y := γ (w (0 + 1)))
    have h2 := dist_nonneg (x := γ (w (n + 1))) (y := γ (w (n + 1 + 1)))
    linarith
  calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
      = ENNReal.ofReal (∑ i ∈ Finset.range n, dist (γ (u (i + 1))) (γ (u i))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg]
        exact Finset.sum_congr rfl fun i _ => edist_dist _ _
    _ ≤ _ := ENNReal.ofReal_le_ofReal hle

lemma evar_shift {α : Type*} [PseudoMetricSpace α] {γ : ℝ → α} (hp : Function.Periodic γ 1) (a b : ℝ) (k : ℤ) :
    eVariationOn γ (Icc (a + k) (b + k)) = eVariationOn γ (Icc a b) := by
  have h := eVariationOn.comp_eq_of_monotoneOn γ (t := Icc a b) (fun x => x + (k : ℝ))
    (fun x _ y _ h => by simpa using h)
  rw [image_add_const_Icc] at h
  rw [← h]; congr 1; ext x; exact per_int hp x k

lemma evar_period {α : Type*} [PseudoMetricSpace α] {γ : ℝ → α} (hp : Function.Periodic γ 1) (a : ℝ) :
    eVariationOn γ (Icc a (a + 1)) = eVariationOn γ (Icc 0 1) := by
  have add : ∀ x y z : ℝ, x ≤ y → y ≤ z →
      eVariationOn γ (Icc x y) + eVariationOn γ (Icc y z) = eVariationOn γ (Icc x z) := fun x y z h1 h2 => by
    simpa using eVariationOn.Icc_add_Icc γ (s := univ) h1 h2 (mem_univ y)
  have h1 := evar_shift hp (Int.fract a) (Int.fract a + 1) ⌊a⌋
  rw [Int.fract_add_floor, show Int.fract a + 1 + (⌊a⌋ : ℝ) = a + 1 by linarith [Int.fract_add_floor a]] at h1
  rw [h1, ← add _ 1 _ (Int.fract_lt_one a).le (by linarith [Int.fract_nonneg a]),
    ← add 0 (Int.fract a) 1 (Int.fract_nonneg a) (Int.fract_lt_one a).le, add_comm]
  congr 1
  have := evar_shift hp 0 (Int.fract a) 1
  simpa [add_comm] using this

/-- Cyclic inscribed polygons of a loop are no longer than its perimeter. -/
theorem cyc_le {α : Type*} [PseudoMetricSpace α] {γ : ℝ → α} (hp : Function.Periodic γ 1) (hb : BddAbove (plen γ))
    (h0 : 0 ≤ sSup (plen γ)) {u : ℕ → ℝ} (hu : Monotone u) {n : ℕ} (hn : u n = u 0 + 1) :
    ∑ i ∈ Finset.range n, dist (γ (u i)) (γ (u (i + 1))) ≤ sSup (plen γ) := by
  have h1 := eVariationOn.sum_le_of_monotoneOn_Iic (f := γ) (s := Icc (u 0) (u 0 + 1)) (hu.monotoneOn (Iic n))
    (fun i hi => ⟨hu (Nat.zero_le i), hn ▸ hu hi⟩)
  rw [evar_period hp] at h1
  have h2 := h1.trans (evar_le hb)
  rw [← ENNReal.ofReal_le_ofReal_iff h0]
  refine le_trans (le_of_eq ?_) h2
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg]
  exact Finset.sum_congr rfl fun i _ => by rw [edist_dist, dist_comm]

lemma tele {n : ℕ} (f : Fin (n + 1) → ℝ) : ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => f i.castSucc)
    simp only [Fin.succ_castSucc] at this ⊢
    rw [this]; simp

/-- A loop dominated by a monotone length function has bounded partition lengths. -/
theorem plen_le {α : Type*} [PseudoMetricSpace α] {δ : ℝ → α} {Λ : ℝ → ℝ}
    (h : ∀ s t, s ≤ t → dist (δ s) (δ t) ≤ Λ t - Λ s) : ∀ l ∈ plen δ, l ≤ Λ 1 - Λ 0 := by
  rintro _ ⟨n, t, ht, h0, h1, rfl⟩
  rw [← h0, ← h1, ← tele fun i => Λ (t i)]
  exact Finset.sum_le_sum fun i _ => h _ _ (ht (Fin.castSucc_lt_succ)).le

end Outer
end

section
/-! ## Piecewise linear loops -/
open Set Metric Filter Topology
namespace Outer

/-- Cyclic distance on ℝ/ℤ. -/
noncomputable def cyc (s t : ℝ) : ℝ := ‖((s - t : ℝ) : AddCircle (1 : ℝ))‖

/-- Piecewise linear interpolation of the values `v k` at `k / n`. -/
noncomputable def pl (n : ℕ) (v : ℤ → ℂ) (t : ℝ) : ℂ :=
  (1 - Int.fract (n * t) : ℝ) • v ⌊(n : ℝ) * t⌋ + (Int.fract (n * t) : ℝ) • v (⌊(n : ℝ) * t⌋ + 1)

/-- On each closed cell the interpolation is the linear formula. -/
lemma pl_cell {n : ℕ} (v : ℤ → ℂ) {t : ℝ} {k : ℤ} (h1 : (k : ℝ) ≤ n * t) (h2 : n * t ≤ k + 1) :
    pl n v t = v k + ((n * t - k : ℝ)) • (v (k + 1) - v k) := by
  rcases h2.lt_or_eq with h | h
  · have hk : ⌊(n : ℝ) * t⌋ = k := Int.floor_eq_iff.mpr ⟨h1, h⟩
    rw [pl, hk, Int.fract, hk]; simp only [Complex.real_smul]; push_cast; ring
  · have hk : ⌊(n : ℝ) * t⌋ = k + 1 := by rw [h]; exact_mod_cast Int.floor_intCast (k + 1)
    rw [pl, hk, Int.fract, hk, h]; simp

lemma pl_grid {n : ℕ} (hn : 0 < n) (v : ℤ → ℂ) (k : ℤ) : pl n v (k / n) = v k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h : (n : ℝ) * (k / n) = k := by field_simp
  rw [pl_cell v (k := k) (by rw [h]) (by rw [h]; linarith), h]; simp

lemma pl_add_one {n : ℕ} {v : ℤ → ℂ} (hv : ∀ k, v (k + n) = v k) (t : ℝ) : pl n v (t + 1) = pl n v t := by
  have h : (n : ℝ) * (t + 1) = n * t + (n : ℤ) := by push_cast; ring
  rw [pl, pl, h, Int.fract_add_intCast, Int.floor_add_intCast, hv, add_right_comm, hv]

/-- Increments dominated by those of `Λ` on every grid cell are dominated everywhere. -/
lemma dom_of_cells {n : ℕ} (hn : 0 < n) {q : ℝ → ℂ} {Λ : ℝ → ℝ}
    (h : ∀ k : ℤ, ∀ s t : ℝ, (k : ℝ) ≤ n * s → s ≤ t → n * t ≤ k + 1 → ‖q t - q s‖ ≤ Λ t - Λ s) :
    ∀ s t : ℝ, s ≤ t → ‖q t - q s‖ ≤ Λ t - Λ s := by
  have hn' : (0 : ℝ) < n := by positivity
  have key : ∀ m : ℕ, ∀ s t : ℝ, s ≤ t → ⌊(n : ℝ) * t⌋ ≤ ⌊(n : ℝ) * s⌋ + m → ‖q t - q s‖ ≤ Λ t - Λ s := by
    intro m
    induction m with
    | zero =>
      intro s t hst hm
      have h1 : ⌊(n : ℝ) * s⌋ ≤ ⌊(n : ℝ) * t⌋ := Int.floor_mono (by gcongr)
      have h2 : ⌊(n : ℝ) * t⌋ = ⌊(n : ℝ) * s⌋ := by push_cast at hm; omega
      exact h ⌊(n : ℝ) * s⌋ s t (Int.floor_le _) hst (by rw [← h2]; exact (Int.lt_floor_add_one _).le)
    | succ m ih =>
      intro s t hst hm
      by_cases hc : ⌊(n : ℝ) * t⌋ = ⌊(n : ℝ) * s⌋
      · exact ih s t hst (by omega)
      have h1 : ⌊(n : ℝ) * s⌋ ≤ ⌊(n : ℝ) * t⌋ := Int.floor_mono (by gcongr)
      set j := ⌊(n : ℝ) * s⌋ with hj
      let u : ℝ := ((j + 1 : ℤ) : ℝ) / n
      have hu : (n : ℝ) * u = ((j + 1 : ℤ) : ℝ) := by simp only [u]; field_simp
      have hsu : s ≤ u := by
        rw [← mul_le_mul_iff_right₀ hn', hu]; push_cast; exact (Int.lt_floor_add_one _).le
      have hut : u ≤ t := by
        rw [← mul_le_mul_iff_right₀ hn', hu]; exact Int.le_floor.mp (by omega)
      have a1 := h j s u (Int.floor_le _) hsu (by rw [hu]; push_cast; rfl)
      have a2 := ih u t hut (by rw [hu, Int.floor_intCast]; push_cast at hm ⊢; omega)
      calc ‖q t - q s‖ = ‖(q t - q u) + (q u - q s)‖ := by congr 1; ring
        _ ≤ (Λ t - Λ u) + (Λ u - Λ s) := (norm_add_le _ _).trans (add_le_add a2 a1)
        _ = Λ t - Λ s := by ring
  intro s t hst
  refine key (⌊(n : ℝ) * t⌋ - ⌊(n : ℝ) * s⌋).toNat s t hst ?_
  have h1 : ⌊(n : ℝ) * s⌋ ≤ ⌊(n : ℝ) * t⌋ := Int.floor_mono (by gcongr)
  rw [Int.toNat_of_nonneg (by omega)]; omega

/-- A function that is `K`-Lipschitz on every cell of the grid is `K`-Lipschitz. -/
lemma lip_of_cells {n : ℕ} (hn : 0 < n) {q : ℝ → ℂ} {K : ℝ}
    (h : ∀ k : ℤ, ∀ s t : ℝ, (k : ℝ) ≤ n * s → s ≤ t → n * t ≤ k + 1 → ‖q t - q s‖ ≤ K * (t - s)) :
    ∀ s t : ℝ, s ≤ t → ‖q t - q s‖ ≤ K * (t - s) := by
  have := dom_of_cells hn (q := q) (Λ := fun t => K * t) (fun k s t h1 h2 h3 => by rw [← mul_sub]; exact h k s t h1 h2 h3)
  intro s t hst; rw [mul_sub]; exact this s t hst

/-- Interpolating a C¹ function with nearly exact vertices gives a small Lipschitz error. -/
lemma pl_sub_lip {c c' : ℝ → ℂ} (hc : ∀ t, HasDerivAt c (c' t) t) {ε δ : ℝ} (hδ : 0 < δ)
    (hosc : ∀ s t, |s - t| ≤ δ → ‖c' s - c' t‖ ≤ ε) {n : ℕ} (hn : 0 < n) (hnδ : 1 / (n : ℝ) ≤ δ)
    {v : ℤ → ℂ} (hv : ∀ k : ℤ, ‖v k - c (k / n)‖ ≤ ε / n) :
    ∀ s t : ℝ, s ≤ t → ‖(pl n v t - c t) - (pl n v s - c s)‖ ≤ 4 * ε * (t - s) := by
  have hn' : (0 : ℝ) < n := by positivity
  apply lip_of_cells hn (q := fun t => pl n v t - c t)
  intro k s t hs hst ht
  have hs' : n * s ≤ k + 1 := le_trans (by gcongr) ht
  have ht' : (k : ℝ) ≤ n * t := le_trans hs (by gcongr)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hosc 0 0 (by simpa using hδ.le))
  -- all cell points lie within δ of each other
  let a : ℝ := (k : ℝ) / n
  have ha : (n : ℝ) * a = k := by simp only [a]; field_simp
  let b : ℝ := ((k + 1 : ℤ) : ℝ) / n
  have hb : (n : ℝ) * b = k + 1 := by simp only [b]; push_cast; field_simp
  have hab : b - a = 1 / n := by simp only [a, b]; push_cast; field_simp; ring
  have mv : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → ‖c y - c x - ((y - x : ℝ) : ℂ) * c' a‖ ≤ ε * (y - x) := by
    intro x y hx hxy hy
    have h := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => c u - (u : ℂ) * c' a)
      (f' := fun u => c' u - 1 * c' a) (C := ε) (fun u _ =>
        ((hc u).sub ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (c' a))).hasDerivWithinAt) (by
        intro u hu
        rw [one_mul]
        apply hosc
        rw [abs_of_nonneg (by linarith [hu.1])]
        linarith [hu.2]) (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
    rw [Real.norm_of_nonneg (by linarith)] at h
    have e : c y - c x - ((y - x : ℝ) : ℂ) * c' a = (c y - (y : ℂ) * c' a) - (c x - (x : ℂ) * c' a) := by push_cast; ring
    rw [e]; exact h
  have hsa : a ≤ s := by rw [← mul_le_mul_iff_right₀ hn', ha]; exact hs
  have htb : t ≤ b := by rw [← mul_le_mul_iff_right₀ hn', hb]; exact ht
  have m1 := mv s t hsa hst htb
  have m2 := mv a b le_rfl (hsa.trans (hst.trans htb)) le_rfl
  have hv0 := hv k
  have hv1 := hv (k + 1)
  have e1 : pl n v t - pl n v s = ((t - s : ℝ) : ℂ) * (n * (v (k + 1) - v k)) := by
    rw [pl_cell v ht' ht, pl_cell v hs hs']; simp only [Complex.real_smul]; push_cast; ring
  have hnab : ((n : ℝ) : ℂ) * ((b - a : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hab]; simp [hn'.ne']
  have e2 : (n : ℂ) * (v (k + 1) - v k) - c' a = n * ((v (k + 1) - c b) - (v k - c a)
      + (c b - c a - ((b - a : ℝ) : ℂ) * c' a)) := by
    have : (n : ℂ) * (((b - a : ℝ) : ℂ) * c' a) = c' a := by
      rw [← mul_assoc]; push_cast at hnab ⊢; rw [hnab, one_mul]
    linear_combination this
  have e3 : ‖(n : ℂ) * (v (k + 1) - v k) - c' a‖ ≤ 3 * ε := by
    rw [e2, norm_mul, Complex.norm_natCast]
    have : ‖(v (k + 1) - c b) - (v k - c a) + (c b - c a - ((b - a : ℝ) : ℂ) * c' a)‖ ≤ ε / n + ε / n + ε * (b - a) :=
      (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hv1 hv0)) m2)
    calc (n : ℝ) * _ ≤ n * (ε / n + ε / n + ε * (b - a)) := by gcongr
      _ = 3 * ε := by rw [hab]; field_simp; ring
  have e4 : (pl n v t - c t) - (pl n v s - c s) = ((t - s : ℝ) : ℂ) * ((n : ℂ) * (v (k + 1) - v k) - c' a)
      - (c t - c s - ((t - s : ℝ) : ℂ) * c' a) := by linear_combination e1
  show ‖(pl n v t - c t) - (pl n v s - c s)‖ ≤ _
  rw [e4]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left e3 (sub_nonneg.mpr hst)]

/-- A small periodic Lipschitz perturbation of a bi-Lipschitz loop is injective on a period. -/
lemma inj_of_lip {c p : ℝ → ℂ} {m ε : ℝ} (hεm : ε < m) (hp1 : ∀ t, p (t + 1) = p t)
    (hm : ∀ s t, s ≤ t → t ≤ s + 1 / 2 → m * (t - s) ≤ ‖c t - c s‖)
    (hl : ∀ s t, s ≤ t → ‖(p t - c t) - (p s - c s)‖ ≤ ε * (t - s)) : InjOn p (Ico 0 1) := by
  have key : ∀ s t, s < t → t ≤ s + 1 / 2 → p s ≠ p t := by
    intro s t hst h1 heq
    have a := hm s t hst.le h1
    have b := hl s t hst.le
    rw [heq, show p t - c t - (p t - c s) = -(c t - c s) by ring, norm_neg] at b
    nlinarith
  have main : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, s < t → p s ≠ p t := by
    intro s hs t ht hst
    by_cases h : t ≤ s + 1 / 2
    · exact key s t hst h
    · rw [← hp1 s]; exact (key t (s + 1) (by linarith [hs.1, ht.2]) (by linarith)).symm
  intro s hs t ht h
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h (main s hs t ht h1)
  · exact h1
  · exact absurd h.symm (main t ht s hs h1)

end Outer
end

section
/-! ## Polygon approximation of a smooth loop -/
open Set Metric Filter Topology
namespace Outer

lemma exists_prim (w : ℤ → ℝ) : ∃ S : ℤ → ℝ, ∀ k, S (k + 1) - S k = w k := by
  refine ⟨fun k => if 0 ≤ k then ∑ i ∈ Finset.range k.toNat, w i else -∑ i ∈ Finset.range (-k).toNat, w (-(i : ℤ) - 1), fun k => ?_⟩
  beta_reduce
  rcases lt_trichotomy k (-1) with h | h | h
  · rw [if_neg (by omega), if_neg (by omega)]
    have : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
    rw [this, Finset.sum_range_succ]
    have e : -(((-(k + 1)).toNat : ℕ) : ℤ) - 1 = k := by omega
    rw [e]; ring
  · subst h; simp
  · rw [if_pos (by omega), if_pos (by omega)]
    have : (k + 1).toNat = k.toNat + 1 := by omega
    rw [this, Finset.sum_range_succ, Int.toNat_of_nonneg (by omega)]; ring

/-- The polygon is dominated by a length function whose increase over one period is the sum of the side lengths. -/
lemma pl_dom {n : ℕ} (hn : 0 < n) {v : ℤ → ℂ} (hv : ∀ k, v (k + n) = v k) : ∃ Λ : ℝ → ℝ,
    (∀ s t, s ≤ t → ‖pl n v t - pl n v s‖ ≤ Λ t - Λ s) ∧
    ∀ t, Λ (t + 1) = Λ t + ∑ i ∈ Finset.range n, ‖v ((i : ℤ) + 1) - v i‖ := by
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨S, hS⟩ := exists_prim fun k => ‖v (k + 1) - v k‖
  let Λ : ℝ → ℝ := fun t => S ⌊(n : ℝ) * t⌋ + Int.fract (n * t) * ‖v (⌊(n : ℝ) * t⌋ + 1) - v ⌊(n : ℝ) * t⌋‖
  have hcell : ∀ {t : ℝ} {k : ℤ}, (k : ℝ) ≤ n * t → n * t ≤ k + 1 → Λ t = S k + (n * t - k) * ‖v (k + 1) - v k‖ := by
    intro t k h1 h2
    rcases h2.lt_or_eq with h | h
    · have hk : ⌊(n : ℝ) * t⌋ = k := Int.floor_eq_iff.mpr ⟨h1, h⟩
      simp only [Λ, Int.fract, hk]
    · have hk : ⌊(n : ℝ) * t⌋ = k + 1 := by rw [h]; exact_mod_cast Int.floor_intCast (k + 1)
      rw [show Λ t = S ⌊(n : ℝ) * t⌋ + (n * t - ⌊(n : ℝ) * t⌋) * ‖v (⌊(n : ℝ) * t⌋ + 1) - v ⌊(n : ℝ) * t⌋‖ from rfl, hk, h]
      have := hS k
      push_cast
      linarith
  refine ⟨Λ, dom_of_cells hn fun k s t h1 h2 h3 => ?_, fun t => ?_⟩
  · have h4 : (n : ℝ) * s ≤ n * t := by gcongr
    rw [hcell (h1.trans h4) h3, hcell h1 (h4.trans h3), pl_cell v (h1.trans h4) h3, pl_cell v h1 (h4.trans h3)]
    have e : v k + ((n * t - k : ℝ)) • (v (k + 1) - v k) - (v k + ((n * s - k : ℝ)) • (v (k + 1) - v k))
        = ((n * t - n * s : ℝ)) • (v (k + 1) - v k) := by simp only [Complex.real_smul]; push_cast; ring
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith)]
    linarith
  · have h : (n : ℝ) * (t + 1) = n * t + (n : ℤ) := by push_cast; ring
    have hSn : ∀ k, S (k + n) - S k = ∑ i ∈ Finset.range n, ‖v ((i : ℤ) + 1) - v i‖ := by
      have h0 : S (0 + n) - S 0 = ∑ i ∈ Finset.range n, ‖v ((i : ℤ) + 1) - v i‖ := by
        have := Finset.sum_range_sub (fun i : ℕ => S i) n
        simp only [Nat.cast_add, Nat.cast_one, hS, Nat.cast_zero] at this
        rw [zero_add, this]
      have hst : ∀ k, S (k + 1 + n) - S (k + 1) = S (k + n) - S k := by
        intro k
        have a := hS (k + n)
        have b := hS k
        rw [show k + (n : ℤ) + 1 = (k + 1) + n by ring, hv, hv] at a
        linarith
      intro k
      induction k using Int.induction_on with
      | zero => exact h0
      | succ i ih => rw [hst, ih]
      | pred i ih => have := hst (-(i : ℤ) - 1); rw [show -(i : ℤ) - 1 + 1 = -i by ring, ih] at this; exact this.symm
    simp only [Λ]
    rw [h, Int.fract_add_intCast, Int.floor_add_intCast, hv, add_right_comm, hv, ← hSn ⌊(n : ℝ) * t⌋]; ring

lemma pl_range {n : ℕ} (hn : 0 < n) {v : ℤ → ℂ} (hv : ∀ k, v (k + n) = v k) :
    range (pl n v) = ⋃ i : Fin n, segment ℝ (v ((i : ℕ) : ℤ)) (v (((i : ℕ) : ℤ) + 1)) := by
  have hn' : (0 : ℝ) < n := by positivity
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    have hp : Function.Periodic (pl n v) 1 := pl_add_one hv
    have h1 : pl n v t = pl n v (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      simpa using hp.int_mul ⌊t⌋ (Int.fract t)
    rw [h1]
    set x := Int.fract t
    have hx0 : 0 ≤ (n : ℝ) * x := mul_nonneg hn'.le (Int.fract_nonneg t)
    have hxn : (n : ℝ) * x < n := by nlinarith [Int.fract_lt_one t]
    have hk : ⌊(n : ℝ) * x⌋₊ < n := (Nat.floor_lt hx0).mpr hxn
    refine mem_iUnion.mpr ⟨⟨⌊(n : ℝ) * x⌋₊, hk⟩, ?_⟩
    have a := Nat.floor_le hx0
    have b := Nat.lt_floor_add_one ((n : ℝ) * x)
    rw [pl_cell v (k := ((⌊(n : ℝ) * x⌋₊ : ℕ) : ℤ)) (by exact_mod_cast a) (by exact_mod_cast b.le), segment_eq_image']
    exact ⟨n * x - ⌊(n : ℝ) * x⌋₊, ⟨by linarith, by linarith⟩, by simp⟩
  · refine iUnion_subset fun i => ?_
    rw [segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨((i : ℕ) + θ) / n, ?_⟩
    have e : (n : ℝ) * (((i : ℕ) + θ) / n) = (i : ℕ) + θ := by field_simp
    rw [pl_cell v (k := ((i : ℕ) : ℤ)) (by rw [e]; push_cast; linarith [hθ.1]) (by rw [e]; push_cast; linarith [hθ.2]), e]
    simp

lemma per_uc {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t, |s - t| ≤ δ → ‖f s - f t‖ ≤ ε := by
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  refine ⟨min (d / 2) 1, by positivity, fun s t hst => ?_⟩
  have h1 : |s - t| ≤ d / 2 := hst.trans (min_le_left _ _)
  have h2 := abs_le.mp (hst.trans (min_le_right _ _))
  have hs : f s = f (s - ⌊t⌋) := by have := hp.sub_int_mul_eq ⌊t⌋ (x := s); simpa using this.symm
  have ht : f t = f (t - ⌊t⌋) := by have := hp.sub_int_mul_eq ⌊t⌋ (x := t); simpa using this.symm
  have a := Int.floor_le t
  have b := Int.lt_floor_add_one t
  rw [hs, ht, ← dist_eq_norm]
  refine (h _ ⟨by linarith [h2.1], by linarith [h2.2]⟩ _ ⟨by linarith, by linarith⟩ ?_).le
  rw [Real.dist_eq, sub_sub_sub_cancel_right]; linarith

lemma bilip {c c' : ℝ → ℂ} (hc : ∀ t, HasDerivAt c (c' t) t) (hc' : Continuous c') (hp : Function.Periodic c 1)
    (hp' : Function.Periodic c' 1) (hne : ∀ t, c' t ≠ 0) (hi : ∀ s t, s < t → t < s + 1 → c s ≠ c t) :
    ∃ m > 0, ∀ s t, s ≤ t → t ≤ s + 1 / 2 → m * (t - s) ≤ ‖c t - c s‖ := by
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt
  have shift : ∀ x, c' x = c' (x - ⌊x⌋) := fun x => by have := hp'.sub_int_mul_eq ⌊x⌋ (x := x); simpa using this.symm
  have shiftc : ∀ x, ∀ k : ℤ, c x = c (x - k) := fun x k => by have := hp.sub_int_mul_eq k (x := x); simpa using this.symm
  obtain ⟨x0, -, hx0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc'.norm.continuousOn
  have hm0 : ∀ x, ‖c' x0‖ ≤ ‖c' x‖ := fun x => by
    rw [shift x]
    exact hx0 ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  have hpos : 0 < ‖c' x0‖ := norm_pos_iff.mpr (hne _)
  obtain ⟨d, hd, hosc⟩ := per_uc hc' hp' (half_pos hpos)
  have near : ∀ s t, s ≤ t → t ≤ s + d → ‖c' x0‖ / 2 * (t - s) ≤ ‖c t - c s‖ := by
    intro s t hst htd
    have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => c u - (u : ℂ) * c' s)
      (f' := fun u => c' u - 1 * c' s) (C := ‖c' x0‖ / 2) (fun u _ =>
        ((hc u).sub ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (c' s))).hasDerivWithinAt) (by
        intro u hu
        rw [one_mul]
        apply hosc
        rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
    rw [Real.norm_of_nonneg (by linarith)] at h
    have e : (c t - (t : ℂ) * c' s) - (c s - (s : ℂ) * c' s) = (c t - c s) - ((t - s : ℝ) : ℂ) * c' s := by push_cast; ring
    have h' : ‖(c t - c s) - ((t - s : ℝ) : ℂ) * c' s‖ ≤ ‖c' x0‖ / 2 * (t - s) := by rw [← e]; exact h
    have h2 := norm_sub_norm_le (((t - s : ℝ) : ℂ) * c' s) (c t - c s)
    rw [norm_sub_rev (((t - s : ℝ) : ℂ) * c' s) (c t - c s), norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h2
    have h3 := mul_le_mul_of_nonneg_left (hm0 s) (sub_nonneg.mpr hst)
    linarith
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (min d (1 / 2)) (1 / 2)) := isCompact_Icc.prod isCompact_Icc
  have hKn : (Icc (0 : ℝ) 1 ×ˢ Icc (min d (1 / 2)) (1 / 2)).Nonempty := ⟨(0, 1 / 2), by simp⟩
  obtain ⟨q, hq, hqm⟩ := hK.exists_isMinOn hKn (f := fun q : ℝ × ℝ => ‖c (q.1 + q.2) - c q.1‖) (by fun_prop)
  have hdm : 0 < min d (1 / 2) := by positivity
  have hqp : 0 < ‖c (q.1 + q.2) - c q.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hi _ _ (by linarith [hq.2.1]) (by linarith [hq.2.2])).symm)
  refine ⟨min (‖c' x0‖ / 2) ‖c (q.1 + q.2) - c q.1‖, by positivity, fun s t hst h => ?_⟩
  by_cases hc1 : t ≤ s + d
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hst)).trans (near s t hst hc1)
  · push Not at hc1
    have h1 := hqm (show (s - ⌊s⌋, t - s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (min d (1 / 2)) (1 / 2) from
      ⟨⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩,
        ⟨(min_le_left _ _).trans (by linarith), by linarith⟩⟩)
    have h2 : ‖c (q.1 + q.2) - c q.1‖ ≤ ‖c (s - ⌊s⌋ + (t - s)) - c (s - ⌊s⌋)‖ := h1
    rw [show s - ⌊s⌋ + (t - s) = t - (⌊s⌋ : ℝ) by ring, ← shiftc, ← shiftc] at h2
    calc _ ≤ ‖c (q.1 + q.2) - c q.1‖ * (t - s) := mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hst)
      _ ≤ ‖c (q.1 + q.2) - c q.1‖ * 1 := by gcongr; linarith
      _ ≤ _ := by rw [mul_one]; exact h2

lemma rat_near (z : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ w : ℂ, (∃ a b : ℚ, w = ⟨(a : ℝ), (b : ℝ)⟩) ∧ ‖w - z‖ ≤ ε := by
  obtain ⟨a, ha⟩ := Rat.denseRange_cast.exists_dist_lt z.re (half_pos hε)
  obtain ⟨b, hb⟩ := Rat.denseRange_cast.exists_dist_lt z.im (half_pos hε)
  refine ⟨⟨a, b⟩, ⟨a, b, rfl⟩, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [Real.dist_eq, abs_sub_comm] at ha hb
  simp only [Complex.sub_re, Complex.sub_im]; linarith

/-- A regular simple closed C¹ curve has arbitrarily close simple closed polygons with rational vertices. -/
theorem poly_approx {c c' : ℝ → ℂ} (hc : ∀ t, HasDerivAt c (c' t) t) (hc' : Continuous c') (hp : Function.Periodic c 1)
    (hp' : Function.Periodic c' 1) (hne : ∀ t, c' t ≠ 0) (hi : ∀ s t, s < t → t < s + 1 → c s ≠ c t) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (v : ℤ → ℂ), 0 < n ∧ (∀ k, ∃ a b : ℚ, v k = ⟨(a : ℝ), (b : ℝ)⟩) ∧ (∀ k, v (k + n) = v k) ∧
      Continuous (pl n v) ∧ InjOn (pl n v) (Ico 0 1) ∧ (∀ t, ‖pl n v t - c t‖ ≤ η) ∧
      ∀ k : ℤ, ‖v k - c (k / n)‖ ≤ η / n := by
  obtain ⟨m, hm, hbl⟩ := bilip hc hc' hp hp' hne hi
  let ε := min (η / 5) (m / 8)
  have hε : 0 < ε := by positivity
  have h1 : ε ≤ η / 5 := min_le_left _ _
  have h2 : ε ≤ m / 8 := min_le_right _ _
  obtain ⟨d, hd, hosc⟩ := per_uc hc' hp' hε
  obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt hd
  let n := n0 + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : (0 : ℝ) < n := by positivity
  have hnd : 1 / (n : ℝ) ≤ d := by simp only [n]; push_cast; exact hn0.le
  choose ρ hρ1 hρ2 using fun z : ℂ => rat_near z (show 0 < ε / n by positivity)
  let v : ℤ → ℂ := fun k => ρ (c (k / n))
  have hv : ∀ k : ℤ, ‖v k - c (k / n)‖ ≤ ε / n := fun k => hρ2 _
  have hvp : ∀ k, v (k + n) = v k := by
    intro k; simp only [v]; congr 1
    rw [← hp (k / n)]; congr 1; push_cast; field_simp
  have hl := pl_sub_lip hc hd hosc hn hnd hv
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt
  have hcont : Continuous (pl n v) := by
    have : LipschitzWith (Real.toNNReal (4 * ε)) fun t => pl n v t - c t := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, Real.dist_eq]
      rcases le_total s t with h | h
      · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (by linarith)]; exact hl s t h
      · rw [abs_of_nonneg (by linarith)]; exact hl t s h
    exact (this.continuous.add hcc).congr fun t => by simp
  refine ⟨n, v, hn, fun k => hρ1 _, hvp, hcont, ?_, fun t => ?_, fun k => (hv k).trans ?_⟩
  · exact inj_of_lip (show 4 * ε < m by linarith) (pl_add_one hvp) hbl hl
  · let k := ⌊(n : ℝ) * t⌋
    have a := Int.floor_le ((n : ℝ) * t)
    have b := Int.lt_floor_add_one ((n : ℝ) * t)
    have hkt : (k : ℝ) / n ≤ t := by rw [div_le_iff₀ hn', mul_comm]; exact a
    have h3 := hl _ _ hkt
    rw [pl_grid hn] at h3
    have h4 := hv k
    have h5 : t - (k : ℝ) / n ≤ 1 / n := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn', mul_comm]; linarith
    have h6 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hn
    have h7 : ε / n ≤ ε := div_le_self hε.le (by exact_mod_cast hn)
    have h8 : 4 * ε * (t - (k : ℝ) / n) ≤ 4 * ε * 1 := by gcongr; linarith
    have h9 : ‖pl n v t - c t‖ ≤ ‖(pl n v t - c t) - (v k - c (k / n))‖ + ‖v k - c (k / n)‖ := by
      simpa using norm_add_le ((pl n v t - c t) - (v k - c (k / n))) (v k - c (k / n))
    linarith
  · gcongr; linarith

end Outer
end

section
/-! ## The exterior map and one polygon -/
open Set Metric Filter Topology
namespace Outer

lemma loop_sch {γ : ℝ → ℂ} (hγ : Continuous γ) (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) :
    ∃ Φ : ℂ ≃ₜ ℂ, Φ '' sphere 0 1 = range γ := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let Γ : AddCircle (1 : ℝ) → ℂ := hp.lift
  have hΓc : Continuous Γ := continuous_coinduced_dom.mpr hγ
  have hΓi : Function.Injective Γ := by
    intro x y
    induction x using QuotientAddGroup.induction_on with | H s =>
    induction y using QuotientAddGroup.induction_on with | H t =>
    intro h
    obtain ⟨k, hk⟩ := inj_mod hp hi (show γ s = γ t from h)
    rw [hk]; exact coe_add_int t k
  let C := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  have hm : ∀ z : sphere (0 : ℂ) 1, z.1 ∈ Submonoid.unitSphere ℂ := fun z => z.2
  let j : sphere (0 : ℂ) 1 → ℂ := fun z => Γ (C.symm ⟨z.1, hm z⟩)
  have hjc : Continuous j := hΓc.comp (C.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hji : Function.Injective j := by
    intro x y h
    have := C.symm.injective (hΓi h)
    exact Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) this)
  obtain ⟨Φ, hΦ⟩ := schoenflies j (hjc.isClosedEmbedding hji).isEmbedding
  refine ⟨Φ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hΦ ⟨z, hz⟩]
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (C.symm ⟨z, hm ⟨z, hz⟩⟩)
    exact ⟨s, by show γ s = Γ _; rw [← hs]; rfl⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨C (t : AddCircle (1 : ℝ)), (C (t : AddCircle (1 : ℝ))).2, ?_⟩
    rw [hΦ ⟨_, (C (t : AddCircle (1 : ℝ))).2⟩]
    show Γ (C.symm (C t)) = γ t
    rw [C.symm_apply_apply]; rfl

lemma ext_preconn {R : ℝ} (hR : 0 ≤ R) : IsPreconnected {z : ℂ | R < ‖z‖} := by
  have : {z : ℂ | R < ‖z‖} = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi R ×ˢ univ) := by
    ext z; constructor
    · intro hz; exact ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨p, hp, rfl⟩
      have h1 : R < p.1 := hp.1
      simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      rwa [Real.norm_of_nonneg (hR.trans h1.le)]
  rw [this]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)

/-- A connected set missing the curve lies on one side. -/
lemma one_side (Φ : ℂ ≃ₜ ℂ) {C : Set ℂ} (hC : IsPreconnected C) (hd : ∀ x ∈ C, x ∉ Φ '' sphere 0 1) :
    C ⊆ Φ '' ball 0 1 ∨ C ⊆ Φ '' {z | 1 < ‖z‖} := by
  have h1 : IsOpen (Φ '' ball 0 1) := Φ.isOpenMap _ isOpen_ball
  have h2 : IsOpen (Φ '' {z | 1 < ‖z‖}) := Φ.isOpenMap _ (isOpen_lt continuous_const continuous_norm)
  refine hC.subset_or_subset h1 h2 ?_ ?_
  · rw [disjoint_image_iff Φ.injective, Set.disjoint_left]
    intro z hz hz'; exact absurd (mem_ball_zero_iff.mp hz) (not_lt.mpr (le_of_lt hz'))
  · intro x hx
    rcases lt_trichotomy ‖Φ.symm x‖ 1 with h | h | h
    · exact Or.inl ⟨Φ.symm x, by simpa using h, by simp⟩
    · exact absurd ⟨Φ.symm x, by simpa using h, by simp⟩ (hd x hx)
    · exact Or.inr ⟨Φ.symm x, h, by simp⟩

lemma homeo_region (Φ : ℂ ≃ₜ ℂ) : IsCompact (Φ '' closedBall 0 1) ∧ interior (Φ '' closedBall 0 1) = Φ '' ball 0 1 ∧
    frontier (Φ '' closedBall 0 1) = Φ '' sphere 0 1 ∧ closure (Φ '' ball 0 1) = Φ '' closedBall 0 1 :=
  ⟨(isCompact_closedBall _ _).image Φ.continuous,
    by rw [← Φ.image_interior, interior_closedBall _ one_ne_zero],
    by rw [← Φ.image_frontier, frontier_closedBall _ one_ne_zero],
    by rw [← Φ.image_closure, closure_ball _ one_ne_zero]⟩

lemma region_eq (Φ : ℂ ≃ₜ ℂ) {S : Set ℂ} (hS : IsCompact S) (hne : (interior S).Nonempty) (hcl : S = closure (interior S))
    (hf : frontier S = Φ '' sphere 0 1) : S = Φ '' closedBall 0 1 := by
  have hside : ∀ C, IsPreconnected C → (∀ x ∈ C, x ∉ Φ '' sphere 0 1) → (C ∩ interior S).Nonempty → C ⊆ interior S := by
    intro C hC hd hn
    have hcov : C ⊆ interior S ∪ Sᶜ := by
      intro x hx
      by_cases h : x ∈ S
      · left; by_contra h'
        exact hd x hx (hf ▸ ⟨subset_closure h, h'⟩)
      · exact Or.inr h
    rcases hC.subset_or_subset isOpen_interior hS.isClosed.isOpen_compl
      (Set.disjoint_left.mpr fun x h1 h2 => h2 (interior_subset h1)) hcov with h | h
    · exact h
    · obtain ⟨x, h1, h2⟩ := hn; exact absurd (interior_subset h2) (h h1)
  have hint : interior S ⊆ Φ '' ball 0 1 := by
    have hout : ∀ x ∈ Φ '' {z : ℂ | 1 < ‖z‖}, x ∉ interior S := by
      intro x hx hxS
      have := hside _ ((ext_preconn zero_le_one).image Φ Φ.continuous.continuousOn) (by
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
        rw [Φ.injective hwz, mem_sphere_zero_iff_norm] at hw
        exact (ne_of_gt (show 1 < ‖z‖ from hz)) hw) ⟨x, hx, hxS⟩
      have hb : Bornology.IsBounded {z : ℂ | 1 < ‖z‖} := by
        refine (hS.image Φ.symm.continuous).isBounded.subset fun z hz => ?_
        exact ⟨Φ z, interior_subset (this ⟨z, hz, rfl⟩), by simp⟩
      obtain ⟨M, hM⟩ := hb.exists_norm_le
      have h1 := hM ((|M| + 2 : ℝ) : ℂ) (by
        show 1 < ‖_‖
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith [abs_nonneg M])
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
      linarith [le_abs_self M]
    intro x hx
    rcases lt_trichotomy ‖Φ.symm x‖ 1 with h | h | h
    · exact ⟨Φ.symm x, by simpa using h, by simp⟩
    · exact absurd hx (by
        have : x ∈ frontier S := hf ▸ ⟨Φ.symm x, by simpa using h, by simp⟩
        exact this.2)
    · exact absurd hx (hout x ⟨Φ.symm x, h, by simp⟩)
  have hball : Φ '' ball 0 1 ⊆ interior S := by
    refine hside _ ((convex_ball (0 : ℂ) 1).isPreconnected.image Φ Φ.continuous.continuousOn) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
      rw [Φ.injective hwz, mem_sphere_zero_iff_norm] at hw
      exact (ne_of_lt (mem_ball_zero_iff.mp hz)) hw
    · obtain ⟨x, hx⟩ := hne; exact ⟨x, hint hx, hx⟩
  rw [hcl, Subset.antisymm hint hball, (homeo_region Φ).2.2.2]

lemma inv_cont (K : ℂ ≃ₜ ℂ) (h0 : K 0 = 0) : Continuous fun v => (K v⁻¹)⁻¹ := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · rw [continuousAt_iff_punctured_nhds, inv_zero, h0, inv_zero]
    have h1 : Tendsto (fun v : ℂ => K v⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
      have h2 : Tendsto K (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
        rw [Metric.cobounded_eq_cocompact]; exact K.isClosedEmbedding.tendsto_cocompact
      exact h2.comp tendsto_inv₀_nhdsNE_zero
    exact tendsto_inv₀_cobounded.comp h1
  · have h1 : K v⁻¹ ≠ 0 := fun h => inv_ne_zero hv (K.injective (h.trans h0.symm))
    exact (K.continuous.continuousAt.comp (continuousAt_inv₀ hv)).inv₀ h1

/-- The exterior of the curve in inverted coordinates, again as the image of the disc under a homeomorphism. -/
noncomputable def invH (Φ : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ :=
  let K : ℂ ≃ₜ ℂ := Φ.trans (Homeomorph.subRight (Φ 0))
  have h0 : K 0 = 0 := by simp [K]
  have h0' : K.symm 0 = 0 := by rw [← h0, K.symm_apply_apply, h0]
  { toFun := fun v => (K v⁻¹)⁻¹
    invFun := fun v => (K.symm v⁻¹)⁻¹
    left_inv := fun v => by simp
    right_inv := fun v => by simp
    continuous_toFun := inv_cont K h0
    continuous_invFun := inv_cont K.symm h0' }

lemma invH_apply (Φ : ℂ ≃ₜ ℂ) (v : ℂ) : invH Φ v = (Φ v⁻¹ - Φ 0)⁻¹ := rfl

/-- Conformal parametrization `E z = Φ 0 + (G z)⁻¹` of the exterior, with boundary values. -/
structure Pkg (Φ : ℂ ≃ₜ ℂ) (G : ℂ → ℂ) : Prop where
  dc : DiffContOnCl ℂ G (ball 0 1)
  zero : G 0 = 0
  ne : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → G z ≠ 0
  inj : InjOn G (ball 0 1)
  injs : InjOn G (sphere 0 1)
  der : ∀ z ∈ ball (0 : ℂ) 1, deriv G z ≠ 0
  out : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ∃ x, 1 < ‖x‖ ∧ Φ 0 + (G z)⁻¹ = Φ x
  bdy : ∀ z ∈ sphere (0 : ℂ) 1, ∃ x ∈ sphere (0 : ℂ) 1, Φ 0 + (G z)⁻¹ = Φ x
  surj : ∀ x ∈ sphere (0 : ℂ) 1, ∃ z ∈ sphere (0 : ℂ) 1, Φ 0 + (G z)⁻¹ = Φ x

lemma ball_sc : IsSimplyConnected (ball (0 : ℂ) 1) := by
  have : ContractibleSpace (ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) 1))

theorem exists_pkg (Φ : ℂ ≃ₜ ℂ) : ∃ G, Pkg Φ G := by
  let h := invH Φ
  have hh0 : h 0 = 0 := by rw [show h 0 = (Φ 0⁻¹ - Φ 0)⁻¹ from invH_apply Φ 0]; simp
  have hE : ∀ y, Φ 0 + (h y)⁻¹ = Φ y⁻¹ := fun y => by rw [show h y = (Φ y⁻¹ - Φ 0)⁻¹ from invH_apply Φ y]; simp
  have hsc : IsSimplyConnected (h '' ball 0 1) := by
    have := ball_sc.simplyConnectedSpace
    exact ((h.image (ball 0 1)).symm.toHomotopyEquiv).simplyConnectedSpace
  obtain ⟨F, hF, hFi, hFim, hF0, hFd, g, hg, hgF⟩ := riemann (h.isOpenMap _ isOpen_ball) hsc
    (((isCompact_closedBall (0 : ℂ) 1).image h.continuous).isBounded.subset (image_mono ball_subset_closedBall))
    (p := 0) ⟨0, mem_ball_self one_pos, hh0⟩
  have D : Dat h F g := ⟨hF, hFi, hFim, hg, hgF⟩
  obtain ⟨G, hGdc, hGF, hGs, hGi⟩ := carath D
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have h0 : G 0 = 0 := by rw [hGF (mem_ball_self one_pos), hF0]
  have hnes : ∀ z ∈ sphere (0 : ℂ) 1, G z ≠ 0 := fun z hz e => by
    have := hGs z hz
    rw [e, ← hh0, h.symm_apply_apply, norm_zero] at this; exact zero_ne_one this
  have hinj : InjOn G (ball 0 1) := hFi.congr hGF.symm
  have hneb : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → G z ≠ 0 := fun z hz hz0 e =>
    hz0 (hinj hz (mem_ball_self one_pos) (e.trans h0.symm))
  have hval : ∀ z, Φ 0 + (G z)⁻¹ = Φ (h.symm (G z))⁻¹ := fun z => by rw [← hE, h.apply_symm_apply]
  refine ⟨G, hGdc, h0, fun z hz hz0 => ?_, hinj, hGi, fun z hz => ?_, fun z hz hz0 => ⟨_, ?_, hval z⟩,
    fun z hz => ⟨_, ?_, hval z⟩, fun x hx => ?_⟩
  · rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with h1 | h1
    · exact hneb z (by simpa using h1) hz0
    · exact hnes z (by simpa using h1)
  · have : G =ᶠ[𝓝 z] F := by filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hGF hw
    rw [this.deriv_eq]; exact hFd z hz
  · have h1 := D.f_mem hz
    rw [← hGF hz, mem_ball_zero_iff] at h1
    have h2 : h.symm (G z) ≠ 0 := fun e => hneb z hz hz0 (by rw [← h.apply_symm_apply (G z), e, hh0])
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr h2)).mpr h1
  · rw [mem_sphere_zero_iff_norm, norm_inv, hGs z hz, inv_one]
  · have hx1 := mem_sphere_zero_iff_norm.mp hx
    have hc : IsClosed (G '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (hcl ▸ hGdc.2)).isClosed
    have hsub : h '' closedBall 0 1 ⊆ G '' closedBall 0 1 := by
      rw [← (homeo_region h).2.2.2]
      refine closure_minimal ?_ hc
      rw [← hFim]
      rintro _ ⟨z, hz, rfl⟩; exact ⟨z, ball_subset_closedBall hz, hGF hz⟩
    obtain ⟨z, hz, hzx⟩ := hsub ⟨x⁻¹, by simp [hx1], rfl⟩
    refine ⟨z, ?_, by rw [hzx, hE, inv_inv]⟩
    rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with h1 | h1
    · exfalso
      have hz' : z ∈ ball (0 : ℂ) 1 := by simpa using h1
      have h2 := D.f_mem hz'
      rw [← hGF hz', hzx, h.symm_apply_apply, mem_ball_zero_iff, norm_inv, hx1, inv_one] at h2
      exact lt_irrefl _ h2
    · simpa using h1

noncomputable def ang (t : ℝ) : ℂ := Complex.exp (t * (2 * Real.pi * Complex.I))

lemma ang_norm (t : ℝ) : ‖ang t‖ = 1 := by
  rw [ang, show (t : ℂ) * (2 * Real.pi * Complex.I) = ((t * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
lemma ang_ne (t : ℝ) : ang t ≠ 0 := Complex.exp_ne_zero _
lemma ang_per : Function.Periodic ang 1 := fun t => by
  rw [ang, ang, Complex.ofReal_add, add_mul, Complex.ofReal_one, one_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
lemma ang_cont : Continuous ang := by unfold ang; fun_prop
lemma ang_inj {s t : ℝ} (h : ang s = ang t) : ∃ k : ℤ, s = t + k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, ?_⟩
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have : ((s : ℂ)) = ((t + k : ℝ) : ℂ) := by
    apply mul_right_cancel₀ h2; rw [hk]; push_cast; ring
  exact_mod_cast this
lemma ang_surj {z : ℂ} (hz : ‖z‖ = 1) : ∃ t, ang t = z := by
  refine ⟨z.arg / (2 * Real.pi), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  rw [ang, ← h]; congr 1
  rw [h]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp
lemma ang_pow (n k : ℕ) : ang (1 / n) ^ k = ang (k / n) := by
  rw [ang, ang, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
lemma ang_deriv (t : ℝ) : HasDerivAt ang (ang t * (2 * Real.pi * Complex.I)) t := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (2 * Real.pi * Complex.I)).cexp
  exact h.congr_deriv (by simp [ang])
lemma int_lt {m : ℤ} {s t : ℝ} (h : s = t + m) (h1 : s < t) (h2 : t < s + 1) : False := by
  have a : m < (0 : ℤ) := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
  have b : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
  omega

/-- A closed curve near the image of a circle winds around `Φ 0`: it has no periodic logarithm. -/
lemma winds {Φ : ℂ ≃ₜ ℂ} {G : ℂ → ℂ} (P : Pkg Φ G) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {p : ℝ → ℂ} (hp : Continuous p)
    (hpp : Function.Periodic p 1) (hclose : ∀ t, ‖p t - (Φ 0 + (G (r * ang t))⁻¹)‖ < ‖(G (r * ang t))⁻¹‖) :
    ¬ ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧ ∀ t, Complex.exp (f t) = p t - Φ 0 := by
  rintro ⟨f, hf, hfp, hfe⟩
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  let w : ℝ → ℂ := fun t => r * ang t
  have hw : ∀ t, w t ∈ ball (0 : ℂ) 1 := fun t => by
    rw [mem_ball_zero_iff, norm_mul, ang_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  have hw0 : ∀ t, w t ≠ 0 := fun t => mul_ne_zero (by exact_mod_cast hr0.ne') (ang_ne t)
  have hwc : Continuous w := continuous_const.mul ang_cont
  have hwp : ∀ t, w (t + 1) = w t := fun t => by simp only [w]; rw [ang_per]
  have hDc : ContinuousOn (dslope G 0) (ball 0 1) := ((Complex.differentiableOn_dslope hball).mpr P.dc.1).continuousOn
  obtain ⟨κ, hκ, hκe⟩ := Complex.exists_continuousOn_eqOn_exp_comp ball_sc isOpen_ball hDc (by
    rintro ⟨z, hz, h⟩
    rcases eq_or_ne z 0 with rfl | h0
    · rw [dslope_same] at h; exact P.der 0 hz h
    · rw [dslope_of_ne _ h0, slope_def_field, P.zero, sub_zero, sub_zero] at h
      rcases div_eq_zero_iff.mp h with h | h
      · exact P.ne z (ball_subset_closedBall hz) h0 h
      · exact h0 h)
  have hGw : ∀ t, G (w t) = Complex.exp (Complex.log r + t * (2 * Real.pi * Complex.I) + κ (w t)) := by
    intro t
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (by exact_mod_cast hr0.ne'), show Complex.exp (κ (w t)) = dslope G 0 (w t) from hκe (hw t),
      dslope_of_ne _ (hw0 t), slope_def_field, P.zero, sub_zero, sub_zero]
    show _ = w t * _
    field_simp [hw0 t]
  have hGne : ∀ t, G (w t) ≠ 0 := fun t => by rw [hGw]; exact Complex.exp_ne_zero _
  let q : ℝ → ℂ := fun t => (p t - Φ 0) * G (w t)
  have hGc : Continuous fun t => G (w t) := P.dc.1.continuousOn.comp_continuous hwc hw
  have hq1 : ∀ t, ‖q t - 1‖ < 1 := by
    intro t
    have e : q t - 1 = (p t - (Φ 0 + (G (w t))⁻¹)) * G (w t) := by
      simp only [q]; have := hGne t; field_simp; ring
    rw [e, norm_mul]
    have := hclose t
    have h1 := norm_pos_iff.mpr (hGne t)
    calc _ < ‖(G (w t))⁻¹‖ * ‖G (w t)‖ := mul_lt_mul_of_pos_right this h1
      _ = 1 := by rw [norm_inv]; field_simp
  have hslit : ∀ t, q t ∈ Complex.slitPlane := fun t => by
    have := Complex.mem_slitPlane_of_norm_lt_one (hq1 t); simpa using this
  have hψ : Continuous fun t => Complex.log (q t) := ((hp.sub continuous_const).mul hGc).clog hslit
  have hqp : ∀ t, q (t + 1) = q t := fun t => by simp only [q]; rw [hpp, hwp]
  let u : ℝ → ℂ := fun t => f t - Complex.log (q t) + (Complex.log r + t * (2 * Real.pi * Complex.I) + κ (w t))
  have hu : Continuous u := (hf.sub hψ).add (((continuous_const).add (by fun_prop)).add (hκ.comp_continuous hwc hw))
  have hue : ∀ t, Complex.exp (u t) = 1 := by
    intro t
    have h1 : p t - Φ 0 ≠ 0 := by rw [← hfe]; exact Complex.exp_ne_zero _
    simp only [u]
    rw [Complex.exp_add, Complex.exp_sub, ← hGw, hfe, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t))]
    simp only [q]; have := hGne t; field_simp
  choose m hm using fun t => Complex.exp_eq_one_iff.mp (hue t)
  have hmc : Continuous m := by
    refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr ?_
    have : (((↑) : ℤ → ℝ) ∘ m) = fun t => (u t / (2 * Real.pi * Complex.I)).re := by
      ext t; rw [hm, mul_div_assoc, div_self Complex.two_pi_I_ne_zero, mul_one]; simp
    rw [this]; fun_prop
  have h01 : m 1 = m 0 := PreconnectedSpace.constant inferInstance hmc
  have h2 : u 1 = u 0 := by rw [hm, hm, h01]
  have a1 : f 1 = f 0 := by simpa using hfp 0
  have a2 : q 1 = q 0 := by simpa using hqp 0
  have a3 : w 1 = w 0 := by simpa using hwp 0
  simp only [u, a1, a2, a3] at h2
  have : (2 * Real.pi * Complex.I : ℂ) = 0 := by push_cast at h2; linear_combination h2
  exact Complex.two_pi_I_ne_zero this

/-- One approximating polygon. -/
theorem step {Φ : ℂ ≃ₜ ℂ} {G : ℂ → ℂ} (P : Pkg Φ G) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ z : ℂ, ‖z‖ = 1 → ∀ n : ℕ, 0 < n →
      ∑ k : Fin n, ‖(G (z * ang (1 / n) ^ ((k : ℕ) + 1)))⁻¹ - (G (z * ang (1 / n) ^ (k : ℕ)))⁻¹‖ ≤ L)
    {R η : ℝ} (hR : 1 < R) (hη : 0 < η) : ∃ (n : ℕ) (v : ℤ → ℂ), 0 < n ∧ (∀ k, ∃ a b : ℚ, v k = ⟨(a : ℝ), (b : ℝ)⟩) ∧
      (∀ k, v (k + n) = v k) ∧ Continuous (pl n v) ∧ InjOn (pl n v) (Ico 0 1) ∧
      (∀ t, ‖pl n v t - (Φ 0 + (G (ang t))⁻¹)‖ ≤ η) ∧ (∀ t, pl n v t ∈ Φ '' ball 0 R) ∧
      (∀ t, pl n v t ∉ Φ '' closedBall 0 1) ∧ ∑ i ∈ Finset.range n, ‖v ((i : ℤ) + 1) - v i‖ ≤ L + η ∧
      ¬ ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧ ∀ t, Complex.exp (f t) = pl n v t - Φ 0 := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  let E : ℂ → ℂ := fun z => Φ 0 + (G z)⁻¹
  let A : Set ℂ := closedBall 0 1 ∩ {z | 1 / 2 ≤ ‖z‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hA0 : ∀ z ∈ A, z ≠ 0 := fun z hz h => by have : (1 : ℝ) / 2 ≤ ‖z‖ := hz.2; rw [h, norm_zero] at this; linarith
  have hEc : ContinuousOn E A := continuousOn_const.add
    ((((hcl ▸ P.dc.2 : ContinuousOn G (closedBall 0 1))).mono inter_subset_left).inv₀ fun z hz => P.ne z hz.1 (hA0 z hz))
  obtain ⟨κ, hκ, hκs⟩ := ((isCompact_sphere (0 : ℂ) 1).image Φ.continuous).exists_cthickening_subset_open
    (Φ.isOpenMap _ (isOpen_ball (x := 0) (ε := R))) (image_mono (sphere_subset_closedBall.trans (closedBall_subset_ball hR)))
  let η1 := min (η / 2) (κ / 2)
  have hη1 : 0 < η1 := by positivity
  have hη1a : η1 ≤ η / 2 := min_le_left _ _
  have hη1b : η1 ≤ κ / 2 := min_le_right _ _
  obtain ⟨d, hd, huc⟩ := Metric.uniformContinuousOn_iff.mp (hA.uniformContinuousOn_of_continuous hEc) η1 hη1
  let r := max (1 / 2) (max (1 - d / 2) (L / (L + η / 2)))
  have hr1 : r < 1 := max_lt (by norm_num) (max_lt (by linarith) ((div_lt_one (by positivity)).mpr (by linarith)))
  have hra : 1 / 2 ≤ r := le_max_left _ _
  have hrb : 1 - d / 2 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hrc : L / (L + η / 2) ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hr0 : 0 < r := by linarith
  have hw : ∀ t, ‖(r : ℂ) * ang t‖ = r := fun t => by
    rw [norm_mul, ang_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hwb : ∀ t, (r : ℂ) * ang t ∈ ball (0 : ℂ) 1 := fun t => by rw [mem_ball_zero_iff, hw]; exact hr1
  have hw0 : ∀ t, (r : ℂ) * ang t ≠ 0 := fun t => norm_pos_iff.mp (by rw [hw]; exact hr0)
  have hGne : ∀ t, G (r * ang t) ≠ 0 := fun t => P.ne _ (ball_subset_closedBall (hwb t)) (hw0 t)
  have hnear : ∀ t, ‖E (r * ang t) - E (ang t)‖ < η1 := by
    intro t
    rw [← dist_eq_norm]
    refine huc _ ⟨ball_subset_closedBall (hwb t), by show _ ≤ ‖_‖; rw [hw]; exact hra⟩ _
      ⟨by simp [ang_norm], by show _ ≤ ‖_‖; rw [ang_norm]; norm_num⟩ ?_
    have : (r : ℂ) * ang t - ang t = ((r - 1 : ℝ) : ℂ) * ang t := by push_cast; ring
    rw [dist_eq_norm, this, norm_mul, ang_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  let c : ℝ → ℂ := fun t => E (r * ang t)
  let c' : ℝ → ℂ := fun t => -(deriv G (r * ang t) * (r * (ang t * (2 * Real.pi * Complex.I)))) / G (r * ang t) ^ 2
  have hcd : ∀ t, HasDerivAt c (c' t) t := by
    intro t
    have h1 : HasDerivAt (fun t => (r : ℂ) * ang t) (r * (ang t * (2 * Real.pi * Complex.I))) t := (ang_deriv t).const_mul _
    have h2 := ((P.dc.1.differentiableAt (isOpen_ball.mem_nhds (hwb t))).hasDerivAt).scomp t h1
    have h3 := (h2.inv (hGne t)).const_add (Φ 0)
    refine h3.congr_deriv ?_
    simp only [c', smul_eq_mul, Function.comp]; rw [mul_comm (deriv G _)]
  have hwc : Continuous fun t => (r : ℂ) * ang t := continuous_const.mul ang_cont
  have hc' : Continuous c' := by
    have h1 : Continuous fun t => deriv G (r * ang t) :=
      ((P.dc.1.deriv isOpen_ball).continuousOn).comp_continuous hwc hwb
    have h2 : Continuous fun t => G (r * ang t) := P.dc.1.continuousOn.comp_continuous hwc hwb
    exact ((h1.mul (continuous_const.mul (ang_cont.mul continuous_const))).neg).div (h2.pow 2) fun t => pow_ne_zero _ (hGne t)
  have hcp : Function.Periodic c 1 := fun t => by simp only [c]; rw [ang_per]
  have hcp' : Function.Periodic c' 1 := fun t => by simp only [c']; rw [ang_per]
  have hne : ∀ t, c' t ≠ 0 := fun t => div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (P.der _ (hwb t))
    (mul_ne_zero (by exact_mod_cast hr0.ne') (mul_ne_zero (ang_ne t) Complex.two_pi_I_ne_zero)))) (pow_ne_zero _ (hGne t))
  have hci : ∀ s t, s < t → t < s + 1 → c s ≠ c t := by
    intro s t h1 h2 h
    have h3 := P.inj (hwb s) (hwb t) (inv_injective (add_left_cancel h))
    obtain ⟨m, hm⟩ := ang_inj (mul_left_cancel₀ (by exact_mod_cast hr0.ne') h3)
    exact int_lt hm h1 h2
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun t => (hcd t).continuousAt
  have hrange : IsCompact (c '' Icc 0 1) := isCompact_Icc.image hcc
  have hcfr : ∀ t, c t ∈ c '' Icc 0 1 := fun t => by
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    conv_rhs => rw [← Int.fract_add_floor t]
    exact (per_int hcp _ _).symm
  have hdisj : Disjoint (c '' Icc 0 1) (Φ '' closedBall 0 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, _, rfl⟩ ⟨y, hy, hyt⟩
    obtain ⟨x, hx, hxt⟩ := P.out _ (hwb t) (hw0 t)
    have : y = x := Φ.injective (hyt.trans hxt)
    rw [this, mem_closedBall_zero_iff] at hy; linarith
  obtain ⟨ρ, hρ, hρd⟩ := Metric.exists_pos_forall_lt_edist hrange (homeo_region Φ).1.isClosed hdisj
  have hρ' : ∀ t, ∀ y ∈ Φ '' closedBall 0 1, (ρ : ℝ) < ‖c t - y‖ := by
    intro t y hy
    have := hρd _ (hcfr t) y hy
    rw [edist_nndist] at this
    rw [← dist_eq_norm]; exact_mod_cast this
  let η2 := min (min (η / 4) (κ / 2)) ρ
  have hη2 : 0 < η2 := by positivity
  have hη2a : η2 ≤ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2b : η2 ≤ κ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη2c : η2 ≤ ρ := min_le_right _ _
  obtain ⟨n, v, hn, hrat, hper, hpc, hpi, hpn, hvn⟩ := poly_approx hcd hc' hcp hcp' hne hci hη2
  have hn' : (0 : ℝ) < n := by positivity
  have htot : ∀ t, ‖pl n v t - E (ang t)‖ ≤ η2 + η1 := fun t => by
    have := norm_add_le (pl n v t - c t) (c t - E (ang t))
    rw [sub_add_sub_cancel] at this
    exact this.trans (add_le_add (hpn t) (hnear t).le)
  refine ⟨n, v, hn, hrat, hper, hpc, hpi, fun t => (htot t).trans (by linarith), fun t => ?_, fun t ht => ?_, ?_, ?_⟩
  · apply hκs
    obtain ⟨x, hx, hxt⟩ := P.bdy (ang t) (by simp [ang_norm])
    refine mem_cthickening_of_dist_le _ (Φ x) _ _ ⟨x, hx, rfl⟩ ?_
    rw [← hxt, dist_eq_norm]; exact (htot t).trans (by linarith)
  · have := hρ' t _ ht
    rw [norm_sub_rev] at this
    linarith [hpn t]
  · have hb := poly_bound (L := L) P.dc P.zero P.ne (P.der 0 (mem_ball_self one_pos)) (n := n) (ang_norm (1 / n))
      (fun z hz => hL z hz n hn) (z := (r : ℂ)) (by exact_mod_cast hr0.ne') (by
        rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1.le)
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le] at hb
    have hc1 : ∑ k : Fin n, ‖(G (r * ang (1 / n) ^ ((k : ℕ) + 1)))⁻¹ - (G (r * ang (1 / n) ^ (k : ℕ)))⁻¹‖
        = ∑ i ∈ Finset.range n, ‖c (((i : ℤ) + 1 : ℤ) / n) - c ((i : ℤ) / n)‖ := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => ‖c (((i : ℤ) + 1 : ℤ) / n) - c ((i : ℤ) / n)‖)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ang_pow, ang_pow]
      simp only [c, E]; push_cast; congr 1; ring
    rw [hc1] at hb
    have hb2 : ∑ i ∈ Finset.range n, ‖c (((i : ℤ) + 1 : ℤ) / n) - c ((i : ℤ) / n)‖ ≤ L + η / 2 := by
      have h1 : L ≤ r * (L + η / 2) := (div_le_iff₀ (by positivity)).mp hrc
      exact le_of_mul_le_mul_left (hb.trans h1) hr0
    have hb3 : ∑ i ∈ Finset.range n, ‖v ((i : ℤ) + 1) - v i‖ ≤
        ∑ i ∈ Finset.range n, (‖c (((i : ℤ) + 1 : ℤ) / n) - c ((i : ℤ) / n)‖ + 2 * (η2 / n)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have e : v ((i : ℤ) + 1) - v i = (c (((i : ℤ) + 1 : ℤ) / n) - c ((i : ℤ) / n)) +
          ((v ((i : ℤ) + 1) - c (((i : ℤ) + 1 : ℤ) / n)) - (v i - c ((i : ℤ) / n))) := by ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
      linarith [hvn ((i : ℤ) + 1), hvn i]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hb3
    have : (n : ℝ) * (2 * (η2 / n)) = 2 * η2 := by field_simp
    linarith
  · refine winds P hr0 hr1 hpc (pl_add_one hper) fun t => ?_
    have h1 := hρ' t (Φ 0) ⟨0, by simp, rfl⟩
    have h2 : c t - Φ 0 = (G (r * ang t))⁻¹ := by simp only [c, E]; ring
    rw [h2] at h1
    exact lt_of_le_of_lt ((hpn t).trans hη2c) h1

end Outer
end

section
/-! ## The nested sequence in ℂ -/
open Set Metric Filter Topology
namespace Outer

/-- Same conditions as `IsJordanRegion` in the statement, in any metric space. -/
def JR {α : Type*} [PseudoMetricSpace α] (S : Set α) (γ : ℝ → α) : Prop :=
  IsCompact S ∧ (interior S).Nonempty ∧ S = closure (interior S) ∧
  Continuous γ ∧ Function.Periodic γ 1 ∧ InjOn γ (Ico 0 1) ∧
  range γ = frontier S ∧ BddAbove (plen γ) ∧ 0 < sSup (plen γ)

lemma plen_isom {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] (e : α ≃ᵢ β) (γ : ℝ → α) :
    plen (fun t => e (γ t)) = plen γ := by
  ext l; simp only [plen, e.dist_eq]

lemma JR.map {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] (e : α ≃ᵢ β) {S : Set α} {γ : ℝ → α}
    (h : JR S γ) : JR (e '' S) (fun t => e (γ t)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hi : interior (e '' S) = e '' interior S := (e.toHomeomorph.image_interior S).symm
  refine ⟨h1.image e.continuous, by rw [hi]; exact h2.image _, ?_, e.continuous.comp h4, fun t => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hi]; conv_lhs => rw [h3]
    exact e.toHomeomorph.image_closure _
  · show e (γ (t + 1)) = e (γ t); rw [h5]
  · exact fun s hs t ht h => h6 hs ht (e.injective h)
  · rw [show range (fun t => e (γ t)) = e '' range γ from range_comp e γ, h7]
    exact e.toHomeomorph.image_frontier _
  · rw [plen_isom]; exact h8
  · rw [plen_isom]; exact h9

/-- Change of parameter in the direction needed to transport a polygon. -/
lemma reparam {e γ : ℝ → ℂ} {b : ℝ → ℝ} (hb : Continuous b) (hm : StrictMono b) (hb1 : ∀ t, b (t + 1) = b t + 1)
    (h : (∀ t, e t = γ (b t)) ∨ ∀ t, e (-t) = γ (b t)) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ Function.Surjective τ ∧ Function.Injective τ ∧ (∀ s, e (τ s) = γ s) ∧
      (((∀ s, τ (s + 1) = τ s + 1) ∧ Monotone τ) ∨ ((∀ s, τ (s + 1) = τ s - 1) ∧ Antitone τ)) := by
  have hper : Function.Periodic (fun t => b t - t) 1 := fun t => by simp only; rw [hb1]; ring
  have hint : ∀ t, ∀ k : ℤ, b (t + k) = b t + k := fun t k => by
    have := per_int hper t k; linarith
  have hsurj : Function.Surjective b := by
    intro y
    have h1 : b ((⌊y - b 0⌋ : ℤ) : ℝ) ≤ y := by
      have := hint 0 ⌊y - b 0⌋; rw [zero_add] at this; rw [this]; linarith [Int.floor_le (y - b 0)]
    have h2 : y ≤ b (((⌊y - b 0⌋ + 1 : ℤ)) : ℝ) := by
      have := hint 0 (⌊y - b 0⌋ + 1); rw [zero_add] at this; rw [this]; push_cast; linarith [Int.lt_floor_add_one (y - b 0)]
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by push_cast; linarith : ((⌊y - b 0⌋ : ℤ) : ℝ) ≤ ((⌊y - b 0⌋ + 1 : ℤ) : ℝ))
      hb.continuousOn ⟨h1, h2⟩
    exact ⟨x, hx⟩
  let o := hm.orderIsoOfSurjective b hsurj
  have ho : ∀ s, b (o.symm s) = s := fun s => o.apply_symm_apply s
  have ho1 : ∀ s, o.symm (s + 1) = o.symm s + 1 := fun s => hm.injective (by rw [ho, hb1, ho])
  rcases h with h | h
  · exact ⟨o.symm, o.symm.continuous, o.symm.surjective, o.symm.injective, fun s => by rw [h, ho], Or.inl ⟨ho1, o.symm.monotone⟩⟩
  · refine ⟨fun s => -o.symm s, o.symm.continuous.neg, neg_surjective.comp o.symm.surjective,
      neg_injective.comp o.symm.injective, fun s => by rw [h, ho], Or.inr ⟨fun s => ?_, fun x y hxy => ?_⟩⟩
    · show -o.symm (s + 1) = -o.symm s - 1; rw [ho1]; ring
    · exact neg_le_neg (o.symm.monotone hxy)

lemma open_radius (Φ : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hS : Φ '' closedBall 0 1 ⊆ U) :
    ∃ R, 1 < R ∧ Φ '' closedBall 0 R ⊆ U := by
  obtain ⟨d, hd, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open (hU.preimage Φ.continuous)
    (image_subset_iff.mp hS)
  rw [cthickening_closedBall hd.le zero_le_one] at h
  exact ⟨d + 1, by linarith, image_subset_iff.mpr h⟩

lemma unbdd (Φ Ψ : ℂ ≃ₜ ℂ) {R : ℝ} (hR : 0 ≤ R) : ¬ Φ '' {z : ℂ | R < ‖z‖} ⊆ Ψ '' ball 0 1 := by
  intro h
  have hb : Bornology.IsBounded {z : ℂ | R < ‖z‖} := by
    refine ((((isCompact_closedBall (0 : ℂ) 1).image Ψ.continuous).image Φ.symm.continuous).isBounded).subset fun z hz => ?_
    exact ⟨Φ z, image_mono ball_subset_closedBall (h ⟨z, hz, rfl⟩), by simp⟩
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hn : ‖((|M| + R + 1 : ℝ) : ℂ)‖ = |M| + R + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := hM ((|M| + R + 1 : ℝ) : ℂ) (by show R < ‖_‖; rw [hn]; linarith [abs_nonneg M])
  rw [hn] at h1; linarith [le_abs_self M]

def RatSeg (F : Set ℂ) : Prop := ∃ (n : ℕ) (u v : Fin n → Fin 2 → ℚ),
  F = ⋃ i, segment ℝ (⟨(u i 0 : ℝ), (u i 1 : ℝ)⟩ : ℂ) ⟨(v i 0 : ℝ), (v i 1 : ℝ)⟩

/-- One outer polygon inside a given neighbourhood, close to the curve in parametrized form. -/
theorem one {S : Set ℂ} {γ : ℝ → ℂ} (h : JR S γ) {U : Set ℂ} (hU : IsOpen U) (hSU : S ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Q : Set ℂ) (δ : ℝ → ℂ), JR Q δ ∧ RatSeg (frontier Q) ∧ Q ⊆ U ∧ S ⊆ interior Q ∧
      (∀ t, dist (δ t) (γ t) ≤ ε) ∧ sSup (plen δ) ≤ sSup (plen γ) + ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨Φ, hΦ⟩ := loop_sch h4 h5 h6
  have hS : S = Φ '' closedBall 0 1 := region_eq Φ h1 h2 h3 (by rw [hΦ, h7])
  obtain ⟨G, P⟩ := exists_pkg Φ
  let e : ℝ → ℂ := fun t => Φ 0 + (G (ang t))⁻¹
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hs : ∀ t, ang t ∈ sphere (0 : ℂ) 1 := fun t => by simp [ang_norm]
  have hec : Continuous e := continuous_const.add
    (((hcl ▸ P.dc.2 : ContinuousOn G (closedBall 0 1)).comp_continuous ang_cont fun t => sphere_subset_closedBall (hs t)).inv₀
      fun t => P.ne _ (sphere_subset_closedBall (hs t)) (ang_ne t))
  have hep : Function.Periodic e 1 := fun t => by simp only [e]; rw [ang_per]
  have hei : InjOn e (Ico 0 1) := by
    intro s hs' t ht hst
    obtain ⟨m, hm⟩ := ang_inj (P.injs (hs s) (hs t) (inv_injective (add_left_cancel hst)))
    have a : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [hs'.1, ht.2])
    have b : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith [hs'.2, ht.1])
    have : m = 0 := by omega
    rw [hm, this]; simp
  have her : range e = range γ := by
    rw [← hΦ]
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      obtain ⟨x, hx, hxt⟩ := P.bdy _ (hs t)
      exact ⟨x, hx, hxt.symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hzx⟩ := P.surj x hx
      obtain ⟨t, rfl⟩ := ang_surj (mem_sphere_zero_iff_norm.mp hz)
      exact ⟨t, hzx⟩
  obtain ⟨b, hb, hbm, hb1, hbe⟩ := loop_param h4 h5 h6 hec hep hei her
  have hL : ∀ z : ℂ, ‖z‖ = 1 → ∀ n : ℕ, 0 < n →
      ∑ k : Fin n, ‖(G (z * ang (1 / n) ^ ((k : ℕ) + 1)))⁻¹ - (G (z * ang (1 / n) ^ (k : ℕ)))⁻¹‖ ≤ sSup (plen γ) := by
    intro z hz n hn
    have hn' : (0 : ℝ) < n := by positivity
    obtain ⟨t, rfl⟩ := ang_surj hz
    have hpt : ∀ k : ℕ, ang t * ang (1 / n) ^ k = ang (t + k / n) := fun k => by
      rw [ang_pow, ang, ang, ang, ← Complex.exp_add]; congr 1; push_cast; ring
    have hterm : ∑ k : Fin n, ‖(G (ang t * ang (1 / n) ^ ((k : ℕ) + 1)))⁻¹ - (G (ang t * ang (1 / n) ^ (k : ℕ)))⁻¹‖
        = ∑ k ∈ Finset.range n, dist (e (t + k / n)) (e (t + ((k + 1 : ℕ) : ℝ) / n)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => dist (e (t + k / n)) (e (t + ((k + 1 : ℕ) : ℝ) / n)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hpt, hpt, dist_comm, dist_eq_norm]; simp only [e]; congr 1; ring
    rw [hterm]
    rcases hbe with hbe | hbe
    · simp only [hbe]
      refine cyc_le h5 h8 h9.le (u := fun k => b (t + k / n)) (fun i j hij => hbm.monotone (by gcongr)) ?_
      rw [← hb1]; congr 1; push_cast; field_simp; ring
    · have hbe' : ∀ s, e s = γ (b (-s)) := fun s => by rw [← hbe, neg_neg]
      have h0 := cyc_le h5 h8 h9.le (u := fun k => b (-t - 1 + k / n)) (fun i j hij => hbm.monotone (by gcongr)) (n := n) (by
        rw [← hb1]; congr 1; push_cast; field_simp; ring)
      refine le_trans (le_of_eq ?_) h0
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hc : ((n - 1 - k : ℕ) : ℝ) = n - 1 - k := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [hbe', hbe', dist_comm]
      push_cast
      rw [hc]
      congr 3 <;> · field_simp; ring
  obtain ⟨R, hR, hRU⟩ := open_radius Φ hU (hS ▸ hSU)
  obtain ⟨n, v, hn, hrat, hper, hpc, hpi, hpe, hpR, hpS, hlen, hwind⟩ := step P h9 hL hR hε
  obtain ⟨τ, hτc, hτs, hτi, hτe, hτd⟩ := reparam hb hbm hb1 hbe
  let p := pl n v
  have hpp : Function.Periodic p 1 := pl_add_one hper
  let δ : ℝ → ℂ := fun s => p (τ s)
  have hδr : range δ = range p := hτs.range_comp p
  have hτint : ∀ t, ∀ k : ℤ, ∃ m : ℤ, τ t + k = τ (t + m) := by
    intro t k
    rcases hτd with ⟨hd, -⟩ | ⟨hd, -⟩
    · refine ⟨k, ?_⟩
      have := per_int (show Function.Periodic (fun t => τ t - t) 1 from fun t => by simp only; rw [hd]; ring) t k
      linarith
    · refine ⟨-k, ?_⟩
      have := per_int (show Function.Periodic (fun t => τ t + t) 1 from fun t => by simp only; rw [hd]; ring) t (-k)
      push_cast at this ⊢; linarith
  have hδp : Function.Periodic δ 1 := fun s => by
    simp only [δ]
    rcases hτd with ⟨hd, -⟩ | ⟨hd, -⟩
    · rw [hd, hpp]
    · rw [hd]; have := hpp (τ s - 1); rw [sub_add_cancel] at this; exact this.symm
  have hδi : InjOn δ (Ico 0 1) := by
    intro s hs' t ht hst
    obtain ⟨k, hk⟩ := inj_mod hpp hpi hst
    obtain ⟨m, hm⟩ := hτint t k
    have hst' := hτi (hk.trans hm)
    have a : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [hs'.1, ht.2])
    have b : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith [hs'.2, ht.1])
    have : m = 0 := by omega
    rw [hst', this]; simp
  have hδc : Continuous δ := hpc.comp hτc
  obtain ⟨Ψ, hΨ⟩ := loop_sch hδc hδp hδi
  obtain ⟨r1, r2, r3, r4⟩ := homeo_region Ψ
  have hpΨ : ∀ t, p t ∈ Ψ '' sphere 0 1 := fun t => by rw [hΨ, hδr]; exact mem_range_self t
  obtain ⟨Λ, hΛ1, hΛ2⟩ := pl_dom hn hper
  have hplen : ∀ l ∈ plen δ, l ≤ sSup (plen γ) + ε := by
    intro l hl
    rcases hτd with ⟨hd, hm⟩ | ⟨hd, hm⟩
    · have := plen_le (δ := δ) (Λ := fun s => Λ (τ s)) (fun s t hst => by
        rw [dist_comm, dist_eq_norm]; exact hΛ1 _ _ (hm hst)) l hl
      have h01 := hd 0
      rw [zero_add] at h01
      simp only [h01, hΛ2] at this; linarith
    · have := plen_le (δ := δ) (Λ := fun s => -Λ (τ s)) (fun s t hst => by
        rw [dist_eq_norm]; have := hΛ1 _ _ (hm hst); linarith) l hl
      have h01 := hd 0
      rw [zero_add] at h01
      have h02 := hΛ2 (τ 1)
      rw [h01, sub_add_cancel] at h02
      simp only [h01] at this; linarith
  have hbdd : BddAbove (plen δ) := ⟨_, hplen⟩
  have hpos : ∃ l ∈ plen δ, 0 < l := by
    refine ⟨_, ⟨2, ![0, 1 / 2, 1], ?_, rfl, rfl, rfl⟩, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
    · rw [Fin.sum_univ_two]
      have : 0 < dist (δ 0) (δ (1 / 2)) := dist_pos.mpr fun hh => by
        have := hδi (by simp) (by constructor <;> norm_num) hh; norm_num at this
      have h3 := dist_nonneg (x := δ (1 / 2)) (y := δ 1)
      simpa using add_pos_of_pos_of_nonneg this h3
  refine ⟨Ψ '' closedBall 0 1, δ, ⟨r1, ?_, ?_, hδc, hδp, hδi, ?_, hbdd, ?_⟩, ?_, ?_, ?_, fun t => ?_, ?_⟩
  · rw [r2]; exact ⟨Ψ 0, 0, mem_ball_self one_pos, rfl⟩
  · rw [r2, r4]
  · rw [r3, hΨ]
  · obtain ⟨l, hl, hl0⟩ := hpos; exact hl0.trans_le (le_csSup hbdd hl)
  · choose qa qb hq using hrat
    refine ⟨n, fun i => ![qa ((i : ℕ) : ℤ), qb ((i : ℕ) : ℤ)], fun i => ![qa (((i : ℕ) : ℤ) + 1), qb (((i : ℕ) : ℤ) + 1)], ?_⟩
    rw [r3, hΨ, hδr, show range p = _ from pl_range hn hper]
    refine iUnion_congr fun i => ?_
    rw [hq ((i : ℕ) : ℤ), hq (((i : ℕ) : ℤ) + 1)]; rfl
  · -- the polygon region stays in the neighbourhood
    have hside := one_side Ψ ((ext_preconn (by linarith : (0 : ℝ) ≤ R)).image Φ Φ.continuous.continuousOn) (by
      rintro _ ⟨z, hz, rfl⟩ hz'
      rw [hΨ, hδr] at hz'
      obtain ⟨t, ht⟩ := hz'
      obtain ⟨y, hy, hyt⟩ := hpR t
      have : y = z := Φ.injective (hyt.trans ht)
      rw [this, mem_ball_zero_iff] at hy
      exact absurd hy (not_lt.mpr (le_of_lt hz)))
    have hout := hside.resolve_left (unbdd Φ Ψ (by linarith))
    intro x hx
    apply hRU
    by_contra hx'
    have hx2 : x ∈ Φ '' {z : ℂ | R < ‖z‖} := by
      refine ⟨Φ.symm x, ?_, by simp⟩
      by_contra h'
      exact hx' ⟨Φ.symm x, by simpa using h', by simp⟩
    obtain ⟨y, hy, hyx⟩ := hout hx2
    obtain ⟨y', hy', hyx'⟩ := hx
    have : y = y' := Ψ.injective (hyx.trans hyx'.symm)
    rw [← this, mem_closedBall_zero_iff] at hy'
    exact absurd hy' (not_le.mpr hy)
  · -- the region is enclosed, by the winding obstruction
    rw [r2, hS]
    refine (one_side Ψ ((convex_closedBall (0 : ℂ) 1).isPreconnected.image Φ Φ.continuous.continuousOn) ?_).resolve_right ?_
    · intro x hx hx'
      rw [hΨ, hδr] at hx'
      obtain ⟨t, rfl⟩ := hx'
      exact hpS t hx
    · intro hout
      apply hwind
      obtain ⟨y, hy, hyx⟩ := hout ⟨0, by simp, rfl⟩
      have hy1 : 1 < ‖y‖ := hy
      have hsc : IsSimplyConnected (ball (0 : ℂ) ‖y‖) := by
        have : ContractibleSpace (ball (0 : ℂ) ‖y‖) :=
          (convex_ball (0 : ℂ) ‖y‖).contractibleSpace ⟨0, mem_ball_self (by linarith)⟩
        exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) ‖y‖))
      obtain ⟨ℓ, hℓ, hℓe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball (g := fun z => Ψ z - Φ 0)
        (by fun_prop) (by
          rintro ⟨z, hz, hz0⟩
          have : z = y := Ψ.injective (by rw [hyx]; exact sub_eq_zero.mp hz0)
          rw [this, mem_ball_zero_iff] at hz; exact lt_irrefl _ hz)
      have hmem : ∀ t, Ψ.symm (p t) ∈ ball (0 : ℂ) ‖y‖ := fun t => by
        obtain ⟨z, hz, hzt⟩ := hpΨ t
        rw [← hzt, Ψ.symm_apply_apply, mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hy1
      refine ⟨fun t => ℓ (Ψ.symm (p t)), hℓ.comp_continuous (Ψ.symm.continuous.comp hpc) hmem,
        fun t => by simp only; rw [hpp], fun t => ?_⟩
      have := hℓe (hmem t)
      simpa using this
  · rw [dist_eq_norm, ← hτe]; exact hpe (τ t)
  · obtain ⟨l, hl, -⟩ := hpos
    exact csSup_le ⟨l, hl⟩ hplen

/-- Nested rational outer polygons with converging perimeters, in the complex plane. -/
theorem outer {S : Set ℂ} {γ : ℝ → ℂ} (h : JR S γ) : ∃ (P : ℕ → Set ℂ) (δ : ℕ → ℝ → ℂ),
    (∀ k, JR (P k) (δ k) ∧ RatSeg (frontier (P k))) ∧ Antitone P ∧ (⋂ k, P k) = S ∧
    Tendsto (fun k => sSup (plen (δ k))) atTop (𝓝 (sSup (plen γ))) := by
  let good : ℕ → Set ℂ × (ℝ → ℂ) → Prop := fun k q => JR q.1 q.2 ∧ RatSeg (frontier q.1) ∧
    q.1 ⊆ thickening (1 / ((k : ℝ) + 1)) S ∧ S ⊆ interior q.1 ∧ (∀ t, dist (q.2 t) (γ t) ≤ 1 / ((k : ℝ) + 1)) ∧
    sSup (plen q.2) ≤ sSup (plen γ) + 1 / ((k : ℝ) + 1)
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have next : ∀ (k : ℕ) (W : Set ℂ), IsOpen W → S ⊆ W → ∃ q, good k q ∧ q.1 ⊆ W := by
    intro k W hW hSW
    obtain ⟨Q, δ, a, b, c, d, e, f⟩ := one h (hW.inter (isOpen_thickening (δ := 1 / ((k : ℝ) + 1)) (E := S)))
      (subset_inter hSW (self_subset_thickening (hpos k) S)) (hpos k)
    exact ⟨(Q, δ), ⟨a, b, c.trans inter_subset_right, d, e, f⟩, c.trans inter_subset_left⟩
  choose! f hf using next
  let s : ℕ → Set ℂ × (ℝ → ℂ) := fun k => Nat.rec (f 0 univ) (fun k q => f (k + 1) (interior q.1)) k
  have hs : ∀ k, s (k + 1) = f (k + 1) (interior (s k).1) := fun k => rfl
  have hg : ∀ k, good k (s k) := by
    intro k
    induction k with
    | zero => exact (hf 0 univ isOpen_univ (subset_univ _)).1
    | succ k ih => rw [hs]; exact (hf _ _ isOpen_interior ih.2.2.2.1).1
  refine ⟨fun k => (s k).1, fun k => (s k).2, fun k => ⟨(hg k).1, (hg k).2.1⟩, ?_, ?_, ?_⟩
  · refine antitone_nat_of_succ_le fun k => ?_
    rw [hs]; exact ((hf _ _ isOpen_interior (hg k).2.2.2.1).2).trans interior_subset
  · apply Subset.antisymm
    · intro x hx
      rw [← h.1.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp ((hg k).2.2.1 (mem_iInter.mp hx k))
      exact ⟨y, hy, hxy.trans hk⟩
    · exact subset_iInter fun k => (hg k).2.2.2.1.trans interior_subset
  · have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hne : (plen γ).Nonempty := by
      by_contra hc
      rw [not_nonempty_iff_eq_empty] at hc
      have := h.2.2.2.2.2.2.2.2
      rw [hc, Real.sSup_empty] at this; exact lt_irrefl _ this
    obtain ⟨_, ⟨n, t, t1, t2, t3, rfl⟩, hl⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup (plen γ)) (half_pos hε))
    have hlim2 : Tendsto (fun k : ℕ => (2 * n + 1) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by simpa using hlim.const_mul (2 * n + 1 : ℝ)
    obtain ⟨N, hN⟩ := (hlim2.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
    refine ⟨N, fun k hk => ?_⟩
    have hNk := hN k hk
    have hp := hpos k
    have hup := (hg k).2.2.2.2.2
    have hclose := (hg k).2.2.2.2.1
    have hlow : ∑ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ)) - 2 * n * (1 / ((k : ℝ) + 1)) ≤ sSup (plen (s k).2) := by
      refine le_trans ?_ (le_csSup (hg k).1.2.2.2.2.2.2.2.1 ⟨n, t, t1, t2, t3, rfl⟩)
      have : ∑ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ)) ≤
          ∑ i : Fin n, (dist ((s k).2 (t i.castSucc)) ((s k).2 (t i.succ)) + 2 * (1 / ((k : ℝ) + 1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have a := dist_triangle4 (γ (t i.castSucc)) ((s k).2 (t i.castSucc)) ((s k).2 (t i.succ)) (γ (t i.succ))
        rw [dist_comm (γ (t i.castSucc)) ((s k).2 (t i.castSucc))] at a
        linarith [hclose (t i.castSucc), hclose (t i.succ)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hn0 : (0 : ℝ) ≤ 2 * n * (1 / ((k : ℝ) + 1)) := by positivity
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith

end Outer
end

section
/-! ## Transfer to the statement -/
open Set Metric Filter Topology OMA.S_mo_261700
namespace Outer

/-- The isometry `ℂ ≃ Plane` in real coordinates. -/
noncomputable def toPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

lemma toPlane_mk (a b : ℝ) : toPlane ⟨a, b⟩ = WithLp.toLp 2 ![a, b] := by
  ext i; fin_cases i <;> simp [toPlane, Complex.orthonormalBasisOneI]

theorem plane_outer {S : Set Plane} {γ : Loop} (hS : IsJordanRegion S γ) :
    ∃ (P : ℕ → Set Plane) (δ : ℕ → Loop),
      (∀ k, IsJordanRegion (P k) (δ k) ∧ (∃ (n : ℕ) (u v : Fin n → Fin 2 → ℚ),
        frontier (P k) = ⋃ i, segment ℝ
          (WithLp.toLp 2 fun j => (u i j : ℝ)) (WithLp.toLp 2 fun j => (v i j : ℝ)))) ∧
      Antitone P ∧ (⋂ k, P k) = S ∧
      Tendsto (fun k => perimeter (δ k)) atTop (𝓝 (perimeter γ)) := by
  let e : ℂ ≃ᵢ Plane := toPlane.toIsometryEquiv
  have h0 : JR S γ := hS
  obtain ⟨P, δ, h1, h2, h3, h4⟩ := outer (h0.map e.symm)
  rw [plen_isom] at h4
  refine ⟨fun k => e '' P k, fun k t => e (δ k t), fun k => ⟨(h1 k).1.map e, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨n, u, v, huv⟩ := (h1 k).2
    refine ⟨n, u, v, ?_⟩
    have hf : frontier (e '' P k) = e '' frontier (P k) := (e.toHomeomorph.image_frontier _).symm
    rw [hf, huv, image_iUnion]
    refine iUnion_congr fun i => ?_
    have hv : ∀ w : Fin 2 → ℚ, e ⟨(w 0 : ℝ), (w 1 : ℝ)⟩ = WithLp.toLp 2 fun j => (w j : ℝ) := by
      intro w
      refine (toPlane_mk _ _).trans ?_
      congr 1; ext j; fin_cases j <;> rfl
    rw [← hv, ← hv]
    exact image_segment ℝ toPlane.toLinearEquiv.toLinearMap.toAffineMap _ _
  · exact fun i j hij => image_mono (h2 hij)
  · rw [← image_iInter e.bijective, h3]
    ext x; simp
  · have : ∀ k, perimeter (fun t => e (δ k t)) = sSup (plen (δ k)) := fun k => by
      show sSup (plen fun t => e (δ k t)) = _; rw [plen_isom]
    simp only [this]; exact h4

end Outer
end

/-- Nested rational outer polygons with converging perimeters. -/
theorem OMA.solution : OMA.R_mo_261700_R1_H2_R1.H2 :=
  fun _ _ hS => Outer.plane_outer hS
