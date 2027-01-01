import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3. Credit: @drdedge.
/-!
# Projective graph of an affine-smooth resolution

Build a complex chart of the normalized affine scheme at each complex
point, first localizing the coordinate algebra at a single element and
then applying the complex implicit function theorem to a standard smooth
presentation. Reading actual coordinates back from a projector recovers
the inverse. The derivative of that inverse forces injectivity.

The image of the marked set under the section lies in one component,
which is relatively open by the chart description. The smooth Chow
theorem applies to that compact component and to the Segre graph over it.
Passing to the graph preserves the local analytic sections and gives the
required coordinate rows.

The Chow and graph arguments below adapt OMA proofs as credited in place.
The affine patch argument adapts parts of six Apache-2.0 OpenAI Math files
to the OMA chart definition. In lean/OAI/AlgebraicGeometry these are
Foundations/Scheme/{StandardSmoothJacobian,PresentationDimension,
LocalizationComplexPoints} and ComplexPoints/Analytic/{PolynomialImplicit,
PolynomialDerivative,JacobianRegularity}. Sources are pinned below.
-/
-- Adapted from @drdedge's OMA projective graph and marked spread proofs. Apache-2.0. Sources below.

/-!
# Smooth Chow theorem in projector coordinates

A compact connected complex submanifold of projective space is a common zero
set of homogeneous polynomials. The hypothesis CompactCharted uses only
compactness, connectedness and charts with holomorphic lifts.

Sampling bounds polynomial growth on the punctured cone. To exclude an
outside lift z, choose a linear projection L to dimension a+1 with no
projective base point, transverse over L z. A linear form θ separates z
from that finite fibre. On the open set of regular values form the product
of u − θ(x) over all sheets x. This continuous algebraic function has a
rational presentation with denominator nonzero at (θ z,L z). Pulling back
the numerator separates z from the cone. One homogeneous component suffices.

Theorem GenericFiber.smooth_chow proves algebraicity.
Projective definitions by @Hennyrick from the public Hodge statement.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/statements/wp-hodge-conjecture.lean
-/

namespace OMA.S_wp_hodge_conjecture

open MeasureTheory
open scoped BigOperators

/-- A chart is a complex immersion inducing a homeomorphism onto an open subset of X.
The inverse only needs to be continuous on that subset. Local lifts of genuine charts
exist by normalising one nonzero homogeneous coordinate. The rank and topology
conditions preclude singular or multiply covered parametrisations. -/
def CompactCharted (n d : ℕ) (X : Set (HSpace n)) : Prop :=
  IsCompact X ∧ IsConnected X ∧ ∀ x ∈ X,
    ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d),
      HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

end OMA.S_wp_hodge_conjecture

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ProjectiveGraph

/-- A finite family of normalized holomorphic Segre representatives.
The smaller closed balls cover the graph up to nonzero scaling. -/
def H2 : Prop :=
  ∀ (m n a : ℕ) (X : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
  CompactCharted m a X →
  let V := EuclideanSpace ℂ (Fin (m+1) × Fin (n+1))
  let C := {v : EuclideanSpace ℂ (Fin (m+1) × Fin (n+1)) | ∃ x ∈ X,
    ∃ (z : Fin (m+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
      projPt z = x ∧ projPt w = F x ∧ ∀ i, v i = z i.1 * w i.2}
  (∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
    ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y))) →
  (∀ x ∈ X, ∃ w, w ≠ 0 ∧ projPt w = F x) ∧
  ∃ (r : ℕ) (g : Fin r → (Fin a → ℂ) → V),
    (∀ i, DifferentiableOn ℂ (g i) (ball 0 2)) ∧
    (∀ i, ∀ x ∈ ball (0 : Fin a → ℂ) 2, g i x ∈ C ∧ 1 ≤ ‖g i x‖ ∧ ‖g i x‖ ≤ 2) ∧
    (∀ v ∈ C, ∃ i, ∃ x ∈ closedBall (0 : Fin a → ℂ) 1, ∃ c : ℂ, c ≠ 0 ∧ v = c • g i x)

/-- An analytic family of representatives in a normalized annulus
has finite samples detecting every homogeneous form of degree 2k².
The samples may depend on k but do not depend on the form. -/
def H3 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (C : Set V)
    (a r : ℕ) (g : Fin r → (Fin a → ℂ) → V),
    (∀ i, DifferentiableOn ℂ (g i) (ball 0 2)) →
    (∀ i, ∀ x ∈ ball (0 : Fin a → ℂ) 2, g i x ∈ C ∧ 1 ≤ ‖g i x‖ ∧ ‖g i x‖ ≤ 2) →
    (∀ v ∈ C, ∃ i, ∃ x ∈ closedBall (0 : Fin a → ℂ) 1, ∃ c : ℂ, c ≠ 0 ∧ v = c • g i x) →
    ∃ B : ℕ, ∀ k : ℕ, 0 < k → ∃ S : Finset V, ↑S ⊆ C ∧ S.card ≤ B * k^(2*a) ∧
      ∀ p : V → ℂ, Differentiable ℂ p → (∀ (c : ℂ) v, p (c • v) = c^(2*(k*k)) * p v) →
      (∀ v ∈ S, p v = 0) → ∀ v ∈ C, p v = 0

/-- Count homogeneous monomials at one sufficiently large degree.
The conclusion is polynomial dependence of every list of a+2 linear
coordinates on the affine cone. -/
def H4 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (C : Set V) (a : ℕ),
    (∃ B : ℕ, ∀ k : ℕ, 0 < k → ∃ S : Finset V, ↑S ⊆ C ∧ S.card ≤ B * k^(2*a) ∧
      ∀ p : V → ℂ, Differentiable ℂ p → (∀ (c : ℂ) v, p (c • v) = c^(2*(k*k)) * p v) →
      (∀ v ∈ S, p v = 0) → ∀ v ∈ C, p v = 0) →
    ∀ L : Fin (a+2) → V →L[ℂ] ℂ, ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧
      ∀ v ∈ C, MvPolynomial.eval (fun i => L i v) P = 0


end ProjectiveGraph
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2. Credit: @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1532
-- Compactness and scaling proof from @chrisneeley.
/-!
# Finite normalized charts for a projective graph

In each chart normalize the target by a fixed coordinate. This lets
us differentiate the same lift at every point even when the witnesses
vary with the point. Form the tensor product and rescale by constants
in the domain and image. Compactness gives a finite subcover.
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GraphAtlas

variable {m n a d : ℕ}
-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring


noncomputable def coord (k : Fin (n+1)) (x : HSpace n) (i : Fin (n+1)) : ℂ :=
  x (i,k) / x (k,k)

lemma diagonal {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt z (k,k) ≠ 0 := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  exact div_ne_zero (mul_ne_zero hk (star_ne_zero.mpr hk)) (normSum_ne_zero' nz)

lemma normalize {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    coord k (projPt z) = (z k)⁻¹ • z := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  have nd := normSum_ne_zero' nz
  have ns := star_ne_zero.mpr hk
  funext i
  change (z i * star (z k) / _) / (z k * star (z k) / _) = (z k)⁻¹ * z i
  field_simp

lemma normalize_point {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt (coord k (projPt z)) = projPt z := by
  rw [normalize hk,projPt_smul _ (inv_ne_zero hk)]

lemma nonzero_at {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (h : projPt z (k,k) ≠ 0) :
    z k ≠ 0 := by
  intro e
  apply h
  simp [projPt,e]

-- Real differentiability uses the coordinate calculation in
-- RouteEight.TaylorRead.projective_analytic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339
lemma projector_diff {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (normSum_ne_zero' nz))

lemma coord_diff {k : Fin (n+1)} {x : HSpace n} (nk : x (k,k) ≠ 0) :
    DifferentiableAt ℝ (coord k) x := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : HSpace n => a (j,k)) x :=
    (ContinuousLinearMap.proj (R:=ℝ)
      (φ:=fun _ : Fin (n+1) × Fin (n+1) => ℂ) (j,k)).differentiableAt
  simp only [coord,div_eq_mul_inv]
  exact (e i).mul ((e k).inv nk)

lemma chart_coord {k : Fin (n+1)} {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (hk : g x k ≠ 0) :
    DifferentiableAt ℂ (coord k ∘ (projPt ∘ g)) x := by
  have e : DifferentiableAt ℂ (fun t => g t k) x := (differentiableAt_pi.mp hg) k
  refine (e.inv hk |>.smul hg).congr_of_eventuallyEq ?_
  filter_upwards [e.continuousAt.eventually_ne hk] with y hy
  exact normalize hy

lemma chart_proj {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (nz : g x ≠ 0) :
    DifferentiableAt ℝ (projPt ∘ g) x :=
  (projector_diff nz).comp x (hg.restrictScalars ℝ)


/-- All nonzero representatives in the same projector fibre are proportional. -/
lemma proportional {z w : Fin (n+1) → ℂ} (_hz : z ≠ 0) (hw : w ≠ 0)
    (eq : projPt z = projPt w) : ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have nk : z k ≠ 0 := nonzero_at (eq.symm ▸ diagonal hk)
  have e := congrArg (coord k) eq
  rw [normalize nk,normalize hk] at e
  exact ⟨z k * (w k)⁻¹,mul_ne_zero nk (inv_ne_zero hk),by
    rw [mul_smul,← e,smul_inv_smul₀ nk]⟩

abbrev Ambient (m n : ℕ) := EuclideanSpace ℂ (Fin (m+1) × Fin (n+1))

def fibre (F : C(HSpace m,HSpace n)) (x : HSpace m) (v : Ambient m n) : Prop :=
  ∃ (z : Fin (m+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
    projPt z = x ∧ projPt w = F x ∧ ∀ i, v i = z i.1 * w i.2

variable {F : C(HSpace m,HSpace n)} {X : Set (HSpace m)}

lemma fibre_ne {x : HSpace m} {v : Ambient m n} (h : fibre F x v) : v ≠ 0 := by
  obtain ⟨z,w,nz,nw,_,_,e⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  intro zero
  have t := e (i,j)
  rw [zero] at t
  exact mul_ne_zero hi hj t.symm

lemma fibre_scale {x : HSpace m} {v : Ambient m n} (h : fibre F x v)
    {c : ℂ} (nc : c ≠ 0) : fibre F x (c • v) := by
  obtain ⟨z,w,nz,nw,ez,ew,e⟩ := h
  refine ⟨c • z,w,smul_ne_zero nc nz,nw,(projPt_smul z nc).trans ez,ew,fun i => ?_⟩
  change c * v i = c * z i.1 * w i.2
  rw [e,mul_assoc]

lemma fibre_eq {x : HSpace m} {v u : Ambient m n} (h : fibre F x v)
    (h' : fibre F x u) : ∃ c : ℂ, c ≠ 0 ∧ v = c • u := by
  obtain ⟨z,w,nz,nw,ez,ew,e⟩ := h
  obtain ⟨z',w',nz',nw',ez',ew',e'⟩ := h'
  obtain ⟨c,nc,rfl⟩ := proportional nz nz' (ez.trans ez'.symm)
  obtain ⟨d,nd,rfl⟩ := proportional nw nw' (ew.trans ew'.symm)
  refine ⟨c*d,mul_ne_zero nc nd,PiLp.ext fun i => ?_⟩
  change v i = c*d*u i
  rw [e,e']
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

lemma local_lifts {W : Set (HChartSpace a)} {g : HChartSpace a → Fin (m+1) → ℂ}
    (hg : HolLiftInto X W g)
    (lift : ∀ x ∈ W, ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)))
    {x : HChartSpace a} (hx : x ∈ W) :
    ∃ B : HChartSpace a → Ambient m n, ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ B y ∧ projPt (g y) ∈ X ∧ fibre F (projPt (g y)) (B y) := by
  obtain ⟨f,_,law⟩ := lift x hx
  obtain ⟨nz,eq⟩ := law.self_of_nhds
  obtain ⟨k,hk⟩ : ∃ k, f x k ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  let A := F ∘ (projPt ∘ g)
  let R := coord k ∘ A
  let T := fun y (i : Fin (m+1) × Fin (n+1)) => g y i.1 * R y i.2
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (m+1) × Fin (n+1) => ℂ)).symm
  have ca : ContinuousAt A x := F.continuous.continuousAt.comp
    (chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hx)) (hg.2.2 x hx).1).continuousAt
  have nk : A x (k,k) ≠ 0 := by
    rw [show A x = projPt (f x) from eq.symm]
    exact diagonal hk
  have ck : ContinuousAt (fun y => A y (k,k)) x := (continuous_apply _).continuousAt.comp ca
  refine ⟨L ∘ T,?_⟩
  filter_upwards [ck.eventually_ne nk,hg.1.mem_nhds hx] with y ny hy
  obtain ⟨b,db,lb⟩ := lift y hy
  obtain ⟨nb,eb⟩ := lb.self_of_nhds
  have e : A y = projPt (b y) := eb.symm
  rw [e] at ny
  have h := nonzero_at ny
  have dr : DifferentiableAt ℂ R y := by
    refine (chart_coord db h).congr_of_eventuallyEq ?_
    exact lb.mono fun t ht => congrArg (coord k) ht.2.symm
  have dt : DifferentiableAt ℂ T y := differentiableAt_pi.mpr fun i =>
    (differentiableAt_pi.mp (hg.2.1.differentiableAt (hg.1.mem_nhds hy)) i.1).mul
      (differentiableAt_pi.mp dr i.2)
  refine ⟨L.differentiableAt.comp y dt,(hg.2.2 y hy).2,g y,R y,(hg.2.2 y hy).1,?_,rfl,?_,fun _ => rfl⟩
  · change coord k (A y) ≠ 0
    rw [e,normalize h]
    exact smul_ne_zero (inv_ne_zero h) nb
  · change projPt (coord k (A y)) = A y
    rw [e,normalize_point h]

/-- Center a lift at the chart point and rescale both source and image
so that all charts have the same radii and norm bounds. -/
lemma shrink {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {B : E → V} {x : E} (nz : 0 < ‖B x‖)
    {Q : E → V → Prop}
    (near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ B y ∧ Q y (B y))
    (scale : ∀ y v, Q y v → ∀ c : ℂ, c ≠ 0 → Q y (c • v)) :
    ∃ H : E → V, DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : E) 2, (∃ y, Q y (H t)) ∧ 1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 x, ∃ t ∈ closedBall (0 : E) 1, Q y (H t) := by
  let c := Complex.ofReal (3 / (2 * ‖B x‖))
  have cn : ‖c‖ = 3 / (2 * ‖B x‖) := Complex.norm_of_nonneg (by positivity)
  have nc : c ≠ 0 := norm_pos_iff.mp (by rw [cn]; positivity)
  let G := fun y => c • B y
  have gx : ‖G x‖ = 3/2 := by
    rw [show G x = c • B x from rfl,norm_smul,cn]
    field_simp
  have cg : ContinuousAt (fun y => ‖G y‖) x :=
    (continuousAt_const.smul near.self_of_nhds.1.continuousAt).norm
  have bounds := cg.preimage_mem_nhds (Ioo_mem_nhds
    (show 1 < ‖G x‖ by rw [gx];norm_num) (show ‖G x‖ < 2 by rw [gx];norm_num))
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem near bounds)
  let b := Complex.ofReal (r/2)
  have bn : ‖b‖ = r/2 := Complex.norm_of_nonneg (by positivity)
  have nb : b ≠ 0 := norm_pos_iff.mp (by rw [bn]; positivity)
  let h := fun t : E => x + b • t
  have hb (t : E) (ht : t ∈ ball 0 2) : h t ∈ ball x r := by
    rw [mem_ball,dist_eq_norm,show h t = x + b • t from rfl,add_sub_cancel_left,norm_smul,bn]
    rw [mem_ball,dist_zero_right] at ht
    nlinarith
  refine ⟨G ∘ h,?_,?_,?_⟩
  · intro t ht
    have d : DifferentiableAt ℂ h t := differentiableAt_const _ |>.add
      (differentiableAt_const _ |>.smul differentiableAt_id)
    have db : DifferentiableAt ℂ B (h t) := (sub (hb t ht)).1.1
    exact ((differentiableAt_const c |>.smul db).comp t d).differentiableWithinAt
  · intro t ht
    obtain ⟨⟨_,fy⟩,lo,hi⟩ := sub (hb t ht)
    exact ⟨⟨_,scale _ _ fy _ nc⟩,lo.le,hi.le⟩
  · let u := fun y => b⁻¹ • (y-x)
    have cu : ContinuousAt u x := continuousAt_const.smul (continuousAt_id.sub continuousAt_const)
    have ux : u x = 0 := by simp [u]
    have nu : ∀ᶠ y in 𝓝 x, u y ∈ closedBall 0 1 := cu.preimage_mem_nhds
      (ux.symm ▸ closedBall_mem_nhds (0 : E) one_pos)
    filter_upwards [near,nu] with y hy hyu
    refine ⟨u y,hyu,?_⟩
    have he : h (u y) = y := by
      unfold u h
      rw [smul_inv_smul₀ nb,add_sub_cancel]
    rw [Function.comp_apply,he]
    exact scale _ _ hy.2 _ nc

/-- Center a lift at the chart point and rescale both source and image
so that all charts have the same radii and norm bounds. -/
lemma uniform_lift {g : HChartSpace a → Fin (m+1) → ℂ}
    {B : HChartSpace a → Ambient m n} {x : HChartSpace a}
    (near : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ B y ∧ projPt (g y) ∈ X ∧ fibre F (projPt (g y)) (B y)) :
    ∃ H : HChartSpace a → Ambient m n,
      DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : HChartSpace a) 2, (∃ z ∈ X, fibre F z (H t)) ∧
        1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 x, ∃ t ∈ closedBall (0 : HChartSpace a) 1, fibre F (projPt (g y)) (H t) := by
  have nz : 0 < ‖B x‖ := norm_pos_iff.mpr (fibre_ne near.self_of_nhds.2.2)
  obtain ⟨H,dH,hH,cover⟩ := shrink (B := B) (x := x) nz
    (Q := fun y v => projPt (g y) ∈ X ∧ fibre F (projPt (g y)) v)
    near (fun _ _ h _ nc => ⟨h.1,fibre_scale h.2 nc⟩)
  refine ⟨H,dH,?_,?_⟩
  · intro t ht
    obtain ⟨⟨y,hy,fy⟩,bd⟩ := hH t ht
    exact ⟨⟨_,hy,fy⟩,bd⟩
  · filter_upwards [cover] with y hy
    obtain ⟨t,ht,_,ft⟩ := hy
    exact ⟨t,ht,ft⟩

lemma local_chart (sx : CompactCharted m a X)
    (lift : ∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
      ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
        ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)))
    {z : HSpace m} (hz : z ∈ X) :
    ∃ H : HChartSpace a → Ambient m n,
      DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : HChartSpace a) 2, (∃ z ∈ X, fibre F z (H t)) ∧
        1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 z, y ∈ X → ∃ t ∈ closedBall (0 : HChartSpace a) 1, fibre F y (H t) := by
  obtain ⟨W,V,g,h,hg,op,hv,im,inv,e,_⟩ := sx.2.2 z hz
  have hw : h z ∈ W := by
    obtain ⟨x,hx,rfl⟩ := (show z ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨hz,hv⟩)
    rwa [e x hx]
  obtain ⟨B,near⟩ := local_lifts hg (lift W g hg) hw
  obtain ⟨H,dH,bH,rep⟩ := uniform_lift near
  have ret := eventually_nhdsWithin_iff.mp ((inv z ⟨hz,hv⟩).tendsto.eventually rep)
  refine ⟨H,dH,bH,?_⟩
  filter_upwards [ret,op.mem_nhds hv] with y hy vy xy
  obtain ⟨t,ht,fy⟩ := hy ⟨xy,vy⟩
  refine ⟨t,ht,?_⟩
  obtain ⟨u,hu,eu⟩ := (show y ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨xy,vy⟩)
  rw [← eu,e u hu] at fy
  rwa [← eu]

end GraphAtlas
open GraphAtlas

theorem chartCover : ProjectiveGraph.H2 := by
  classical
  intro m n a X F sx V C lift
  have atlas := fun z : X => local_chart sx lift z.property
  choose H dH bH near using atlas
  choose U law op mem using fun z => _root_.eventually_nhds_iff.mp (near z)
  have covers : X ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem ⟨z,hz⟩⟩
  obtain ⟨S,cover⟩ := sx.1.elim_finite_subcover U op covers
  let e := Fintype.equivFin S
  refine ⟨?_,Fintype.card S,fun i => H (e.symm i).val,fun i => dH _,fun i => bH _,?_⟩
  · intro x hx
    obtain ⟨t,_,_,w,_,nw,_,ew,_⟩ := law ⟨x,hx⟩ x (mem ⟨x,hx⟩) hx
    exact ⟨w,nw,ew⟩
  · rintro v ⟨x,hx,hv⟩
    obtain ⟨z,hz,uz⟩ := mem_iUnion₂.mp (cover hx)
    obtain ⟨t,ht,h⟩ := law z x uz hx
    refine ⟨e ⟨z,hz⟩,t,ht,?_⟩
    dsimp only
    rw [e.symm_apply_apply]
    exact fibre_eq hv h
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3. Credit: @drdedge.
/-!
# Sampling forms on an analytic cone

A form of degree 2k² is determined on the cone by O(k^(2a)) values,
where a is the complex chart dimension. At a maximum of its weighted
norm, multiply by the exponential of a complex linear functional to
cancel first order norm growth. On a ball of radius 1/(4k), the
remaining growth is bounded by a constant. Schwarz then excludes a
zero at distance at most 1/(32k) unless the maximum vanishes. A single
grid therefore works simultaneously for all the forms.
-/
open Filter Topology Set Metric
open scoped InnerProductSpace

namespace Sampling

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def tilt (k : ℕ) (v w : V) : ℂ :=
  Complex.exp (Complex.ofReal (-(↑(k*k) : ℝ) * 2 / ‖v‖^2) * innerSL ℂ v (w-v))

@[simp] lemma tilt_self (k : ℕ) (v : V) : tilt k v v = 1 := by
  simp [tilt]

/-- Holomorphic compensation cancels first order growth of the norm
at a peak. The cost on a ball of radius 1/k is bounded independently
of the degree 2k². -/
lemma tilt_cost {k : ℕ} (hk : 0 < k) {v w : V} (hv : 1 ≤ ‖v‖) (dw : ‖w-v‖ ≤ 1/(k:ℝ)) :
    ‖w‖^(2*(k*k)) * ‖tilt k v w‖ ≤ ‖v‖^(2*(k*k)) * 3 := by
  let A := 2 * (innerSL ℂ v (w-v)).re / ‖v‖^2
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hv' : 0 < ‖v‖ := by linarith
  have eq : ‖w‖^2 = ‖v‖^2 + 2 * (innerSL ℂ v (w-v)).re + ‖w-v‖^2 := by
    have e := norm_add_sq (𝕜 := ℂ) v (w-v)
    rw [add_sub_cancel] at e
    exact e
  have bd : ‖w-v‖^2 ≤ ‖v‖^2 * (1/((k*k:ℕ):ℝ)) := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) dw 2)
    rw [div_pow,one_pow,Nat.cast_mul,← pow_two]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hv)
  have key : ‖w‖^2 ≤ ‖v‖^2 * Real.exp (A + 1/((k*k:ℕ):ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg ‖v‖))
    have e : ‖v‖^2 * A = 2 * (innerSL ℂ v (w-v)).re := by
      unfold A
      field_simp
    rw [mul_add,mul_add,e,mul_one,eq]
    linarith
  have htilt : ‖tilt k v w‖ = Real.exp (-(↑(k*k) : ℝ) * A) := by
    rw [tilt,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    unfold A
    congr 1
    ring
  rw [pow_mul ‖w‖ 2 (k*k),pow_mul ‖v‖ 2 (k*k),htilt]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) key (k*k)) (Real.exp_pos _).le)
  rw [mul_pow,mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have nz : ((k*k:ℕ):ℝ) ≠ 0 := by positivity
  rw [show ((k*k:ℕ):ℝ) * (A + 1/((k*k:ℕ):ℝ)) + -((k*k:ℕ):ℝ) * A = 1 by field_simp; ring]
  linarith [Real.exp_one_lt_d9]

lemma peak {k : ℕ} (hk : 0 < k) {g : E → V}
    (dg : DifferentiableOn ℂ g (ball 0 2)) (hg : ∀ y ∈ ball (0:E) 2, 1 ≤ ‖g y‖ ∧ ‖g y‖ ≤ 2)
    {p : V → ℂ} (dp : Differentiable ℂ p) {x y : E} (hx : x ∈ closedBall (0:E) 1)
    (d : dist y x ≤ 1 / (32*(k:ℝ))) (zero : p (g y) = 0)
    (mx : ∀ z ∈ ball (0:E) 2, ‖p (g z)‖ * ‖g x‖^(2*(k*k)) ≤ ‖p (g x)‖ * ‖g z‖^(2*(k*k))) :
    p (g x) = 0 := by
  have kp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have pos : 0 < (k:ℝ) := by linarith
  let r := 1 / (4*(k:ℝ))
  have pr : 0 < r := by unfold r; positivity
  have sr : r ≤ 1 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
  have sub : ball x 1 ⊆ ball (0:E) 2 := by
    intro z hz
    exact (dist_triangle z x 0).trans_lt (by linarith [mem_ball.mp hz,mem_closedBall.mp hx])
  have sx := sub (mem_ball_self one_pos)
  have gx := hg x sx
  have lip : ∀ z ∈ ball x r, ‖g z - g x‖ ≤ 1/(k:ℝ) := by
    intro z hz
    have maps : MapsTo g (ball x 1) (closedBall (g x) 4) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [(hg w (sub hw)).2,gx.2])
    rw [← dist_eq_norm]
    apply le_trans (Complex.dist_le_div_mul_dist_of_mapsTo_ball (dg.mono sub) maps
      (ball_subset_ball sr hz))
    have h : 4 * r = 1/(k:ℝ) := by unfold r; field_simp
    linarith [mem_ball.mp hz]
  let f := fun z => p (g z) * tilt k (g x) (g z)
  have df : DifferentiableOn ℂ f (ball x r) := by
    have dd : DifferentiableOn ℂ g (ball x r) := dg.mono ((ball_subset_ball sr).trans sub)
    have dl := (innerSL ℂ (g x)).differentiable.comp_differentiableOn (dd.sub_const (g x))
    exact (dp.comp_differentiableOn dd).mul
      (Complex.differentiable_exp.comp_differentiableOn (dl.const_mul _))
  have fe : f x = p (g x) := by simp [f]
  have mf : MapsTo f (ball x r) (closedBall (f x) (4 * ‖p (g x)‖)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,fe]
    apply le_trans (norm_sub_le _ _)
    have e := mx z (sub (ball_subset_ball sr hz))
    have h := tilt_cost hk gx.1 (lip z hz)
    have l : ‖f z‖ ≤ ‖p (g x)‖ * 3 := by
      have pg : 0 < ‖g x‖ := by linarith [gx.1]
      apply le_of_mul_le_mul_right _ (pow_pos pg (2*(k*k)))
      change ‖p (g z) * tilt k (g x) (g z)‖ * _ ≤ _
      rw [norm_mul]
      calc
        _ = ‖p (g z)‖ * ‖g x‖^(2*(k*k)) * ‖tilt k (g x) (g z)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e (norm_nonneg _)
        _ = ‖p (g x)‖ * (‖g z‖^(2*(k*k)) * ‖tilt k (g x) (g z)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = _ := by ring
    linarith
  have dy : dist y x ≤ r/8 := d.trans_eq (by unfold r; ring)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball df mf
    (show y ∈ ball x r from mem_ball.mpr (by linarith))
  rw [show f y = 0 by simp [f,zero],fe,dist_zero_left] at h
  have b := h.trans (mul_le_mul_of_nonneg_left dy (by positivity))
  rw [show 4 * ‖p (g x)‖ / r * (r / 8) = ‖p (g x)‖/2 by field_simp;ring] at b
  exact norm_le_zero_iff.mp (by linarith)



-- See also cube_net for real cubes in the Hodge chain argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/410829
lemma grid {a k : ℕ} (hk : 0 < k) :
    ∃ S : Finset (Fin a → ℂ), S.card ≤ 129^(2*a) * k^(2*a) ∧
    (∀ y ∈ S, y ∈ closedBall (0:Fin a → ℂ) 1) ∧
    ∀ x ∈ closedBall (0:Fin a → ℂ) 1, ∃ y ∈ S, dist y x ≤ 1 / (32*(k:ℝ)) := by
  classical
  let U := (closedBall (0:Fin a → ℂ) 1)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  let code := fun t : ℝ => ⌊(t+1)*(64*k)⌋₊
  have ub (t : ℝ) (ht : |t| ≤ 1) : code t < 129*k := by
    have h : (t+1)*(64*(k:ℝ)) ≤ ↑(128*k:ℕ) := by
      push_cast
      nlinarith [(abs_le.mp ht).2]
    exact Nat.lt_of_le_of_lt (Nat.floor_le_of_le h) (by omega)
  have close (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (e : code s = code t) :
      |s-t| ≤ 1 / (64*(k:ℝ)) := by
    have h1 := Nat.floor_le (show 0 ≤ (s+1)*(64*(k:ℝ)) by
      exact mul_nonneg (by linarith [(abs_le.mp hs).1]) (by positivity))
    have h2 := Nat.floor_le (show 0 ≤ (t+1)*(64*(k:ℝ)) by
      exact mul_nonneg (by linarith [(abs_le.mp ht).1]) (by positivity))
    have h3 := Nat.lt_floor_add_one ((s+1)*(64*(k:ℝ)))
    have h4 := Nat.lt_floor_add_one ((t+1)*(64*(k:ℝ)))
    unfold code at e
    rw [e] at h1 h3
    rw [abs_le]
    constructor
    · rw [neg_le,le_div_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  have bound (x : U) (i : Fin a) : ‖x.val i‖ ≤ 1 :=
    (norm_le_pi_norm x.val i).trans (by simpa only [U,mem_closedBall,dist_zero_right] using x.property)
  have re (x : U) (i : Fin a) := (Complex.abs_re_le_norm (x.val i)).trans (bound x i)
  have im (x : U) (i : Fin a) := (Complex.abs_im_le_norm (x.val i)).trans (bound x i)
  let I := Fin a → (Fin (129*k) × Fin (129*k))
  let bucket : U → I := fun x i =>
    (⟨_,ub _ (re x i)⟩,⟨_,ub _ (im x i)⟩)
  let pick : range bucket → U := fun v => Classical.choose v.property
  have eq : ∀ v, bucket (pick v) = v.val := fun v => Classical.choose_spec v.property
  refine ⟨Finset.univ.image (fun v => (pick v).val), Finset.card_image_le.trans ?_,?_,?_⟩
  · rw [Finset.card_univ]
    apply (Fintype.card_subtype_le _).trans
    simp only [I,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [← pow_two,← pow_mul,mul_pow]
  · intro y hy
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact (pick v).property
  · intro x hx
    let v : range bucket := ⟨bucket ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩⟩
    refine ⟨(pick v).val,Finset.mem_image_of_mem _ (Finset.mem_univ v),?_⟩
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have e : bucket (pick v) i = bucket ⟨x,hx⟩ i := congrFun (eq v) i
    have r := close _ _ (re (pick v) i) (re ⟨x,hx⟩ i) (congrArg (fun p => p.1.val) e)
    have b := close _ _ (im (pick v) i) (im ⟨x,hx⟩ i) (congrArg (fun p => p.2.val) e)
    rw [dist_eq_norm]
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re,Complex.sub_im]
    exact (add_le_add r b).trans_eq (by ring)
end Sampling
open Sampling

theorem samplingBound : ProjectiveGraph.H3 := by
  classical
  intro V _ _ C a r g dg hg cover
  refine ⟨r * 129^(2*a),fun k hk => ?_⟩
  obtain ⟨S,card,sub,net⟩ := grid (a := a) hk
  let T : Finset (Fin r × (Fin a → ℂ)) := Finset.univ ×ˢ S
  let G := fun w : Fin r × (Fin a → ℂ) => g w.1 w.2
  have inc : closedBall (0 : Fin a → ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  refine ⟨T.image G,?_,?_,?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (hg w.1 w.2 (inc (sub w.2 (Finset.mem_product.mp hw).2))).1
  · apply Finset.card_image_le.trans
    rw [show T = Finset.univ ×ˢ S from rfl,Finset.card_product,Finset.card_univ,
      Fintype.card_fin,mul_assoc]
    exact Nat.mul_le_mul_left _ card
  intro p dp hom zero v hv
  let A := (univ : Set (Fin r)) ×ˢ closedBall (0 : Fin a → ℂ) 1
  let D := 2*(k*k)
  let f := fun w => ‖p (G w)‖ / ‖G w‖^D
  have compact : IsCompact A := isCompact_univ.prod (isCompact_closedBall _ _)
  have cg : ContinuousOn G A := by
    intro w hw
    have h := (dg w.1).continuousOn.continuousAt (isOpen_ball.mem_nhds (inc hw.2))
    apply ContinuousAt.continuousWithinAt
    refine (h.comp (continuous_snd.continuousAt (x := w))).congr_of_eventuallyEq ?_
    have constant : ∀ᶠ z : Fin r × (Fin a → ℂ) in 𝓝 w, z.1 = w.1 :=
      (continuous_fst.tendsto w).eventually (show ∀ᶠ i in 𝓝 w.1, i = w.1 by simp)
    filter_upwards [constant] with z hz
    simp only [G,Function.comp_apply,hz]
  have pos : ∀ w ∈ A, 0 < ‖G w‖ :=
    fun w hw => lt_of_lt_of_le zero_lt_one (hg _ _ (inc hw.2)).2.1
  have cf : ContinuousOn f A :=
    (dp.continuous.comp_continuousOn cg).norm.div (cg.norm.pow D)
      (fun w hw => (pow_pos (pos w hw) D).ne')
  obtain ⟨j,u,hu,c,hc,vc⟩ := cover v hv
  obtain ⟨⟨i,x⟩,hx,mx⟩ := compact.exists_isMaxOn (show A.Nonempty from
    ⟨(j,u),mem_univ _,hu⟩) cf
  have bound : ∀ z ∈ C, ‖p z‖ * ‖g i x‖^D ≤ ‖p (g i x)‖ * ‖z‖^D := by
    intro z hz
    obtain ⟨l,y,hy,t,_,rfl⟩ := cover z hz
    have ha : (l,y) ∈ A := ⟨mem_univ _,hy⟩
    have b : ‖p (g l y)‖ * ‖g i x‖^D ≤ ‖p (g i x)‖ * ‖g l y‖^D :=
      (div_le_div_iff₀ (pow_pos (pos _ ha) D) (pow_pos (pos _ hx) D)).mp (mx ha)
    rw [hom,norm_mul,norm_pow,norm_smul,mul_pow]
    calc
      _ = ‖t‖^D * (‖p (g l y)‖ * ‖g i x‖^D) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
  obtain ⟨y,hy,dy⟩ := net x hx.2
  have zy : p (g i y) = 0 := zero _ (Finset.mem_image_of_mem G
    (show (i,y) ∈ T from Finset.mem_product.mpr ⟨Finset.mem_univ _,hy⟩))
  have zx := peak hk (dg i) (fun z hz => (hg i z hz).2) dp hx.2 dy zy
    (fun z hz => bound _ (hg i z hz).1)
  have e := bound v hv
  rw [zx,norm_zero,zero_mul] at e
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left e (pow_pos (pos _ hx) D))
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4. Credit: @drdedge.
/-!
# Polynomial dependence from sample growth

Choose a box of exponents for the last a+1 variables. The first
variable absorbs the remaining degree. The resulting homogeneous
monomials are distinct and outnumber the samples. A nonzero linear
relation after evaluation on the sample set holds on the entire cone.
-/
open MvPolynomial

namespace ConeRank

lemma numbers (a B : ℕ) : ∃ k b : ℕ, 0 < k ∧ (a+1)*b ≤ 2*(k*k) ∧ B*k^(2*a) < b^(a+1) := by
  let h := (a+1)^a * (B+1)
  let k := (a+1)*h
  have hp : 0 < h := by unfold h;positivity
  have kp : 0 < k := by unfold k;positivity
  refine ⟨k,k*h,kp,?_,?_⟩
  · rw [show (a+1)*(k*h) = k*k by unfold k;ring]
    omega
  · have e : (k*h)^(a+1) = (((a+1)^a * (B+1)) * k) * (k*h)^a := by
      rw [pow_succ',show (a+1)^a * (B+1) = h from rfl,mul_comm h k]
    have d : k^(2*a) = (a+1)^a * (k*h)^a := by
      rw [pow_mul,← mul_pow]
      congr 1
      unfold k
      ring
    rw [e,d,← mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    calc
      _ < (a+1)^a * (B+1) := by nlinarith [show 0 < (a+1)^a by positivity]
      _ ≤ _ := Nat.le_mul_of_pos_right _ kp

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma differentiable {j : ℕ} (L : Fin j → V →L[ℂ] ℂ) (P : MvPolynomial (Fin j) ℂ) :
    Differentiable ℂ (fun x => eval (fun i => L i x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (L i).differentiable

end ConeRank

open ConeRank
theorem coneDependence : ProjectiveGraph.H4 := by
  classical
  intro V _ _ C a samples L
  obtain ⟨B,sample⟩ := samples
  obtain ⟨k,b,kp,ub,lt⟩ := numbers a B
  obtain ⟨S,_,card,test⟩ := sample k kp
  let I := Fin (a+1) → Fin b
  let D := 2*(k*k)
  let e := fun d : I => Finsupp.equivFunOnFinite.symm
    (show Fin (a+2) → ℕ from Fin.cons (D - ∑ j, (d j).val) (fun j => (d j).val))
  have val (d : I) (j : Fin (a+1)) : e d j.succ = (d j).val := by
    change Finsupp.equivFunOnFinite (e d) j.succ = _
    simp [e]
  have inj : Function.Injective e := by
    intro x y h
    funext j
    apply Fin.ext
    rw [← val,← val,h]
  have sum (d : I) : ∑ j, e d j = D := by
    have u : ∑ j, (d j).val ≤ D := by
      apply le_trans (Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => (d j).isLt.le))
      simpa using ub
    rw [Fin.sum_univ_succ]
    simp_rw [val]
    change Finsupp.equivFunOnFinite (e d) 0 + _ = _
    unfold e
    rw [Equiv.apply_symm_apply,Fin.cons_zero,Nat.sub_add_cancel u]
  let A := fun (d : I) (v : S) => ∏ j, L j v.val ^ e d j
  have dep : ¬ LinearIndependent ℂ A := by
    intro ind
    have bound := ind.fintype_card_le_finrank
    simp only [Module.finrank_pi,Fintype.card_coe,I,Fintype.card_fun,Fintype.card_fin] at bound
    exact lt.not_ge (bound.trans card)
  obtain ⟨c,zero,i,ni⟩ := Fintype.not_linearIndependent_iff.mp dep
  let P := ∑ d : I, MvPolynomial.monomial (e d) (c d)
  have nz : P ≠ 0 := by
    intro z
    apply ni
    have h := congrArg (MvPolynomial.coeff (e i)) z
    simp only [P,coeff_sum,coeff_monomial,inj.eq_iff,coeff_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ ne
      simp [ne]
    · simp
  let p := fun v => MvPolynomial.eval (fun j => L j v) P
  have ev (v) : p v = ∑ d : I, c d * ∏ j, L j v ^ e d j := by
    unfold p P
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  refine ⟨P,nz,test p (ConeRank.differentiable L P) ?_ ?_⟩
  · intro t v
    rw [ev,ev,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [map_smul,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,sum]
    unfold D
    ring
  · intro v hv
    rw [ev]
    have h := congrFun zero (⟨v,hv⟩ : S)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A,Pi.zero_apply] using h
end


section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ScalarDescent

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

open MvPolynomial
variable {a m n : ℕ}

lemma homogeneous_ratio (P Q : MvPolynomial (Fin (m+1)) ℂ) (x : Fin (m+1) → ℂ) (b : ℂ)
    (he : ∀ c : ℂ, c ≠ 0 → eval (c • x) P = eval (c • x) Q * b) (d : ℕ) :
    eval x (homogeneousComponent d P) = eval x (homogeneousComponent d Q) * b := by
  let R := fun p : MvPolynomial (Fin (m+1)) ℂ =>
    ∑ i ∈ Finset.range (p.totalDegree+1), Polynomial.monomial i (eval x (homogeneousComponent i p))
  have value (p) (t : ℂ) : Polynomial.eval t (R p) = eval (t • x) p := by
    unfold R
    rw [Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent p,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_monomial,eval_smul (homogeneousComponent_mem i p),mul_comm]
  have coeff (p) : (R p).coeff d = eval x (homogeneousComponent d p) := by
    unfold R
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
    split
    · rfl
    next h =>
      rw [homogeneousComponent_eq_zero _ _ (by omega),map_zero]
  have poly : R P = R Q * Polynomial.C b := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine ((Set.finite_singleton (0 : ℂ)).infinite_compl).mono ?_
    intro t ht
    change Polynomial.eval t (R P) = Polynomial.eval t (R Q * Polynomial.C b)
    rw [value,Polynomial.eval_mul,value,Polynomial.eval_C,he t ht]
  rw [← coeff,← coeff,poly,Polynomial.coeff_mul_C]


end ScalarDescent
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace FiniteDescent

/-- The affine scalar input. The source is now a full complex
vector space and the equation is polynomial in its own coordinates. -/
def H1 : Prop :=
  ∀ (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ),
    IsOpen U → (∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧
       ∀ x, MvPolynomial.eval x q ≠ 0 → x ∈ U) →
    ContinuousOn f U →
    (∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
       MvPolynomial.eval (Fin.cons (f x) x) P = 0) →
    ∀ z ∈ U, ∃ A B : MvPolynomial (Fin d) ℂ,
       MvPolynomial.eval z B ≠ 0 ∧
       ∀ x ∈ U, MvPolynomial.eval x A = MvPolynomial.eval x B * f x


open MvPolynomial

variable {m d : ℕ}

lemma linear_poly (L : (Fin m → ℂ) →L[ℂ] ℂ) :
    ∃ p : MvPolynomial (Fin m) ℂ, ∀ x, eval x p = L x := by
  let b := Pi.basisFun ℂ (Fin m)
  refine ⟨∑ i, X i * C (L (b i)),fun x => ?_⟩
  have h : ∑ i, x i • b i = x := b.sum_repr x
  have k := congrArg L h
  simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,smul_eq_mul] using k

lemma linear_pull (L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) :
    ∃ F : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin m) ℂ,
      ∀ p x, eval x (F p) = eval (L x) p := by
  choose P h using fun i => linear_poly ((ContinuousLinearMap.proj i).comp L)
  refine ⟨(bind₁ P).toRingHom,fun p x => ?_⟩
  have h' := aeval_bind₁ x P p
  simp only [aeval_eq_eval] at h'
  have e : (fun i => eval x (P i)) = L x := funext fun i => h i x
  rw [e] at h'
  exact h'


end FiniteDescent
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

open MvPolynomial


variable {k : ℕ} {I : Type}

noncomputable def table (l : I → Fin k → ℂ) :
    MvPolynomial (Fin k) ℂ →+* (I → ℂ) where
  toFun p i := eval (l i) p
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _


def rootOver {R A : Type} [CommRing R] [CommRing A] (e : R →+* A) (a : A) : Prop :=
  ∃ p : Polynomial R, p ≠ 0 ∧ Polynomial.eval₂ e a p = 0

lemma root_iff {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) :
    rootOver (algebraMap R A) a ↔ IsAlgebraic R a := by
  simp only [rootOver,IsAlgebraic,Polynomial.aeval_def]


lemma table_apply (l : I → Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) (i : I) :
    table l p i = eval (l i) p := rfl

lemma at_one (l : I → Fin k → ℂ) (f : I → ℂ)
    (P : Polynomial (MvPolynomial (Fin k) ℂ)) (i : I) :
    Polynomial.eval₂ (eval (l i)) (f i) P = (Polynomial.eval₂ (table l) f P) i := by
  rw [Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range,Finset.sum_apply]
  simp only [Pi.mul_apply,Pi.pow_apply,table_apply]

lemma table_roots (l : I → Fin k → ℂ) (f : I → ℂ) :
    rootOver (table l) f ↔
    ∃ P : MvPolynomial (Fin (k+1)) ℂ, P ≠ 0 ∧ ∀ i, eval (Fin.cons (f i) (l i)) P = 0 := by
  unfold rootOver
  rw [(finSuccEquiv ℂ k).surjective.exists]
  apply exists_congr
  intro P
  rw [map_ne_zero_iff _ (finSuccEquiv ℂ k).injective]
  apply and_congr_right
  intro _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map,at_one,Pi.zero_apply]


end
section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

open MvPolynomial

variable {k : ℕ} {I : Type}

variable {r d : ℕ}

lemma cprod {A : Type} [TopologicalSpace A] {x : A} {f : Fin r → A → ℂ}
    (hf : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∏ i, f i y) x :=
  tendsto_finsetProd _ fun i _ => hf i


lemma lifted {V : Set (Fin d → ℂ)} (h : (Fin d → ℂ) → Fin r → ℂ)
    (p : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (h x i) x) P = 0)
    (W : Set (Fin (d+1) → ℂ)) (sub : ∀ t ∈ W, Fin.tail t ∈ V) (i : Fin r) :
    rootOver (table (fun t : W => t.val)) (fun t => h (Fin.tail t.val) i) := by
  let l : W → Fin d → ℂ := fun t => Fin.tail t.val
  let g : W → ℂ := fun t => h (l t) i
  have a : rootOver (table l) g := by
    obtain ⟨P,np,eq⟩ := p
    exact (table_roots l g).mpr ⟨P,np,fun t => eq _ (sub _ t.property) i⟩
  let sh : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin (d+1)) ℂ := (rename Fin.succ).toRingHom
  have inj : Function.Injective sh := rename_injective _ (Fin.succ_injective _)
  have e : (table (fun t : W => t.val)).comp sh = table l := by
    apply RingHom.ext
    intro q
    exact funext fun t => eval_rename Fin.succ t.val q
  obtain ⟨P,np,zero⟩ := a
  refine ⟨P.map sh,(Polynomial.map_ne_zero_iff inj).mpr np,?_⟩
  rw [Polynomial.eval₂_map,e]
  exact zero


end
section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1. Credit: @drdedge.
/-!
# A continuous algebraic branch on a principal open is regular

A complex affine space is the only source used here. The result
allows an arbitrary Euclidean open containing a principal Zariski
open. We obtain one denominator nonzero everywhere on that set.

1. LocalRegular removes common factors from a continuous rational
   function. On the quotient by a prime polynomial, a translation
   parameter is algebraic over the translated coordinates. If the
   numerator is nonzero in the quotient, the corresponding family
   of lines meeting both zero loci cannot contain a neighborhood.
   The maximum principle on moving discs gives the converse at any
   common zero near which all denominator zeros force numerator zeros.
2. PlaneRoot gives differentiability away from finitely many base
   points by factoring polynomials over the univariate coefficient
   ring. A difference quotient gives the derivative at simple roots.
   Multiplication by the leading coefficient controls the size,
   and a factor for the omitted locus gives a continuous extension.
   Removable singularities and Liouville give polynomiality.
3. LineTest obtains uniform bounds on lines through each point
   of a generic open ball. Tensor interpolation on that ball and
   polynomial identity along lines suffice for a global numerator.
-/

open Filter Topology Set Metric
namespace LocalRegular
open MvPolynomial
variable {d : ℕ}

lemma polynomial_value {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    {u : A} (hu : IsAlgebraic R u) (p : Polynomial R) :
    IsAlgebraic R (Polynomial.aeval u p) := by
  induction p using Polynomial.induction_on with
  | C c => rw [Polynomial.aeval_C]; exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c _ =>
    rw [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    exact (isAlgebraic_algebraMap _).mul (hu.pow _)

lemma evalC {R B : Type} [CommRing R] [CommRing B] (a : R →+* B) (u : B) (x : R) :
    Polynomial.eval₂RingHom a u (Polynomial.C x) = a x := by simp

lemma evalX {R B : Type} [CommRing R] [CommRing B] (a : R →+* B) (u : B) :
    Polynomial.eval₂RingHom a u Polynomial.X = u := by simp

lemma obs {p A : MvPolynomial (Fin d) ℂ} (np : p ≠ 0) (v : Fin d → ℂ)
    {D : Type} [CommRing D] [IsDomain D] (j : MvPolynomial (Fin d) ℂ →+* D)
    (u : D) (jp : j p = 0) (ja : j A ≠ 0) :
    let α := eval₂Hom (j.comp C) (fun i => j (X i) - u * j (C (v i)))
    ∃ R, R ≠ 0 ∧ j A ∣ α R := by
  intro α
  let S := MvPolynomial (Fin d) ℂ
  let π : S →+* Polynomial S := eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (v i)))
  have split : (Polynomial.evalRingHom (0 : S)).comp π = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [π]
    intro i
    simp [π]
    rfl
  have aC (r) : α (C r) = j (C r) := MvPolynomial.eval₂Hom_C _ _ _
  have aX (i) : α (X i) = j (X i) - u * j (C (v i)) := MvPolynomial.eval₂Hom_X' _ _ _
  have comp : (Polynomial.eval₂RingHom α u).comp π = j := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,show π (C r) = Polynomial.C (C r) from eval₂Hom_C _ _ _,evalC,aC]
    intro i
    rw [RingHom.comp_apply,show π (X i) = Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (v i))
      from eval₂Hom_X' _ _ _,map_add,map_mul,evalC,evalX,evalC,aX,aC,sub_add_cancel]
  let : Algebra S D := α.toAlgebra
  have eq (g : S) : Polynomial.aeval u (π g) = j g := DFunLike.congr_fun comp g
  have alg : IsAlgebraic S u := by
    refine ⟨π p,?_,?_⟩
    · intro he
      have h := DFunLike.congr_fun split p
      rw [RingHom.comp_apply,he,map_zero] at h
      exact np h.symm
    rw [eq,jp]
  have algA : IsAlgebraic S (j A) := eq A ▸ polynomial_value alg (π A)
  exact algA.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ja)

/-- Eliminate a translation parameter on the hypersurface ring.
This gives one nonzero obstruction that works for the whole set
of lines meeting both zero loci. -/
lemma eliminate {p A : MvPolynomial (Fin d) ℂ} (hp : Prime p) (nd : ¬ p ∣ A)
    (v : Fin d → ℂ) :
    ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ (y : Fin d → ℂ) (t : ℂ), eval y p = 0 → eval y A = 0 → eval (y - t • v) R = 0 := by
  let S := MvPolynomial (Fin d) ℂ
  let I : Ideal S := Ideal.span {p}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let B := S ⧸ I
  let j : S →+* Polynomial B := Polynomial.C.comp (Ideal.Quotient.mk I)
  let α : S →+* Polynomial B := eval₂Hom (j.comp C)
    (fun i => j (X i) - Polynomial.X * j (C (v i)))
  have jp : j p = 0 := by
    have he : Ideal.Quotient.mk I p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
    rw [show j p = Polynomial.C (Ideal.Quotient.mk I p) from rfl,he,map_zero]
  have na : j A ≠ 0 :=
    Polynomial.C_ne_zero.mpr fun h => nd (Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨R,nR,D,hD⟩ := obs (A := A) (D := Polynomial B) hp.ne_zero v j (Polynomial.X : Polynomial B) jp na
  refine ⟨R,nR,?_⟩
  intro y t yp ya
  have van (a : S) (h : a ∈ I) : eval y a = 0 := by
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,yp,zero_mul]
  let ρ := Polynomial.eval₂RingHom (Ideal.Quotient.lift I (eval y) van) t
  have e (q) : ρ (j q) = eval y q := by
    simp [ρ,j]
    rfl
  have shift : ρ.comp α = eval (y - t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,show α (C r) = j (C r) from eval₂Hom_C _ _ _,e,eval_C,eval_C]
    intro i
    rw [RingHom.comp_apply,show α (X i) = j (X i) - Polynomial.X * j (C (v i))
      from eval₂Hom_X' _ _ _,map_sub,map_mul,e,e,eval_X,eval_C,eval_X]
    simp [ρ]
  change α R = j A * D at hD
  rw [← shift,RingHom.comp_apply,hD,map_mul,e,ya,zero_mul]
open MvPolynomial
variable {d : ℕ}

lemma ray_diff (p : MvPolynomial (Fin d) ℂ) (z v : Fin d → ℂ) :
    Differentiable ℂ (fun t : ℂ => eval (z + t • v) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact hp.mul ((differentiable_const _).add (differentiable_id.mul_const _))

lemma interior_zero {g : ℂ → ℂ} (dg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r)
    (greater : ∀ t ∈ sphere (0 : ℂ) r, 2 * ‖g 0‖ < ‖g t‖) :
    ∃ t ∈ closedBall (0 : ℂ) r, g t = 0 := by
  by_contra! h
  have hn : 0 < ‖g 0‖ := norm_pos_iff.mpr (h 0 (mem_closedBall_self hr.le))
  have r0 : (0 : ℂ) ∈ closure (ball 0 r) := subset_closure (mem_ball_self hr)
  have diff : DifferentiableOn ℂ (fun t => (g t)⁻¹) (closure (ball 0 r)) := by
    rw [closure_ball _ hr.ne']
    exact dg.differentiableOn.inv h
  have cmp (t) (ht : t ∈ frontier (ball (0 : ℂ) r)) : ‖(g t)⁻¹‖ ≤ (2*‖g 0‖)⁻¹ := by
    rw [frontier_ball _ hr.ne'] at ht
    rw [norm_inv]
    exact (inv_strictAnti₀ (by positivity) (greater t ht)).le
  have bad := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball diff.diffContOnCl cmp r0
  rw [norm_inv] at bad
  exact (not_lt.mpr bad) (inv_strictAnti₀ hn (by linarith))

lemma nearby {p : MvPolynomial (Fin d) ℂ} {z v : Fin d → ℂ} (zero : eval z p = 0)
    (one : eval (z + v) p ≠ 0) {U : Set (Fin d → ℂ)} (hu : IsOpen U) (hz : z ∈ U) :
    ∀ᶠ x in 𝓝 z, ∃ t : ℂ, x + t • v ∈ U ∧ eval (x + t • v) p = 0 := by
  let g := fun x (t : ℂ) => eval (x + t • v) p
  have h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), g z t ≠ 0 := by
    rcases ((ray_diff p z v).analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with h|h
    · have eq : EqOn (g z) (fun _ => 0) univ :=
        (show AnalyticOnNhd ℂ (g z) univ from fun x _ => (ray_diff p z v).analyticAt x).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) h
      exact (one (by simpa [g] using eq (mem_univ (1 : ℂ)))).elim
    exact h
  have cc : Continuous (fun q : (Fin d → ℂ) × ℂ => q.1 + q.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have near : ∀ᶠ t in 𝓝 (0 : ℂ), z + t • v ∈ U :=
    (show Continuous (fun t : ℂ => z + t • v) from continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds (hu.mem_nhds (by simpa using hz))
  obtain ⟨δ,hd,mem⟩ := Metric.eventually_nhds_iff.mp
    (near.and (eventually_nhdsWithin_iff.mp h))
  let r := δ/2
  have hr : 0 < r := by unfold r; positivity
  have all : ∀ᶠ x in 𝓝 z, ∀ t ∈ closedBall (0 : ℂ) r, x + t • v ∈ U := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t ht
    exact cc.continuousAt.preimage_mem_nhds
      (hu.mem_nhds (mem (lt_of_le_of_lt (mem_closedBall.mp ht) (by unfold r; linarith))).1)
  have bound : ∀ᶠ x in 𝓝 z, ∀ t ∈ sphere (0 : ℂ) r, 2 * ‖g x 0‖ < ‖g x t‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro t ht
    have h0 : t ≠ 0 := by
      intro ht'
      rw [mem_sphere,ht',dist_self] at ht
      exact hr.ne ht
    have nz : g z t ≠ 0 :=
      (mem (show dist t 0 < δ by rw [mem_sphere.mp ht]; unfold r; linarith)).2 h0
    have d1 : Continuous (fun q : (Fin d → ℂ) × ℂ => 2 * ‖g q.1 0‖) := by
      simp only [g,zero_smul,add_zero]
      exact continuous_const.mul (p.continuous_eval.comp continuous_fst).norm
    have d2 : Continuous (fun q : (Fin d → ℂ) × ℂ => ‖g q.1 q.2‖) :=
      (p.continuous_eval.comp cc).norm
    exact (isOpen_lt d1 d2).mem_nhds (show 2 * ‖g z 0‖ < ‖g z t‖ by
      simpa [g,zero] using (norm_pos_iff.mpr nz))
  filter_upwards [all,bound] with x hx hb
  obtain ⟨t,ht,e⟩ := interior_zero (ray_diff p x v) hr hb
  exact ⟨t,hx t ht,e⟩
lemma dominant_nonzero {s : Set (Fin d → ℂ)} (dom : ∃ b, s ∈ 𝓝 b)
    {q : MvPolynomial (Fin d) ℂ} (ne : q ≠ 0) : ∃ x ∈ s, eval x q ≠ 0 := by
  obtain ⟨b,hb⟩ := dom
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hb
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun i => ball (b i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr))
  intro x hx
  rw [map_zero]
  apply h x
  apply sub
  rw [mem_ball,dist_eq_norm_sub,pi_norm_lt_iff hr]
  intro i
  have hi := hx i (mem_univ _)
  rw [mem_ball,dist_eq_norm_sub] at hi
  exact hi

lemma local_divides {p A : MvPolynomial (Fin d) ℂ} (hp : Prime p)
    {z : Fin d → ℂ} {U : Set (Fin d → ℂ)} (hu : IsOpen U) (hz : z ∈ U) (pz : eval z p = 0)
    (van : ∀ y ∈ U, eval y p = 0 → eval y A = 0) : p ∣ A := by
  obtain ⟨x,_,nx⟩ := dominant_nonzero (s := univ) ⟨z,univ_mem⟩ hp.ne_zero
  let v := x-z
  by_contra h
  obtain ⟨R,nr,e⟩ := eliminate hp h v
  have ev := nearby (v := v) pz (by simpa [v] using nx) hu hz
  obtain ⟨y,⟨t,mem,zero⟩,ny⟩ := dominant_nonzero ⟨z,ev⟩ nr
  exact ny (by simpa using e _ t zero (van _ mem zero))

lemma prime_at {B : MvPolynomial (Fin d) ℂ} {z : Fin d → ℂ} (nb : B ≠ 0) (zero : eval z B = 0) :
    ∃ p, Prime p ∧ p ∣ B ∧ eval z p = 0 := by
  induction B using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nb rfl).elim
  | h₂ b hb => exact ((hb.map (eval z)).ne_zero zero).elim
  | h₃ a p na hp ih =>
    rw [map_mul,mul_eq_zero] at zero
    rcases zero with h|h
    · exact ⟨p,hp,dvd_mul_right _ _,h⟩
    obtain ⟨q,hq,dq,zq⟩ := ih na h
    exact ⟨q,hq,dvd_mul_of_dvd_right dq _,zq⟩

theorem affine_regular (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ)
    (hu : IsOpen U) (cf : ContinuousOn f U)
    (rat : ∃ A B : MvPolynomial (Fin d) ℂ, B ≠ 0 ∧
      ∀ x ∈ U, eval x A = eval x B * f x) :
    ∃ A B : MvPolynomial (Fin d) ℂ,
      ∀ x ∈ U, eval x B ≠ 0 ∧ eval x A = eval x B * f x := by
  obtain ⟨A,B,nb,eq⟩ := rat
  obtain ⟨a,b,c,copr,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A B nb
  obtain ⟨nc,nb'⟩ := mul_ne_zero_iff.mp nb
  have simple (x) (hx : x ∈ U) : eval x a = eval x b * f x := by
    by_contra ne
    have cont := a.continuous_eval.continuousAt.sub (b.continuous_eval.continuousAt.mul
      ((cf x hx).continuousAt (hu.mem_nhds hx)))
    have ev := (cont.eventually_ne (sub_ne_zero.mpr ne)).and
      (show ∀ᶠ y in 𝓝 x, y ∈ U from hu.mem_nhds hx)
    obtain ⟨y,⟨h,hy⟩,ny⟩ := dominant_nonzero ⟨x,ev⟩ nc
    have e := eq y hy
    rw [map_mul,map_mul,mul_assoc] at e
    exact h (sub_eq_zero.mpr (mul_left_cancel₀ ny e))
  refine ⟨a,b,fun x hx => ⟨?_,simple x hx⟩⟩
  intro h
  obtain ⟨p,hp,dv,z⟩ := prime_at nb' h
  refine hp.not_isUnit (copr (local_divides hp hu hx z ?_) dv)
  intro y hy pz
  have bv : eval y b = 0 := zero_dvd_iff.mp (pz ▸ map_dvd (eval y) dv)
  rw [simple y hy,bv,zero_mul]

end LocalRegular

namespace PlaneRoot
open Polynomial
abbrev R := Polynomial ℂ
abbrev F := Polynomial R

noncomputable def atXY (x y : ℂ) : F →+* ℂ := eval₂RingHom (evalRingHom x) y
@[simp] lemma xy_C (x y : ℂ) (p : R) : atXY x y (C p) = eval x p := by simp [atXY]
@[simp] lemma xy_X (x y : ℂ) : atXY x y X = y := by simp [atXY]

lemma xy_cont (p : F) {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun t => atXY t (f t) p) z := by
  induction p using Polynomial.induction_on with
  | C c => simp only [xy_C]; exact c.continuous.continuousAt
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n c _ =>
    simp only [map_mul,map_pow,xy_C,xy_X]
    exact c.continuous.continuousAt.mul (hf.pow _)

lemma eliminate_t {K : Type} [CommRing K] [IsDomain K] {p q : Polynomial K} (hp : Prime p) (nd : ¬p ∣ q) :
    ∃ b : K, b ≠ 0 ∧ ∀ φ : Polynomial K →+* ℂ, φ p = 0 → φ q = 0 → φ (C b) = 0 := by
  let I : Ideal (Polynomial K) := Ideal.span {p}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let B := Polynomial K ⧸ I
  let j := Ideal.Quotient.mk I
  let : Algebra K B := @RingHom.toAlgebra K B _ _ (j.comp C)
  have e (r : Polynomial K) : aeval (j X) r = j r := by
    induction r using Polynomial.induction_on with
    | C c => rw [aeval_C]; rfl
    | add p q hp hq => rw [map_add,map_add,hp,hq]
    | monomial n c _ =>
      rw [map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow]
      rfl
  have alg : IsAlgebraic K (j X) :=
    ⟨p,hp.ne_zero,(e p).trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr dvd_rfl))⟩
  have aq : IsAlgebraic K (j q) := e q ▸ LocalRegular.polynomial_value alg q
  have nq : j q ≠ 0 :=
    fun h => nd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨b,nb,D,eD⟩ := aq.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero nq)
  change j (C b) = j q * D at eD
  refine ⟨b,nb,?_⟩
  intro φ yp yq
  have van (a : Polynomial K) (h : a ∈ I) : φ a = 0 := by
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,yp,zero_mul]
  let l := Ideal.Quotient.lift I φ van
  have h := congrArg l eD
  rw [map_mul] at h
  change φ (C b) = φ q * l D at h
  rw [h,yq,zero_mul]

lemma away_from_roots {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in Filter.cofinite, Polynomial.eval z p ≠ 0 := by
  rw [Filter.eventually_cofinite]
  simpa only [ne_eq,not_not,Polynomial.IsRoot] using Polynomial.finite_setOfPred_isRoot hp

lemma avoid {p q : F} (hp : Prime p) (nd : ¬p ∣ q) :
    ∀ᶠ t : ℂ in cofinite, ∀ y, atXY t y p = 0 → atXY t y q ≠ 0 := by
  obtain ⟨b,nb,h⟩ := eliminate_t hp nd
  filter_upwards [away_from_roots nb] with x hx
  intro y yp yq
  exact hx ((xy_C x y b).symm.trans (h (atXY x y) yp yq))

lemma regular_root (p : F) {z : ℂ} {f : ℂ → ℂ} (cf : ContinuousAt f z)
    (root : ∀ᶠ x in 𝓝 z, atXY x (f x) p = 0)
    (simple : atXY z (f z) (derivative p) ≠ 0) : DifferentiableAt ℂ f z := by
  let c : R := C (f z)
  let q := p /ₘ (X - C c)
  let a := eval c p
  let g := fun t => atXY t (f t) q
  have nz : g z ≠ 0 := by
    have e := congrArg (atXY z (f z)) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative p c)
    simp only [map_add,map_mul,map_sub,xy_X,xy_C,c,eval_C,sub_self,zero_mul,add_zero] at e
    exact fun h => simple (e.symm.trans h)
  have identity (x) (hx : atXY x (f x) p = 0) : (f x-f z) * g x = -eval x a := by
    have e := congrArg (atXY x (f x)) (X_sub_C_mul_divByMonic_eq_sub_modByMonic p c)
    rw [map_mul,map_sub,xy_X,xy_C,show eval x c = f z from eval_C,map_sub,hx,zero_sub,
      modByMonic_X_sub_C_eq_C_eval,xy_C] at e
    exact e
  have az : eval z a = 0 := by
    have e := identity z root.self_of_nhds
    simpa using e.symm
  have cg : ContinuousAt g z := xy_cont q cf
  have h := hasDerivAt_iff_tendsto_slope.mp (a.differentiable z).hasDerivAt
  have d := (h.neg.div (cg.tendsto.mono_left nhdsWithin_le_nhds) nz)
  refine (hasDerivAt_iff_tendsto_slope.mpr (d.congr' (f₂ := slope f z) ?_)).differentiableAt
  filter_upwards [root.filter_mono nhdsWithin_le_nhds,
    cg.tendsto.eventually_ne nz |>.filter_mono nhdsWithin_le_nhds] with x hx hn
  simp only [Pi.div_apply,slope_def_field,az,sub_zero]
  rw [← neg_div,← identity x hx]
  field_simp

lemma generic_root (p : F) (np : p ≠ 0) :
    ∀ᶠ z : ℂ in cofinite, ∀ f : ℂ → ℂ, ContinuousAt f z →
      (∀ᶠ x in 𝓝 z, atXY x (f x) p = 0) → DifferentiableAt ℂ f z := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (np rfl).elim
  | h₂ b hb =>
    exact Eventually.of_forall fun z f _ h => ((hb.map (atXY z (f z))).ne_zero h.self_of_nhds).elim
  | h₃ a p na hp ih =>
    by_cases dv : p ∣ a
    · filter_upwards [ih na] with z hz
      intro f cf eq
      apply hz f cf
      filter_upwards [eq] with x hx
      rw [map_mul,mul_eq_zero] at hx
      rcases hx with h|h
      · have d := map_dvd (atXY x (f x)) dv
        rwa [h,zero_dvd_iff] at d
      exact h
    by_cases deg : p.natDegree = 0
    · have nc : p.coeff 0 ≠ 0 := fun h => hp.ne_zero
        ((eq_C_of_natDegree_eq_zero deg).trans (by rw [h,map_zero]))
      filter_upwards [ih na,away_from_roots nc] with z hz hn
      intro f cf eq
      apply hz f cf
      filter_upwards [eq,(p.coeff 0).continuous.continuousAt.eventually_ne hn] with x hx hnx
      rw [map_mul,eq_C_of_natDegree_eq_zero deg,xy_C] at hx
      exact (mul_eq_zero.mp hx).resolve_left hnx
    have simple : ¬p ∣ derivative p := fun h =>
      (natDegree_derivative_lt deg).not_ge (natDegree_le_of_dvd h (derivative_ne_zero.mpr deg))
    filter_upwards [ih na,avoid hp dv,avoid hp simple] with z hz sep good
    intro f cf eq
    by_cases zero : atXY z (f z) p = 0
    · apply regular_root p cf _ (good _ zero)
      filter_upwards [eq,(xy_cont a cf).eventually_ne (sep _ zero)] with x hx h
      rw [map_mul] at hx
      exact (mul_eq_zero.mp hx).resolve_right h
    apply hz f cf
    filter_upwards [eq,(xy_cont p cf).eventually_ne zero] with x hx h
    rw [map_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left h
lemma coeff_bound (p : F) (t y : ℂ) (root : atXY t y p = 0) :
    ‖eval t p.leadingCoeff * y‖ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖eval t (p.coeff i)‖ := by
  rw [Finset.sum_range_succ,coeff_natDegree]
  change eval₂ (evalRingHom t) y p = 0 at root
  rw [eval₂_eq_sum_range,Finset.sum_range_succ,coeff_natDegree] at root
  simp only [coe_evalRingHom] at root
  rcases le_or_gt ‖y‖ 1 with h|h
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
      (le_add_of_nonneg_left (by positivity)))
  by_cases pn : p.natDegree = 0
  · simp [pn] at root
    rw [root,zero_mul,norm_zero]
    positivity
  apply le_add_of_le_of_nonneg _ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < ‖y‖ by linarith) (p.natDegree-1))
  rw [norm_mul,mul_assoc,← pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr pn),
    ← norm_pow,← norm_mul]
  have e := eq_neg_of_add_eq_zero_right root
  rw [e,norm_neg,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le
    (show i ≤ p.natDegree - 1 by have := Finset.mem_range.mp hi; omega)) (norm_nonneg _)

lemma extend (p : F) (np : p ≠ 0) (q : R) (nq : q ≠ 0)
    (f : ℂ → ℂ) (cf : ∀ x, eval x q ≠ 0 → ContinuousAt f x)
    (root : ∀ x, eval x q ≠ 0 → atXY x (f x) p = 0) :
    let h := fun x => eval x q * (eval x p.leadingCoeff * f x)
    Differentiable ℂ h ∧
      ∀ x, ‖h x‖ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖eval x (q*p.coeff i)‖ := by
  intro h
  let H := fun x => ∑ i ∈ Finset.range (p.natDegree+1), ‖eval x (q*p.coeff i)‖
  have bound (x) : ‖h x‖ ≤ H x := by
    by_cases qx : eval x q = 0
    · simp only [h,qx,zero_mul,norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    simp only [h,H,eval_mul,norm_mul,← Finset.mul_sum]
    have b := coeff_bound p x (f x) (root x qx)
    rw [norm_mul] at b
    exact mul_le_mul_of_nonneg_left b (norm_nonneg _)
  refine ⟨?_,bound⟩
  have diff : ∀ᶠ t in cofinite, DifferentiableAt ℂ h t := by
    filter_upwards [generic_root p np,away_from_roots nq] with t ht qt
    have df := ht f (cf t qt) ((q.continuous.continuousAt.eventually_ne qt).mono root)
    exact (q.differentiable _).mul ((p.leadingCoeff.differentiable _).mul df)
  intro x
  apply AnalyticAt.differentiableAt
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (diff.filter_mono (nhdsNE_le_cofinite _))
  by_cases hx : eval x q = 0
  · have ct : Continuous H := continuous_finsetSum _ fun i _ => (q*p.coeff i).continuous.norm
    have zero : H x = 0 := by simp [H,hx]
    have hx' : h x = 0 := by simp [h,hx]
    rw [ContinuousAt,hx']
    exact squeeze_zero_norm bound (zero ▸ ct.continuousAt.tendsto)
  exact q.continuous.continuousAt.mul
    (p.leadingCoeff.continuous.continuousAt.mul (cf x hx))

lemma entire_polynomial (f : ℂ → ℂ) (df : Differentiable ℂ f) (D : ℕ) (C₀ : ℝ)
    (bound : ∀ z, 1 ≤ ‖z‖ → ‖f z‖ ≤ C₀ * ‖z‖^D) :
    ∃ p : R, p.natDegree ≤ D ∧ ∀ z, eval z p = f z := by
  induction D generalizing f C₀ with
  | zero =>
    obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      df.continuous.continuousOn
    have b : Bornology.IsBounded (range f) := by
      apply (isBounded_closedBall (x := (0 : ℂ)) (r := max K C₀)).subset
      rintro _ ⟨z,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      rcases le_total ‖z‖ 1 with le|le
      · exact (hK z (by simpa using le)).trans (le_max_left _ _)
      exact le_max_of_le_right (by simpa using bound z le)
    exact ⟨C (f 0),by simp,fun z => (eval_C).trans (df.apply_eq_apply_of_bounded b 0 z)⟩
  | succ d ih =>
    let g := dslope f 0
    have dg : Differentiable ℂ g :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr df.differentiableOn)
    have formula (z) : z * g z = f z - f 0 := by
      simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z
    have b (z) (hz : 1 ≤ ‖z‖) : ‖g z‖ ≤ (C₀+‖f 0‖)*‖z‖^d := by
      apply le_of_mul_le_mul_left _ (show 0 < ‖z‖ by linarith)
      rw [← norm_mul,formula]
      apply (norm_sub_le _ _).trans
      calc
        _ ≤ C₀ * ‖z‖^(d+1) + ‖f 0‖ * ‖z‖^(d+1) :=
          add_le_add (bound z hz) (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz))
        _ = _ := by ring
    obtain ⟨p,hp,e⟩ := ih g dg _ b
    refine ⟨X*p+C (f 0),natDegree_add_le_of_degree_le ?_ ?_,?_⟩
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    · simp
    intro z
    rw [eval_add,eval_mul,eval_X,eval_C,e,formula,sub_add_cancel]
end PlaneRoot

namespace LineTest
open MvPolynomial
variable {d : ℕ}

noncomputable def ray (b v : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))

lemma eval_ray (b v : Fin d → ℂ) (p : MvPolynomial (Fin d) ℂ) (t : ℂ) :
    Polynomial.eval t (ray b v p) = eval (b + t • v) p := by
  have e : (Polynomial.evalRingHom t).comp (ray b v) = eval (b + t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ray]
    intro i
    simp [ray]
    exact mul_comm _ _
  exact DFunLike.congr_fun e p

lemma substitute (x : Fin (d+1) → ℂ) (c : ℂ) (p : Polynomial ℂ) :
    eval x (Polynomial.eval₂ C (X 0 - C c) p) = Polynomial.eval (x 0 - c) p := by
  rw [Polynomial.hom_eval₂,map_sub,eval_X,eval_C]
  have e : (eval x).comp C = RingHom.id ℂ := RingHom.ext fun t => eval_C _
  rw [e]
  rfl

lemma box (D d : ℕ) (V : Fin d → Set ℂ) (c : Fin d → ℂ)
    (mem : ∀ i, V i ∈ 𝓝 (c i)) (h : (Fin d → ℂ) → ℂ)
    (line : ∀ b, (∀ i, b i ∈ V i) → ∀ v, ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t p = h (b + t • v)) :
    ∃ P : MvPolynomial (Fin d) ℂ, ∀ b, (∀ i, b i ∈ V i) → eval b P = h b := by
  induction d with
  | zero =>
    refine ⟨C (h c),fun b _ => ?_⟩
    rw [eval_C,Subsingleton.elim b c]
  | succ d ih =>
    let W : Set ℂ := {t | c 0 + t ∈ V 0}
    have big : W.Infinite := infinite_of_mem_nhds (0 : ℂ)
      ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (show V 0 ∈ 𝓝 (c 0 + (0 : ℂ)) by simpa using mem 0))
    let a := fun i : Fin (D+1) => (big.natEmbedding W i.val).val
    have inj : Function.Injective a := fun i j e => Fin.ext
      ((big.natEmbedding W).injective (Subtype.ext e))
    let add := fun (t : ℂ) (x : Fin d → ℂ) => Fin.cons (α := fun _ => ℂ) t x
    let U := fun i : Fin d => V i.succ
    have lift (t) (ht : t ∈ V 0) (x) (hx : ∀ i, x i ∈ U i) : ∀ i, add t x i ∈ V i := by
      intro i
      cases i using Fin.cases with
      | zero => exact ht
      | succ i => exact hx i
    have child (i : Fin (D+1)) : ∃ P : MvPolynomial (Fin d) ℂ, ∀ x,
        (∀ j, x j ∈ U j) → eval x P = h (add (c 0 + a i) x) := by
      apply ih U (Fin.tail c) (fun j => mem j.succ) (fun x => h (add (c 0+a i) x))
      intro b hb v
      have hi : c 0 + a i ∈ V 0 := (big.natEmbedding W i.val).property
      obtain ⟨p,hp,e⟩ := line _ (lift _ hi b hb) (add 0 v)
      refine ⟨p,hp,fun t => ?_⟩
      rw [e]
      apply congrArg h
      funext j
      cases j using Fin.cases <;> simp [add]
    choose P e using child
    let Q := fun i => Polynomial.eval₂ C (X (0 : Fin (d+1)) - C (c 0))
      (Lagrange.basis Finset.univ a i)
    refine ⟨∑ i, rename Fin.succ (P i) * Q i,?_⟩
    intro b hb
    let x := Fin.tail b
    have hx : ∀ j, x j ∈ U j := fun j => hb j.succ
    obtain ⟨p,hp,ep⟩ := line _ (lift _ (mem_of_mem_nhds (mem 0)) x hx) (add 1 0)
    have formula (t : ℂ) : Polynomial.eval t p = h (add (c 0 + t) x) := by
      rw [ep]
      apply congrArg h
      funext j
      cases j using Fin.cases <;> simp [add]
    have deg : p.degree < ↑(Finset.univ : Finset (Fin (D+1))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast Nat.lt_succ_of_le hp)
    have same := formula (b 0 - c 0)
    rw [add_sub_cancel,show add (b 0) x = b from Fin.cons_self_tail b,
      Lagrange.eq_interpolate inj.injOn deg,Lagrange.interpolate_apply,Polynomial.eval_finsetSum] at same
    rw [← same,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,eval_rename,show b ∘ Fin.succ = x from rfl,e i _ hx,Polynomial.eval_mul,
      Polynomial.eval_C,formula,show Q i = _ from rfl,substitute]

lemma polynomial (h : (Fin d → ℂ) → ℂ) (D : ℕ) (b : Fin d → ℂ)
    (line : ∀ᶠ x in 𝓝 b, ∀ v, ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t p = h (x + t • v)) :
    ∃ P : MvPolynomial (Fin d) ℂ, ∀ x, eval x P = h x := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp line
  let V := fun i => ball (b i) r
  have cond (x : Fin d → ℂ) : (∀ i, x i ∈ V i) ↔ dist x b < r := by
    rw [dist_eq_norm_sub,pi_norm_lt_iff hr]
    simp [V,dist_eq_norm_sub]
  obtain ⟨P,e⟩ := box D d V b (fun _ => ball_mem_nhds _ hr) h
    (fun x hx => hr' ((cond x).mp hx))
  refine ⟨P,fun x => ?_⟩
  let v := x-b
  obtain ⟨p,_,hp⟩ := line.self_of_nhds v
  have eq : ray b v P = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0 : ℂ)
    have ct : Continuous (fun t : ℂ => b + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [ct.continuousAt.preimage_mem_nhds
      (show ball b r ∈ 𝓝 (b + (0 : ℂ) • v) by simpa using ball_mem_nhds b hr)] with t ht
    change Polynomial.eval t (ray b v P) = Polynomial.eval t p
    rw [eval_ray,hp,e _ ((cond _).mpr ht)]
  have g := hp 1
  rw [← eq,eval_ray] at g
  simpa [v] using g

end LineTest
namespace LineTest
open MvPolynomial
variable {d : ℕ}

lemma power_bound (p : MvPolynomial (Fin d) ℂ) :
    ∃ D : ℕ, ∀ (b v : Fin d → ℂ), ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℂ,
      1 ≤ ‖t‖ → ‖eval (b + t • v) p‖ ≤ K * ‖t‖^D := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun _ _ => ⟨‖c‖,norm_nonneg _,fun _ _ => by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨m+n,fun b v => ?_⟩
    obtain ⟨M,nm,bm⟩ := hm b v
    obtain ⟨N,nn,bn⟩ := hn b v
    refine ⟨M+N,add_nonneg nm nn,fun t ht => ?_⟩
    rw [map_add,add_mul]
    apply (norm_add_le _ _).trans
    exact add_le_add ((bm t ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) nm))
      ((bn t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) nn))
  | mul_X p i hp =>
    obtain ⟨m,hm⟩ := hp
    refine ⟨m+1,fun b v => ?_⟩
    obtain ⟨M,nm,bm⟩ := hm b v
    refine ⟨M*(‖b i‖+‖v i‖),by positivity,fun t ht => ?_⟩
    rw [map_mul,norm_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ,
      mul_mul_mul_comm M]
    apply mul_le_mul (bm t ht) _ (by positivity) (by positivity)
    apply (norm_add_le _ _).trans
    rw [norm_mul,add_mul,mul_comm ‖v i‖]
    exact add_le_add
      (le_mul_of_one_le_right (norm_nonneg _) ht) (le_refl _)

lemma sum_bound (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial (Fin d) ℂ) :
    ∃ D : ℕ, ∀ (b v : Fin d → ℂ), ∃ K : ℝ, ∀ t : ℂ, 1 ≤ ‖t‖ →
      (∑ i ∈ Finset.range (p.natDegree+1), ‖eval (b + t • v) (q*p.coeff i)‖) ≤ K * ‖t‖^D := by
  let S := Finset.range (p.natDegree+1)
  choose D hD using fun i => power_bound (q*p.coeff i)
  refine ⟨∑ i ∈ S, D i,fun b v => ?_⟩
  choose K nK hK using fun i => hD i b v
  refine ⟨∑ i ∈ S, K i,fun t ht => ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact (hK i t ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (Finset.single_le_sum (fun i _ => Nat.zero_le (D i)) hi)) (nK i))

end LineTest

namespace LineTest
open MvPolynomial
variable {d : ℕ}

lemma on_line (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial (Fin d) ℂ)
    (f : (Fin d → ℂ) → ℂ)
    (cf : ∀ x, eval x q ≠ 0 → ContinuousAt f x)
    (eq : ∀ x, eval x q ≠ 0 → Polynomial.eval₂ (eval x) (f x) p = 0)
    (b v : Fin d → ℂ) (qb : eval b q ≠ 0) (pb : eval b p.leadingCoeff ≠ 0)
    (D : ℕ) (K : ℝ) (bound : ∀ t : ℂ, 1 ≤ ‖t‖ →
      (∑ i ∈ Finset.range (p.natDegree+1), ‖eval (b + t • v) (q*p.coeff i)‖) ≤ K * ‖t‖^D) :
    ∃ r : Polynomial ℂ, r.natDegree ≤ D ∧ ∀ t : ℂ,
      Polynomial.eval t r = eval (b + t • v) q *
        (eval (b + t • v) p.leadingCoeff * f (b + t • v)) := by
  let z := fun t : ℂ => b + t • v
  have ct : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  let ψ := ray b v
  have nz (A) (n : eval b A ≠ 0) : ψ A ≠ 0 := by
    intro h
    have e := eval_ray b v A 0
    rw [show ray b v A = 0 from h,Polynomial.eval_zero,zero_smul,add_zero] at e
    exact n e.symm
  have lc : (p.map ψ).leadingCoeff = ψ p.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ (nz _ pb)
  have np : p.map ψ ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mp (by rw [lc]; exact nz _ pb)
  have em (t) : (Polynomial.evalRingHom t).comp ψ = eval (z t) :=
    RingHom.ext fun A => eval_ray b v A t
  have c (t) (h : Polynomial.eval t (ψ q) ≠ 0) : ContinuousAt (f ∘ z) t :=
    (cf _ (by rwa [← show Polynomial.eval t (ψ q) = eval (z t) q from eval_ray b v q t])).comp
      ct.continuousAt
  have e (t) (h : Polynomial.eval t (ψ q) ≠ 0) :
      PlaneRoot.atXY t ((f ∘ z) t) (p.map ψ) = 0 := by
    change Polynomial.eval₂ (Polynomial.evalRingHom t) (f (z t)) (p.map ψ) = 0
    rw [Polynomial.eval₂_map,em]
    exact eq _ (by rwa [← show Polynomial.eval t (ψ q) = eval (z t) q from eval_ray b v q t])
  obtain ⟨df,H⟩ := PlaneRoot.extend (p.map ψ) np (ψ q) (nz _ qb) (f ∘ z) c e
  obtain ⟨r,dr,er⟩ := PlaneRoot.entire_polynomial _ df D K (fun t ht => (H t).trans (by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero ψ (nz _ pb)]
    apply le_trans _ (bound t ht)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.coeff_map,← map_mul]
    exact congrArg norm (eval_ray b v _ t)))
  refine ⟨r,dr,fun t => ?_⟩
  rw [er,lc]
  simp only [ψ,eval_ray,Function.comp_apply,z]

/-- Continuous algebraic functions on a complex Euclidean open
containing a principal Zariski open admit a single quotient formula
whose denominator is nowhere zero on the specified open. -/
theorem affine_root_regular (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ)
    (op : IsOpen U) (big : ∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧
       ∀ x, eval x q ≠ 0 → x ∈ U)
    (cf : ContinuousOn f U)
    (root : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
       eval (Fin.cons (f x) x) P = 0) :
    ∃ A B : MvPolynomial (Fin d) ℂ, ∀ x ∈ U, eval x B ≠ 0 ∧ eval x A = eval x B * f x := by
  obtain ⟨q,nq,mem⟩ := big
  obtain ⟨P,nP,zero⟩ := root
  let p := finSuccEquiv ℂ d P
  have np : p ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℂ d).injective).mpr nP
  have eq (x) (n : eval x q ≠ 0) : Polynomial.eval₂ (eval x) (f x) p = 0 := by
    have e := zero x (mem _ n)
    rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map] at e
    exact e
  have ct (x) (n : eval x q ≠ 0) : ContinuousAt f x :=
    (cf x (mem _ n)).continuousAt (op.mem_nhds (mem _ n))
  let h := fun x => eval x q * (eval x p.leadingCoeff * f x)
  let B := q * p.leadingCoeff
  have nb : B ≠ 0 := mul_ne_zero nq (Polynomial.leadingCoeff_ne_zero.mpr np)
  obtain ⟨b,_,ne⟩ := LocalRegular.dominant_nonzero (s := univ) ⟨0,univ_mem⟩ nb
  obtain ⟨D,k⟩ := sum_bound p q
  have all : ∀ᶠ x in 𝓝 b, ∀ v, ∃ r : Polynomial ℂ, r.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t r = h (x + t • v) := by
    filter_upwards [B.continuous_eval.continuousAt.eventually_ne ne] with x nx
    intro v
    rw [show B = q * p.leadingCoeff from rfl,map_mul,mul_ne_zero_iff] at nx
    obtain ⟨K,hK⟩ := k x v
    exact on_line p q f ct eq x v nx.1 nx.2 D K hK
  obtain ⟨A,hA⟩ := polynomial h D b all
  apply LocalRegular.affine_regular d U f op cf
  refine ⟨A,B,nb,fun x _ => ?_⟩
  rw [hA,show B = q*p.leadingCoeff from rfl,map_mul,mul_assoc]

end LineTest

theorem scalarRegularity : FiniteDescent.H1 := by
  intro d U f op big cf root z hz
  obtain ⟨A,B,h⟩ := LineTest.affine_root_regular d U f op big cf root
  exact ⟨A,B,(h z hz).1,fun x hx => (h x hx).2⟩
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ConeFacts
open MvPolynomial

theorem projection_algebraic {m a : ℕ} {X : Set (HSpace m)} (sx : CompactCharted m a X)
    (L : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ)) :
    let T := {x : Fin (m+1) → ℂ | x ≠ 0 ∧ projPt x ∈ X}
    ∀ A : MvPolynomial (Fin (m+1)) ℂ,
      ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        eval (Fin.cons (eval x A) (L x)) P = 0 := by
  intro T A
  let V := EuclideanSpace ℂ (Fin (m+1) × Fin (0+1))
  let w : Fin (0+1) → ℂ := 1
  have nw : w ≠ 0 := one_ne_zero
  let F : C(HSpace m,HSpace 0) := ContinuousMap.const _ (projPt w)
  let D := {v : V | ∃ x ∈ X,
    ∃ (z : Fin (m+1) → ℂ) (t : Fin (0+1) → ℂ), z ≠ 0 ∧ t ≠ 0 ∧
      projPt z = x ∧ projPt t = F x ∧ ∀ i, v i = z i.1 * t i.2}
  obtain ⟨_,r,g,dg,bounds,cover⟩ := chartCover m 0 a X F sx
    (fun _ _ _ _ _ => ⟨fun _ => w,differentiableAt_const _,Eventually.of_forall fun _ => ⟨nw,rfl⟩⟩)
  have samples := samplingBound _ D a r g dg bounds cover
  have rel := coneDependence _ D a samples
  let R := MvPolynomial (Fin (a+1)) ℂ
  let l := fun t : T => L t.val
  let : Algebra R (T → ℂ) := (table l).toAlgebra
  let S := Subalgebra.algebraicClosure R (T → ℂ)
  let U := table (fun t : T => t.val)
  have coord (i : Fin (m+1)) : U (MvPolynomial.X i) ∈ S := by
    let row : V →L[ℂ] (Fin (m+1) → ℂ) := ContinuousLinearMap.pi fun j => EuclideanSpace.proj (j,0)
    let p : Fin (a+1) → (Fin (a+1) → ℂ) →L[ℂ] ℂ := fun j => ContinuousLinearMap.proj j
    let M : Fin (a+2) → V →L[ℂ] ℂ :=
      Fin.cons (EuclideanSpace.proj (i,0)) (fun j => (p j).comp (L.comp row))
    obtain ⟨P,ne,zero⟩ := rel M
    apply (root_iff _ (R := R)).mp
    apply (table_roots l _).mpr
    refine ⟨P,ne,?_⟩
    intro x
    let v : V := WithLp.toLp 2 (fun jk => x.val jk.1)
    have h : v ∈ D := ⟨projPt x.val,x.property.2,x.val,w,x.property.1,nw,rfl,rfl,
      fun _ => (mul_one _).symm⟩
    have read : (fun j => M j v) = Fin.cons (α := fun _ => ℂ) (U (MvPolynomial.X i) x) (l x) := by
      funext j
      cases j using Fin.cases with
      | zero =>
        dsimp only [M,Fin.cons_zero]
        exact (eval_X (f := x.val) i).symm
      | succ j =>
        dsimp only [M,Fin.cons_succ]
        rfl
    rw [← read]
    exact zero v h
  have mem : U A ∈ S := by
    induction A using MvPolynomial.induction_on with
    | C c =>
      have e : U (C c) = algebraMap R (T → ℂ) (C c) :=
        funext fun t => (eval_C (f := t.val) c).trans (eval_C (f := l t) c).symm
      rw [e]
      exact S.algebraMap_mem _
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul_X x i hx => rw [map_mul]; exact S.mul_mem hx (coord i)
  obtain ⟨P,nP,h⟩ := (table_roots l (U A)).mp ((root_iff _ (R := R)).mpr mem)
  exact ⟨P,nP,fun x hx => h ⟨x,hx⟩⟩

end ConeFacts
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
open MvPolynomial
variable {m a : ℕ} {X : Set (HSpace m)}
abbrev V (n : ℕ) := Fin (n+1) → ℂ
abbrev R (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
def cone (X : Set (HSpace m)) : Set (V m) := {x | x ≠ 0 ∧ projPt x ∈ X}

lemma poly (sx : CompactCharted m a X) (L : V m →L[ℂ] V a) (A : R m) :
    ∃ F : Polynomial (R a), F ≠ 0 ∧ ∀ x ∈ cone X,
      (F.map (eval (L x))).eval (eval x A) = 0 := by
  obtain ⟨P,hP,h⟩ := ConeFacts.projection_algebraic sx L A
  refine ⟨finSuccEquiv ℂ (a+1) P, (map_ne_zero_iff _ (finSuccEquiv ℂ (a+1)).injective).mpr hP, ?_⟩
  intro x hx
  have t := h x hx
  rw [MvPolynomial.eval_eq_eval_mv_eval'] at t
  exact t

lemma finite (sx : CompactCharted m a X) (L : V m →L[ℂ] V a) :
    ∃ q : R a, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 → {x ∈ cone X | L x = y}.Finite := by
  classical
  choose F ne h using fun i => poly sx L (MvPolynomial.X i)
  refine ⟨∏ i, (F i).leadingCoeff, Finset.prod_ne_zero_iff.mpr (fun i _ =>
    Polynomial.leadingCoeff_ne_zero.mpr (ne i)), ?_⟩
  intro y hy
  rw [map_prod, Finset.prod_ne_zero_iff] at hy
  let S := fun i => (↑((F i).map (eval y)).roots.toFinset : Set ℂ)
  refine (Set.Finite.pi' (t := fun i => S i) (fun i => Finset.finite_toSet _)).subset ?_
  rintro x ⟨hx,rfl⟩ i
  have z : (F i).map (eval (L x)) ≠ 0 := by
    intro he
    apply hy i (Finset.mem_univ i)
    unfold Polynomial.leadingCoeff
    rw [← Polynomial.coeff_map, he, Polynomial.coeff_zero]
  have eq := h i x hx
  rw [eval_X] at eq
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots z).mpr eq)

lemma avoid (sx : CompactCharted m a X) (L : V m →L[ℂ] V a) (A : R m)
    (dense : cone X ⊆ closure {x ∈ cone X | eval x A ≠ 0}) :
    ∃ q : R a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (L x) q ≠ 0 → eval x A ≠ 0 := by
  obtain ⟨F,nF,hF⟩ := poly sx L A
  obtain ⟨G,hG,g⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nF 0
  rw [map_zero,sub_zero] at hG g
  refine ⟨G.coeff 0, mt Polynomial.X_dvd_iff.mpr g, ?_⟩
  let f := fun x => (G.map (eval (L x))).eval (eval x A)
  have cont : Continuous f := by
    simp only [f, Polynomial.eval_map,Polynomial.eval₂_eq_sum_range]
    apply continuous_finsetSum
    intro i _
    exact ((continuous_eval _).comp L.continuous).mul ((continuous_eval A).pow i)
  have sub : closure {x ∈ cone X | eval x A ≠ 0} ⊆ {x | f x = 0} := by
    apply closure_minimal _ (isClosed_eq cont continuous_const)
    rintro x ⟨hx,hn⟩
    have t := hF x hx
    rw [hG,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at t
    exact (mul_eq_zero.mp t).resolve_left (pow_ne_zero _ hn)
  intro x hx hq hz
  have e : f x = 0 := sub (dense hx)
  unfold f at e
  rw [hz,Polynomial.eval_zero_map,← Polynomial.coeff_zero_eq_eval_zero] at e
  exact hq e

theorem finite_good (sx : CompactCharted m a X) (L : V m →L[ℂ] V a) (A : R m)
    (dense : cone X ⊆ closure {x ∈ cone X | eval x A ≠ 0}) :
    ∃ q : R a, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 →
      {x ∈ cone X | L x = y}.Finite ∧ ∀ x ∈ cone X, L x = y → eval x A ≠ 0 := by
  obtain ⟨r,nr,hr⟩ := finite sx L
  obtain ⟨s,ns,hs⟩ := avoid sx L A dense
  refine ⟨r*s,mul_ne_zero nr ns,?_⟩
  intro y hy
  rw [map_mul,mul_ne_zero_iff] at hy
  exact ⟨hr y hy.1,fun x hx e => hs x hx (e.symm ▸ hy.2)⟩
end GenericFiber
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture GraphAtlas
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

lemma closed_full (sx : CompactCharted m a X) : IsClosed (insert 0 (cone X)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have nz : x ≠ 0 := fun e => hx (Or.inl e)
  have cp : ContinuousAt projPt x := by
    apply continuousAt_pi.mpr
    intro ij
    exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
      (continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)
  have out : projPt x ∈ Xᶜ := fun h => hx (Or.inr ⟨nz,h⟩)
  filter_upwards [cp.preimage_mem_nhds (sx.1.isClosed.isOpen_compl.mem_nhds out),
    isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({0} : Set (V m))ᶜ from nz)] with z hz hn
  rintro (e|h)
  · exact hn e
  · exact hz h.2

lemma coercive (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ cone X, c * ‖x‖ ≤ ‖L x‖ := by
  let K := sphere (0 : V m) 1 ∩ insert 0 (cone X)
  have compact : IsCompact K := (isCompact_sphere _ _).inter_right (closed_full sx)
  have normed : ∀ x ∈ cone X, (‖x‖ : ℂ)⁻¹ • x ∈ K := by
    intro x hx
    have hn := norm_ne_zero_iff.mpr hx.1
    have nc : (‖x‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
    refine ⟨?_,Or.inr ⟨smul_ne_zero nc hx.1,?_⟩⟩
    · rw [mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
    · rw [projPt_smul _ nc]
      exact hx.2
  by_cases h : K.Nonempty
  · obtain ⟨z,hz,minz⟩ := compact.exists_isMinOn h L.continuous.norm.continuousOn
    have nz : z ≠ 0 := by
      intro e
      have t := hz.1
      rw [e,mem_sphere,dist_self] at t
      exact zero_ne_one t
    refine ⟨‖L z‖,norm_pos_iff.mpr (ker z (hz.2.resolve_left nz)),?_⟩
    intro x hx
    have t : ‖L z‖ ≤ ‖L ((‖x‖ : ℂ)⁻¹ • x)‖ := minz (normed x hx)
    rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_eq_div] at t
    exact (le_div_iff₀ (norm_pos_iff.mpr hx.1)).mp t
  · exact ⟨1,one_pos,fun x hx => False.elim (h ⟨_,normed x hx⟩)⟩

theorem no_escape (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (W : Set (V m)) (oW : IsOpen W) (hit : ∀ x ∈ cone X, L x = y → x ∈ W) :
    ∀ᶠ v in 𝓝 y, ∀ x ∈ cone X, L x = v → x ∈ W := by
  obtain ⟨c,hc,b⟩ := coercive sx L ker
  let B := ‖y‖ + 1
  let K := closedBall (0 : V m) (B/c) ∩ insert 0 (cone X) ∩ Wᶜ
  have compact : IsCompact K :=
    ((isCompact_closedBall _ _).inter_right (closed_full sx)).inter_right oW.isClosed_compl
  have out : y ∈ (L '' K)ᶜ := by
    rintro ⟨x,⟨⟨_,hx⟩,hw⟩,eq⟩
    rcases hx with h|h
    · exact ny (eq.symm.trans (h ▸ map_zero L))
    · exact hw (hit x h eq)
  filter_upwards [(compact.image L.continuous).isClosed.isOpen_compl.mem_nhds out,
    continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖y‖ < B by unfold B; linarith))]
    with v hv hnorm
  intro x hx e
  by_contra hn
  apply hv
  refine ⟨x,⟨⟨?_,Or.inr hx⟩,hn⟩,e⟩
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm]
  exact (b x hx).trans ((congrArg norm e).le.trans (le_of_lt hnorm))

end GenericFiber
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}
def fiber (X : Set (HSpace m)) (L : V m →L[ℂ] V a) (y : V a) :=
  {x ∈ cone X | L x = y}

def branch (X : Set (HSpace m)) (L : V m →L[ℂ] V a) (y : V a) (x : V m) :=
  ∃ g : V a → V m, ContinuousAt g y ∧ g y = x ∧
    (∀ᶠ v in 𝓝 y, g v ∈ cone X ∧ L (g v) = v) ∧
    (∀ᶠ t in 𝓝 x, t ∈ cone X → g (L t) = t)

theorem sheets (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (fin : (fiber X L y).Finite)
    (br : ∀ x ∈ fiber X L y, branch X L y x) :
    ∃ g : fiber X L y → V a → V m,
      (∀ i, ContinuousAt (g i) y ∧ g i y = i.val) ∧
      ∀ᶠ v in 𝓝 y, Function.Injective (fun i => g i v) ∧
        range (fun i => g i v) = fiber X L v := by
  classical
  let I := ↥(fiber X L y)
  let : Fintype I := fin.fintype
  choose g cg eq fg inv using fun i : I => br i.val i.property
  refine ⟨g, fun i => ⟨cg i,eq i⟩, ?_⟩
  let W := ⋃ i : I, interior {t | t ∈ cone X → g i (L t) = t}
  have hit : ∀ x ∈ cone X, L x = y → x ∈ W := by
    intro x hx e
    let i : I := ⟨x,hx,e⟩
    exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr (inv i)⟩
  have inj : ∀ᶠ v in 𝓝 y, ∀ i j : I, i ≠ j → g i v ≠ g j v := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne => False.elim (ne e)
    have ne : g i y ≠ g j y := by rw [eq,eq]; exact fun t => e (Subtype.ext t)
    filter_upwards [((cg i).ne_iff_eventually_ne (cg j)).mp ne] with v hv
    exact fun _ => hv
  filter_upwards [inj,eventually_all.mpr fg,no_escape sx L ker ny W
    (isOpen_iUnion fun _ => isOpen_interior) hit] with v hi hf he
  refine ⟨fun i j t => Classical.byContradiction fun n => hi i j n t,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact hf i
  · rintro ⟨hx,e⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (he x hx e)
    have h : g i (L x) = x := interior_subset hi hx
    exact ⟨i,e ▸ h⟩
end GenericFiber
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

lemma matching {r : ℕ} (f g : Fin r → V m)
    (fi : Function.Injective f) (_gi : Function.Injective g) (h : range f = range g) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, g (σ i) = f i := by
  classical
  choose σ s using fun i => show ∃ j, g j = f i from (show f i ∈ range g by rw [← h]; exact mem_range_self i)
  have inj : Function.Injective σ := fun i j e => fi ((s i).symm.trans ((congrArg g e).trans (s j)))
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj),s⟩

theorem globalize (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {U : Set (V a)} (oU : IsOpen U) (cU : IsPreconnected U)
    {z : V a} (hz : z ∈ U) (nz : ∀ y ∈ U, y ≠ 0)
    (fin : ∀ y ∈ U, (fiber X L y).Finite)
    (br : ∀ y ∈ U, ∀ x ∈ fiber X L y, branch X L y x) :
    ∃ (r : ℕ) (g : V a → Fin r → V m),
      (∀ y ∈ U, Function.Injective (g y) ∧ range (g y) = fiber X L y) ∧
      (∀ y ∈ U, ∃ σ : V a → Equiv.Perm (Fin r),
        ∀ i, ContinuousAt (fun v => g v (σ v i)) y) := by
  classical
  let n := fun y => Nat.card (fiber X L y)
  have ct : ContinuousOn n U := by
    intro y hy
    obtain ⟨g,_,h⟩ := sheets sx L ker (nz y hy) (fin y hy) (br y hy)
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := n y)).congr_of_eventuallyEq
    filter_upwards [h] with v hv
    change Nat.card (fiber X L v) = Nat.card (fiber X L y)
    rw [← hv.2]
    exact (Nat.card_congr (Equiv.ofInjective _ hv.1)).symm
  let r := n z
  have eqv : ∀ y ∈ U, Nonempty (Fin r ≃ fiber X L y) := by
    intro y hy
    let : Finite (fiber X L y) := (fin y hy).to_subtype
    have e : r = Nat.card (fiber X L y) := cU.constant ct hz hy
    rw [e]
    exact ⟨(Finite.equivFin _).symm⟩
  let e := fun y hy => Classical.choice (eqv y hy)
  let g : V a → Fin r → V m := fun y i => if h : y ∈ U then (e y h i).val else 0
  have spec : ∀ y ∈ U, Function.Injective (g y) ∧ range (g y) = fiber X L y := by
    intro y hy
    have eg : g y = fun i => (e y hy i).val := by funext i; simp only [g,hy, ↓reduceDIte]
    rw [eg]
    refine ⟨Subtype.val_injective.comp (e y hy).injective,Set.ext fun x => ⟨?_,?_⟩⟩
    · rintro ⟨i,rfl⟩
      exact (e y hy i).property
    · intro h
      exact ⟨(e y hy).symm ⟨x,h⟩,congrArg Subtype.val ((e y hy).apply_symm_apply _)⟩
  refine ⟨r,g,spec,?_⟩
  intro y hy
  obtain ⟨f,cf,hf⟩ := sheets sx L ker (nz y hy) (fin y hy) (br y hy)
  let p := fun v i => f (e y hy i) v
  have loc : ∀ᶠ v in 𝓝 y, ∃ σ : Equiv.Perm (Fin r), ∀ i, g v (σ i) = p v i := by
    filter_upwards [hf,oU.mem_nhds hy] with v hv hu
    apply matching _ _ (hv.1.comp (e y hy).injective) (spec v hu).1
    rw [(spec v hu).2,← hv.2]
    exact (e y hy).surjective.range_comp (fun i => f i v)
  choose σ hσ using fun v => show ∃ σ : Equiv.Perm (Fin r),
      (∃ τ : Equiv.Perm (Fin r), ∀ i, g v (τ i) = p v i) → ∀ i, g v (σ i) = p v i from by
    by_cases b : ∃ τ : Equiv.Perm (Fin r), ∀ i, g v (τ i) = p v i
    · exact ⟨b.choose,fun _ => b.choose_spec⟩
    · exact ⟨1,fun h => (b h).elim⟩
  refine ⟨σ,fun i => (cf (e y hy i)).1.congr_of_eventuallyEq ?_⟩
  filter_upwards [loc] with v hv
  exact hσ v hv i
end GenericFiber
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas MvPolynomial
namespace ConeDomain
variable {a m : ℕ} {X : Set (HSpace m)}

def cone (X : Set (HSpace m)) : Set (Fin (m+1) → ℂ) := {x | x ≠ 0 ∧ projPt x ∈ X}

lemma chart (sx : CompactCharted m a X) {z : HSpace m} (hz : z ∈ X) :
    ∃ (u : HChartSpace a) (ε : ℝ) (g : HChartSpace a → Fin (m+1) → ℂ),
      HolLiftInto X (ball u ε) g ∧
      ∀ᶠ y in 𝓝 z, y ∈ X → ∃ t ∈ ball u ε, projPt (g t) = y := by
  obtain ⟨W,V,g,h,hg,op,hv,im,inv,e,_⟩ := sx.2.2 z hz
  have hw : h z ∈ W := by
    obtain ⟨x,hx,rfl⟩ := (show z ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨hz,hv⟩)
    rwa [e x hx]
  obtain ⟨ε,hε,sub⟩ := isOpen_iff.mp hg.1 _ hw
  have ret := eventually_nhdsWithin_iff.mp
    ((inv z ⟨hz,hv⟩).tendsto.eventually (show ∀ᶠ y in 𝓝 (h z), y ∈ ball (h z) ε from ball_mem_nhds _ hε))
  refine ⟨h z,ε,g,⟨isOpen_ball,hg.2.1.mono sub,fun x hx => hg.2.2 x (sub hx)⟩,?_⟩
  filter_upwards [ret,op.mem_nhds hv] with y hy vy xy
  obtain ⟨u,hu,eu⟩ := (show y ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨xy,vy⟩)
  refine ⟨u,?_,eu⟩
  have hh := hy ⟨xy,vy⟩
  rwa [← eu,e u hu] at hh

lemma diff_eval (B : MvPolynomial (Fin (m+1)) ℂ) :
    Differentiable ℂ (fun x => eval x B) := by
  induction B using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add x y dx dy => simp only [map_add]; exact dx.add dy
  | mul_X x i dx => simp only [map_mul,eval_X]; exact dx.mul (differentiable_apply i)

lemma continue_ball {u v y : HChartSpace a} {ε : ℝ}
    {f : HChartSpace a → ℂ} (df : DifferentiableOn ℂ f (ball u ε))
    (hv : v ∈ ball u ε) (hy : y ∈ ball u ε) (h : ∀ᶠ x in 𝓝 v, f x = 0) :
    f y = 0 := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight (y-v)
  let l := fun t => v + L t
  let U := l ⁻¹' ball u ε
  have dl : Differentiable ℂ l := (differentiable_const v).add L.differentiable
  have o : IsOpen U := isOpen_ball.preimage dl.continuous
  have cv : Convex ℝ U := by
    let A : ℂ →ᵃ[ℝ] HChartSpace a :=
      (AffineMap.const ℝ ℂ v) + ((L.restrictScalars ℝ).toLinearMap.toAffineMap)
    exact (convex_ball u ε).affine_preimage A
  have e : l 0 = v := by simp [l]
  have r : l 1 = y := by simp [l,L]
  have hu : (0 : ℂ) ∈ U := show l 0 ∈ ball u ε by rwa [e]
  have hy' : (1 : ℂ) ∈ U := show l 1 ∈ ball u ε by rwa [r]
  have d : DifferentiableOn ℂ (f ∘ l) U := df.comp dl.differentiableOn (fun _ h => h)
  have b : (f ∘ l) =ᶠ[𝓝 0] fun _ => 0 :=
    (dl.continuous.tendsto 0).eventually (show ∀ᶠ y in 𝓝 (l 0), f y = 0 by rwa [e])
  have z := (d.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      cv.isPreconnected hu b hy'
  simpa only [Function.comp_apply,r] using z

def vanishes (B : MvPolynomial (Fin (m+1)) ℂ) (x : HSpace m) : Prop :=
  ∀ z, z ≠ 0 → projPt z = x → eval z B = 0

lemma unique_chart {u v : HChartSpace a} {ε : ℝ} {g : HChartSpace a → Fin (m+1) → ℂ}
    (hg : HolLiftInto X (ball u ε) g)
    {B : MvPolynomial (Fin (m+1)) ℂ} (hv : v ∈ ball u ε)
    (h : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t))) :
    ∀ y ∈ ball u ε, vanishes B (projPt (g y)) := by
  intro y hy z nz ez
  obtain ⟨c,nc,rfl⟩ := proportional nz (hg.2.2 y hy).1 ez
  have d : DifferentiableOn ℂ (fun t => eval (c • g t) B) (ball u ε) :=
    (diff_eval B).comp_differentiableOn (hg.2.1.const_smul c)
  apply continue_ball d hv hy
  filter_upwards [h,hg.1.mem_nhds hv] with t ht htm
  exact ht _ (smul_ne_zero nc (hg.2.2 t htm).1) (projPt_smul _ nc)

def region (X : Set (HSpace m)) (B : MvPolynomial (Fin (m+1)) ℂ) :=
  {x | ∀ᶠ y in 𝓝 x, y ∈ X → vanishes B y}

lemma region_all (sx : CompactCharted m a X) {B : MvPolynomial (Fin (m+1)) ℂ}
    (non : (X ∩ region X B).Nonempty) : X ⊆ region X B := by
  have op : IsOpen (region X B) := isOpen_setOfPred_eventually_nhds
  have closed : X ∩ closure (X ∩ region X B) ⊆ region X B := by
    rintro x ⟨hx,cl⟩
    obtain ⟨u,ε,g,hg,near⟩ := chart sx hx
    obtain ⟨y,hy,xy,ry⟩ := mem_closure_iff_nhds.mp cl _ near
    obtain ⟨v,hv,ev⟩ := hy xy
    have cv := (chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hv)) (hg.2.2 v hv).1).continuousAt
    have loc : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t)) := by
      have rv : projPt (g v) ∈ region X B := ev.symm ▸ ry
      filter_upwards [cv.eventually (show ∀ᶠ z in 𝓝 (projPt (g v)), z ∈ X → vanishes B z from rv),
        hg.1.mem_nhds hv] with t ht hu
      exact ht (hg.2.2 t hu).2
    change ∀ᶠ y in 𝓝 x, y ∈ X → vanishes B y
    filter_upwards [near] with w hw xw
    obtain ⟨t,ht,rfl⟩ := hw xw
    exact unique_chart hg hv loc t ht
  intro x hx
  by_contra nh
  let V := (closure (X ∩ region X B))ᶜ
  have sub : X ⊆ region X B ∪ V := fun y hy => or_iff_not_imp_right.mpr
    (fun ny => closed ⟨hy,not_not.mp ny⟩)
  obtain ⟨y,hy,ry,ny⟩ := sx.2.1.2 _ _ op isClosed_closure.isOpen_compl sub non
    ⟨x,hx,fun h => nh (closed ⟨hx,h⟩)⟩
  exact ny (subset_closure ⟨hy,ry⟩)

lemma lift_vanish {z : Fin (m+1) → ℂ} (hz : z ∈ cone X)
    {B : MvPolynomial (Fin (m+1)) ℂ} (h : ∀ᶠ w in 𝓝 z, w ∈ cone X → eval w B = 0) :
    vanishes B (projPt z) := by
  intro w nw ew
  obtain ⟨c,_,rfl⟩ := proportional nw hz.1 ew
  let L := fun t : ℂ => t • z
  have d : Differentiable ℂ L := ((ContinuousLinearMap.id ℂ ℂ).smulRight z).differentiable
  have e : L 1 = z := one_smul _ _
  have zero : (fun t => eval (L t) B) =ᶠ[𝓝 1] fun _ => 0 := by
    have loc : ∀ᶠ w in 𝓝 (L 1), w ∈ cone X → eval w B = 0 := by rwa [e]
    filter_upwards [(d.continuous.tendsto 1).eventually loc,
      (continuousAt_id (x := (1 : ℂ))).eventually_ne one_ne_zero] with t ht nt
    exact ht ⟨smul_ne_zero nt hz.1,(projPt_smul z nt).symm ▸ hz.2⟩
  have a := (((diff_eval B).comp d).differentiableOn.analyticOnNhd isOpen_univ)
  exact a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ 1) zero (mem_univ c)

lemma propagate (sx : CompactCharted m a X) {z : Fin (m+1) → ℂ} (hz : z ∈ cone X)
    {B : MvPolynomial (Fin (m+1)) ℂ} (h : ∀ᶠ w in 𝓝 z, w ∈ cone X → eval w B = 0) :
    ∀ w ∈ cone X, eval w B = 0 := by
  obtain ⟨u,ε,g,hg,near⟩ := chart sx hz.2
  obtain ⟨v,hv,ev⟩ := near.self_of_nhds hz.2
  obtain ⟨c,nc,ec⟩ := proportional hz.1 (hg.2.2 v hv).1 ev.symm
  have cg : ContinuousAt (fun y => c • g y) v :=
    (hg.2.1.differentiableAt (hg.1.mem_nhds hv)).continuousAt.const_smul c
  have loc : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t)) := by
    have ss := h.eventually_nhds
    rw [ec] at ss
    filter_upwards [cg.eventually ss,hg.1.mem_nhds hv] with t ht hu
    rw [← projPt_smul (g t) nc]
    exact lift_vanish ⟨smul_ne_zero nc (hg.2.2 t hu).1,(projPt_smul _ nc).symm ▸ (hg.2.2 t hu).2⟩ ht
  have mem : projPt z ∈ region X B := by
    change ∀ᶠ y in 𝓝 (projPt z), y ∈ X → vanishes B y
    filter_upwards [near] with w hw xw
    obtain ⟨t,ht,rfl⟩ := hw xw
    exact unique_chart hg hv loc t ht
  intro w hw
  have r : ∀ᶠ y in 𝓝 (projPt w), y ∈ X → vanishes B y := region_all sx ⟨_,hz.2,mem⟩ hw.2
  exact r.self_of_nhds hw.2 w hw.1 rfl

theorem cone_domain (sx : CompactCharted m a X)
    (A B : MvPolynomial (Fin (m+1)) ℂ)
    (h : ∀ x ∈ cone X, eval x A * eval x B = 0) :
    (∀ x ∈ cone X, eval x A = 0) ∨ (∀ x ∈ cone X, eval x B = 0) := by
  by_cases ha : ∀ x ∈ cone X, eval x A = 0
  · exact Or.inl ha
  push Not at ha
  obtain ⟨z,hz,nz⟩ := ha
  right
  apply propagate sx hz
  filter_upwards [A.continuous_eval.continuousAt.eventually_ne nz] with x nx hx
  exact (mul_eq_zero.mp (h x hx)).resolve_left nx

theorem cone_density (sx : CompactCharted m a X) {B : MvPolynomial (Fin (m+1)) ℂ}
    (non : ∃ x ∈ cone X, eval x B ≠ 0) :
    cone X ⊆ closure {x | x ∈ cone X ∧ eval x B ≠ 0} := by
  obtain ⟨x,hx,nx⟩ := non
  intro z hz
  by_contra nh
  apply nx
  refine propagate sx hz ?_ x hx
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds nh] with t ht h
  exact not_not.mp fun n => ht (subset_closure ⟨h,n⟩)

end ConeDomain
end

section
namespace GoodProjection
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
open MvPolynomial

variable {m d : ℕ}

lemma linear_poly (L : (Fin m → ℂ) →L[ℂ] ℂ) :
    ∃ p : MvPolynomial (Fin m) ℂ, ∀ x, eval x p = L x := by
  let b := Pi.basisFun ℂ (Fin m)
  refine ⟨∑ i, X i * C (L (b i)),fun x => ?_⟩
  have h : ∑ i, x i • b i = x := b.sum_repr x
  have k := congrArg L h
  simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,smul_eq_mul] using k

lemma linear_pull (L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) :
    ∃ F : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin m) ℂ,
      ∀ p x, eval x (F p) = eval (L x) p := by
  choose P h using fun i => linear_poly ((ContinuousLinearMap.proj i).comp L)
  refine ⟨(bind₁ P).toRingHom,fun p x => ?_⟩
  have h' := aeval_bind₁ x P p
  simp only [aeval_eq_eval] at h'
  have e : (fun i => eval x (P i)) = L x := funext fun i => h i x
  rw [e] at h'
  exact h'

lemma dominant_nonzero {s : Set (Fin d → ℂ)} (dom : ∃ b, s ∈ 𝓝 b)
    {q : MvPolynomial (Fin d) ℂ} (ne : q ≠ 0) : ∃ x ∈ s, eval x q ≠ 0 := by
  obtain ⟨b,hb⟩ := dom
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hb
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun i => ball (b i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr))
  intro x hx
  rw [map_zero]
  apply h x
  apply sub
  rw [mem_ball,dist_eq_norm_sub,pi_norm_lt_iff hr]
  intro i
  have hi := hx i (mem_univ _)
  rw [mem_ball,dist_eq_norm_sub] at hi
  exact hi
variable {n : ℕ}
lemma avoids {ι : Type} [Countable ι] (w : ι → Fin (n+1) → ℂ) (nz : ∀ i, w i ≠ 0) :
    ∃ K : (Fin (n+1) → ℂ) →L[ℂ] ℂ, ∀ i, K (w i) ≠ 0 := by
  let ev := fun i => ContinuousLinearMap.apply ℂ ℂ (w i)
  have surj (i) : Function.Surjective (ev i) := by
    obtain ⟨j,hj⟩ : ∃ j, w i j ≠ 0 := by
      by_contra! h
      exact nz i (funext h)
    intro t
    refine ⟨(t / w i j) • ContinuousLinearMap.proj (R := ℂ) j,?_⟩
    exact div_mul_cancel₀ t hj
  have d : Dense (⋂ i, ev i ⁻¹' ({0} : Set ℂ)ᶜ) :=
    dense_iInter_of_isOpen
      (fun i => isClosed_singleton.isOpen_compl.preimage (ev i).continuous)
      (fun i => (dense_compl_singleton (0 : ℂ)).preimage ((ev i).isOpenMap (surj i)))
  obtain ⟨K,hK⟩ := d.nonempty
  exact ⟨K,fun i => mem_iInter.mp hK i⟩


open ConeDomain
variable {a : ℕ} {X : Set (HSpace m)}

/-- A single form distinguishes the members of any countable family
of distinct points. No upper degree bound for the fibre is needed. -/
theorem separates {ι : Type} [Countable ι] (v : ι → Fin (m+1) → ℂ)
    (inj : Function.Injective v) :
    ∃ θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ, Function.Injective (fun i => θ (v i)) := by
  let I := {p : ι × ι // p.1 ≠ p.2}
  obtain ⟨K,h⟩ := avoids (fun p : I => v p.val.1 - v p.val.2)
    (fun p => sub_ne_zero.mpr (inj.ne p.property))
  refine ⟨K,?_⟩
  intro i j e
  by_contra n
  apply h ⟨(i,j),n⟩
  rw [map_sub]
  exact sub_eq_zero.mpr e

theorem separates_set {S : Set (Fin (m+1) → ℂ)} (fin : S.Finite) :
    ∃ θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ, InjOn θ S := by
  let : Countable S := fin.countable.to_subtype
  obtain ⟨θ,h⟩ := separates (fun x : S => x.val) Subtype.val_injective
  exact ⟨θ,fun x hx y hy e => congrArg Subtype.val (@h ⟨x,hx⟩ ⟨y,hy⟩ e)⟩

theorem pull_dense (sx : CompactCharted m a X)
    (M : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
    (dom : ∃ b, M '' cone X ∈ 𝓝 b)
    {V : Set (Fin (a+1) → ℂ)}
    (big : ∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 → y ∈ V) :
    cone X ⊆ closure {x | x ∈ cone X ∧ M x ∈ V} := by
  obtain ⟨q,nq,sub⟩ := big
  obtain ⟨_,⟨x,hx,rfl⟩,n⟩ := dominant_nonzero dom nq
  obtain ⟨F,hF⟩ := linear_pull M
  rw [← hF] at n
  apply (cone_density sx ⟨x,hx,n⟩).trans
  apply closure_mono
  rintro t ⟨ht,ne⟩
  rw [hF] at ne
  exact ⟨ht,sub _ ne⟩

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
abbrev RingOf (a : ℕ) := MvPolynomial (Fin (a+1)) ℂ
abbrev Space (a : ℕ) := Fin (a+1) → ℂ

lemma subst_poly (M : Space m →L[ℂ] Space a) (A : RingOf m)
    (F : Polynomial (RingOf a)) :
    ∃ P : RingOf m, ∀ x, eval x P = (F.map (eval (M x))).eval (eval x A) := by
  obtain ⟨L,e⟩ := linear_pull M
  refine ⟨Polynomial.eval₂ L A F,fun x => ?_⟩
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_pow,e]

theorem simple_relation (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) (A : RingOf m) :
    ∃ (F : Polynomial (RingOf a)) (q : RingOf a), q ≠ 0 ∧
      (∀ x ∈ cone X, (F.map (eval (M x))).eval (eval x A) = 0) ∧
      (∀ x ∈ cone X, eval (M x) q ≠ 0 →
        ((Polynomial.derivative F).map (eval (M x))).eval (eval x A) ≠ 0) := by
  classical
  let Rel := fun n : ℕ => ∃ F : Polynomial (RingOf a), F ≠ 0 ∧ F.natDegree = n ∧
    ∀ x ∈ cone X, (F.map (eval (M x))).eval (eval x A) = 0
  have non : ∃ n, Rel n := by
    obtain ⟨F,hF,e⟩ := GenericFiber.poly sx M A
    exact ⟨_,F,hF,rfl,e⟩
  obtain ⟨F,nF,deg,zero⟩ := Nat.find_spec non
  have pos : F.natDegree ≠ 0 := by
    intro e
    have eq := Polynomial.eq_C_of_natDegree_eq_zero e
    have nz : F.coeff 0 ≠ 0 := fun h => nF (eq.trans (by rw [h,map_zero]))
    obtain ⟨_,⟨x,hx,rfl⟩,ne⟩ := dominant_nonzero dom nz
    apply ne
    have z := zero x hx
    rwa [eq,Polynomial.map_C,Polynomial.eval_C] at z
  obtain ⟨P,p⟩ := subst_poly M A (Polynomial.derivative F)
  have exists_ne : ∃ x ∈ cone X, eval x P ≠ 0 := by
    by_contra! z
    apply Nat.find_min non (show (Polynomial.derivative F).natDegree < Nat.find non from
      (Polynomial.natDegree_derivative_lt pos).trans_eq deg)
    exact ⟨_,Polynomial.derivative_ne_zero.mpr pos,rfl,fun x hx => (p x).symm.trans (z x hx)⟩
  obtain ⟨q,nq,hq⟩ := GenericFiber.avoid sx M P (cone_density sx exists_ne)
  exact ⟨F,q,nq,zero,fun x hx ne => (p x) ▸ hq x hx ne⟩

theorem simple_coordinates (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ (F : Fin (m+1) → Polynomial (RingOf a)) (q : RingOf a), q ≠ 0 ∧
      (∀ x ∈ cone X, ∀ i, ((F i).map (eval (M x))).eval (x i) = 0) ∧
      (∀ x ∈ cone X, eval (M x) q ≠ 0 → ∀ i,
        ((Polynomial.derivative (F i)).map (eval (M x))).eval (x i) ≠ 0) := by
  choose F q n h g using fun i => simple_relation sx M dom (MvPolynomial.X i)
  refine ⟨F,∏ i, q i,Finset.prod_ne_zero_iff.mpr (fun i _ => n i),?_,?_⟩
  · intro x hx i
    simpa only [eval_X] using h i x hx
  intro x hx ne i
  rw [map_prod,Finset.prod_ne_zero_iff] at ne
  simpa only [eval_X] using g i x hx (ne i (Finset.mem_univ _))

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}

lemma curve_derivative {b : ℂ → Space a} {u : ℂ → ℂ} {c : ℂ}
    (db : HasDerivAt b 0 0) (du : HasDerivAt u c 0) (P : Polynomial (RingOf a)) :
    HasDerivAt (fun t => (P.map (eval (b t))).eval (u t))
      (((Polynomial.derivative P).map (eval (b 0))).eval (u 0) * c) 0 := by
  have coeff (A : RingOf a) : HasDerivAt (fun t => eval (b t) A) 0 0 := by
    have h := ((diff_eval A) (b 0)).hasFDerivAt.comp_hasDerivAt 0 db
    rw [map_zero] at h
    exact h
  induction P using Polynomial.induction_on with
  | C A =>
    simp only [Polynomial.derivative_C,Polynomial.map_C,Polynomial.eval_C,Polynomial.map_zero,
      Polynomial.eval_zero,zero_mul]
    exact coeff A
  | add P Q dp dq =>
    simp only [map_add,Polynomial.map_add,Polynomial.eval_add,add_mul]
    exact dp.add dq
  | monomial n A _ =>
    simp only [Polynomial.derivative_C_mul_X_pow,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
      Polynomial.eval_X,map_mul,map_natCast,Polynomial.map_natCast,Polynomial.eval_natCast]
    convert! (coeff A).mul (du.pow (n+1)) using 1
    all_goals first | rfl | simp only [Pi.pow_apply]; ring

/-- A tangent vector can be tested on holomorphic arcs. -/
def Regular (T : Set (Space m)) (M : Space m →L[ℂ] Space a) (x : Space m) : Prop :=
  ∀ (u : ℂ → Space m) (v : Space m), u 0 = x → HasDerivAt u v 0 →
    (∀ᶠ t in 𝓝 0, u t ∈ T) → M v = 0 → v = 0

theorem generic_regular (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ q : RingOf a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (M x) q ≠ 0 → Regular (cone X) M x := by
  obtain ⟨F,q,nq,h,d⟩ := simple_coordinates sx M dom
  refine ⟨q,nq,?_⟩
  rintro _ hx hn u v rfl du hu mv
  have db := M.hasFDerivAt.comp_hasDerivAt 0 du
  rw [mv] at db
  funext i
  let p : Space m →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have der := curve_derivative db (p.hasFDerivAt.comp_hasDerivAt 0 du) (F i)
  have eq : (fun t => (((F i).map (eval ((M ∘ u) t))).eval ((p ∘ u) t))) =ᶠ[𝓝 0]
      fun _ => 0 := hu.mono fun t ht => h (u t) ht i
  have z := (der.congr_of_eventuallyEq eq.symm).unique (hasDerivAt_const _ _)
  exact (mul_eq_zero.mp z).resolve_left (d _ hx hn i)

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
/-- Apply Schwarz to the first order remainder, on balls centered
at a moving point. This argument works in several variables. -/
lemma strict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} {x : E}
    {U : Set E} (hg : DifferentiableOn ℂ g U) (hu : U ∈ 𝓝 x) :
    HasStrictFDerivAt g (fderiv ℂ g x) x := by
  let L := fderiv ℂ g x
  let r := fun y => g y - g x - L (y-x)
  have dr : DifferentiableOn ℂ r U :=
    (hg.sub_const (g x)).sub (L.differentiable.comp_differentiableOn
      (differentiableOn_id.sub_const x))
  have diff := (hg.differentiableAt hu).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at diff
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp ((diff (show 0 < ε/4 by positivity)).and
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hu))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ/5,by positivity,?_⟩
  rintro ⟨y,z⟩ hyz
  rw [Prod.dist_eq,max_lt_iff] at hyz
  change dist y x < δ / 5 ∧ dist z x < δ / 5 at hyz
  have bound (w : E) (hw : dist w x < δ) : ‖r w‖ ≤ ε/4 * δ := by
    have b : ‖r w‖ ≤ ε/4 * ‖w-x‖ := (h hw).1
    rw [← dist_eq_norm_sub w x] at b
    exact b.trans (mul_le_mul_of_nonneg_left hw.le (by positivity))
  have near (w : E) (hw : w ∈ ball z (δ/2)) : dist w x < δ := by
    rw [mem_ball] at hw
    linarith [dist_triangle w z x]
  have all : ball z (δ/2) ⊆ U := fun w hw => (h (near w hw)).2
  have maps : MapsTo r (ball z (δ/2)) (closedBall (r z) (ε*(δ/2))) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [bound w (near w hw), bound z (by linarith)])
  have mem : y ∈ ball z (δ/2) := by
    rw [mem_ball]
    linarith [dist_triangle y x z,dist_comm x z]
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball (dr.mono all) maps mem
  have eq : r y - r z = g y - g z - L (y-z) := by
    simp only [r,map_sub]
    abel
  rw [mul_div_cancel_right₀ _ (show δ/2 ≠ 0 by positivity),dist_eq_norm_sub,
    dist_eq_norm_sub,eq] at d
  exact d


abbrev Param (a : ℕ) := ℂ × HChartSpace a

lemma lifted_chart (sx : CompactCharted m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : Param a) (f : Param a → Space m) (J : Param a →L[ℂ] Space m) (s : Space m → Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}

/-- Transversality implies a continuous local section that is also
a left inverse on an entire relative neighborhood. -/
theorem local_section (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∃ g : Space a → Space m, ContinuousAt g (M x) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨p,f,J,s,rfl,df,inj,near,ts,fs⟩ := lifted_chart sx hx
  let D := M.comp J
  have ider : Function.Injective D := by
    suffices ∀ v, D v = 0 → v = 0 from
      fun u v h => sub_eq_zero.mp (this _ (by rw [map_sub,sub_eq_zero.mpr h]))
    intro v hv
    let A : ℂ → Param a := fun t => p + t • v
    have da : HasDerivAt A v 0 := by
      have h := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).hasFDerivAt.hasDerivAt (x := 0)
      simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
        using h.const_add p
    have e : A 0 = p := by simp [A]
    have d := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 da e.symm
    have mem : ∀ᶠ t in 𝓝 0, (f ∘ A) t ∈ cone X :=
      da.continuousAt.eventually (show ∀ᶠ t in 𝓝 (A 0), f t ∈ cone X by rwa [e])
    have r := regular _ _ (congrArg f e) d mem hv
    exact inj (r.trans (map_zero J).symm)
  have dim : Module.finrank ℂ (Param a) = Module.finrank ℂ (Space a) := by
    simp [Param,Space,HChartSpace,Module.finrank_prod,add_comm]
  have sur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) dim).mp ider
  let E := (LinearEquiv.ofBijective D.toLinearMap ⟨ider,sur⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt (M ∘ f) E.toContinuousLinearMap p :=
    M.hasStrictFDerivAt.comp p df
  let r := d.localInverse _ E p
  have e : r (M (f p)) = p := d.localInverse_apply_image
  have tr : Tendsto r (𝓝 (M (f p))) (𝓝 p) := d.localInverse_tendsto
  refine ⟨f ∘ r,?_,congrArg f e,?_,?_⟩
  · exact (show ContinuousAt f (r (M (f p))) by rw [e]; exact df.hasFDerivAt.continuousAt).comp d.localInverse_continuousAt
  · exact (tr.eventually near).and d.eventually_right_inverse
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [ts.eventually d.eventually_left_inverse,fs] with t ht eq
  change r (M (f (s t))) = s t at ht
  rw [eq] at ht
  exact (congrArg f ht).trans eq

theorem generic_section (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ q : RingOf a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (M x) q ≠ 0 →
    ∃ g : Space a → Space m, ContinuousAt g (M x) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨q,nq,h⟩ := generic_regular sx M dom
  exact ⟨q,nq,fun x hx n => local_section sx M hx (h _ hx n)⟩
end GoodProjection
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

theorem finite_of_branch (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (br : ∀ x ∈ fiber X L y, branch X L y x) : (fiber X L y).Finite := by
  obtain ⟨c,hc,b⟩ := coercive sx L ker
  have eq : fiber X L y = closedBall 0 (‖y‖/c) ∩ insert 0 (cone X) ∩ L ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨hx,e⟩
      refine ⟨⟨?_,Or.inr hx⟩,e⟩
      rw [mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm,← e]
      exact b x hx
    · rintro ⟨⟨_,h⟩,e⟩
      refine ⟨h.resolve_left ?_,e⟩
      intro he
      subst x
      exact ny ((show L 0 = y from e).symm.trans (map_zero L))
  have compact : IsCompact (fiber X L y) := by
    rw [eq]
    exact ((isCompact_closedBall _ _).inter_right (closed_full sx)).inter_right
      (isClosed_singleton.preimage L.continuous)
  apply compact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨g,_,gx,_,loc⟩ := br x hx
  obtain ⟨W,sub,oW,hW⟩ := _root_.mem_nhds_iff.mp loc
  refine ⟨W,oW,Set.ext fun t => ⟨?_,?_⟩⟩
  · rintro ⟨ht,hc',e⟩
    have h : g (L t) = t := sub ht hc'
    rw [e,gx] at h
    exact h.symm
  · rintro rfl
    exact ⟨hW,hx⟩

theorem generic_branch (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (dom : ∃ b, L '' cone X ∈ 𝓝 b) {U : Set (V m)} {A : R m}
    (nA : ∃ x ∈ cone X, eval x A ≠ 0) (hA : ∀ x ∈ cone X, eval x A ≠ 0 → x ∈ U) :
    ∃ q : R a, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 →
      y ≠ 0 ∧ ∀ x ∈ fiber X L y, x ∈ U ∧ branch X L y x := by
  obtain ⟨r,nr,hr⟩ := avoid sx L A (ConeDomain.cone_density sx nA)
  obtain ⟨s,ns,hs⟩ := GoodProjection.generic_section sx L dom
  refine ⟨r*s*MvPolynomial.X 0,mul_ne_zero (mul_ne_zero nr ns) (X_ne_zero _),?_⟩
  intro y hy
  rw [map_mul,map_mul,eval_X,mul_ne_zero_iff,mul_ne_zero_iff] at hy
  refine ⟨fun e => hy.2 (congrFun e 0),?_⟩
  rintro x ⟨hx,rfl⟩
  exact ⟨hA x hx (hr x hx hy.1.1),hs x hx hy.1.2⟩

end GenericFiber
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
lemma chart_open (sx : CompactCharted m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : Param a) (f : Param a → Space m) (J : Param a →L[ℂ] Space m) (s : Space m → Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ (∀ᶠ t in 𝓝 p, ContinuousAt f t) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · filter_upwards [snd_mem] with t ht
    exact continuousAt_fst.smul
      ((hg.2.1.differentiableAt (hg.1.mem_nhds ht)).continuousAt.comp continuousAt_snd)
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]

/-- Transversality implies a continuous local section that is also
a left inverse on an entire relative neighborhood. -/
theorem open_section (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∃ g : Space a → Space m, (∀ᶠ y in 𝓝 (M x), ContinuousAt g y) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨p,f,J,s,rfl,df,inj,near,cf,ts,fs⟩ := chart_open sx hx
  let D := M.comp J
  have ider : Function.Injective D := by
    suffices ∀ v, D v = 0 → v = 0 from
      fun u v h => sub_eq_zero.mp (this _ (by rw [map_sub,sub_eq_zero.mpr h]))
    intro v hv
    let A : ℂ → Param a := fun t => p + t • v
    have da : HasDerivAt A v 0 := by
      have h := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).hasFDerivAt.hasDerivAt (x := 0)
      simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
        using h.const_add p
    have e : A 0 = p := by simp [A]
    have d := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 da e.symm
    have mem : ∀ᶠ t in 𝓝 0, (f ∘ A) t ∈ cone X :=
      da.continuousAt.eventually (show ∀ᶠ t in 𝓝 (A 0), f t ∈ cone X by rwa [e])
    have r := regular _ _ (congrArg f e) d mem hv
    exact inj (r.trans (map_zero J).symm)
  have dim : Module.finrank ℂ (Param a) = Module.finrank ℂ (Space a) := by
    simp [Param,Space,HChartSpace,Module.finrank_prod,add_comm]
  have sur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) dim).mp ider
  let E := (LinearEquiv.ofBijective D.toLinearMap ⟨ider,sur⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt (M ∘ f) E.toContinuousLinearMap p :=
    M.hasStrictFDerivAt.comp p df
  let r := d.localInverse _ E p
  have e : r (M (f p)) = p := d.localInverse_apply_image
  have tr : Tendsto r (𝓝 (M (f p))) (𝓝 p) := d.localInverse_tendsto
  refine ⟨f ∘ r,?_,congrArg f e,?_,?_⟩
  · let H := d.toOpenPartialHomeomorph (M ∘ f)
    have mem : H.target ∈ 𝓝 (M (f p)) := H.open_target.mem_nhds d.image_mem_toOpenPartialHomeomorph_target
    filter_upwards [mem,tr.eventually cf] with y hy h
    exact h.comp (H.continuousAt_symm hy)
  · exact (tr.eventually near).and d.eventually_right_inverse
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [ts.eventually d.eventually_left_inverse,fs] with t ht eq
  change r (M (f (s t))) = s t at ht
  rw [eq] at ht
  exact (congrArg f ht).trans eq

theorem nearby_sections (sx : CompactCharted m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∀ᶠ w in 𝓝 x, w ∈ cone X →
    ∃ g : Space a → Space m, ContinuousAt g (M w) ∧ g (M w) = w ∧
      (∀ᶠ v in 𝓝 (M w), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 w, t ∈ cone X → g (M t) = t) := by
  obtain ⟨g,cg,_,right,left⟩ := open_section sx M hx regular
  filter_upwards [M.continuous.continuousAt.eventually cg,M.continuous.continuousAt.eventually right.eventually_nhds,
    left,left.eventually_nhds] with w cw rw' lw llw hw
  exact ⟨g,cw,lw hw,rw',llw⟩

end GoodProjection
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
open GoodProjection
variable {m a : ℕ} {X : Set (HSpace m)}

lemma compact_fiber (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0) :
    IsCompact (fiber X L y) := by
  obtain ⟨c,hc,b⟩ := coercive sx L ker
  have eq : fiber X L y = closedBall (0 : V m) (‖y‖/c) ∩ insert 0 (cone X) ∩ {x | L x = y} := by
    ext x
    constructor
    · rintro ⟨hx,rfl⟩
      refine ⟨⟨?_,Or.inr hx⟩,rfl⟩
      rw [mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm]
      exact b _ hx
    rintro ⟨⟨_,hx⟩,e⟩
    rcases hx with h|h
    · exact False.elim (ny (Eq.trans (Eq.symm (show L x = y from e)) (h ▸ map_zero L)))
    exact ⟨h,e⟩
  rw [eq]
  exact ((isCompact_closedBall _ _).inter_right (closed_full sx)).inter_right
    (isClosed_eq L.continuous continuous_const)

theorem finite_branch_fiber (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (br : ∀ x ∈ fiber X L y, branch X L y x) : (fiber X L y).Finite := by
  apply (compact_fiber sx L ker ny).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨g,_,e,_,inv⟩ := br x hx
  let U := interior {t | t ∈ cone X → g (L t) = t}
  refine ⟨U,isOpen_interior,Set.ext fun w => ⟨?_,?_⟩⟩
  · rintro ⟨hw,hn,he⟩
    have h : g (L w) = w := (interior_subset hw : w ∈ {t | t ∈ cone X → g (L t) = t}) hn
    rw [he,e] at h
    exact h.symm
  rintro rfl
  exact ⟨mem_interior_iff_mem_nhds.mpr inv,hx⟩

theorem near_special (sx : CompactCharted m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (reg : ∀ x ∈ fiber X L y, Regular (cone X) L x)
    {U : Set (V m)} (uop : ∀ x ∈ U, U ∈ 𝓝[cone X] x)
    (all : fiber X L y ⊆ U) :
    ∀ᶠ v in 𝓝 y, v ≠ 0 ∧ (fiber X L v).Finite ∧
      ∀ x ∈ fiber X L v, x ∈ U ∧ branch X L v x := by
  let W := {x | x ∈ cone X → x ∈ U ∧ branch X L (L x) x}
  have hit : ∀ x ∈ cone X, L x = y → x ∈ interior W := by
    intro x hx e
    have r := nearby_sections sx L hx (reg x ⟨hx,e⟩)
    have t : ∀ᶠ w in 𝓝[cone X] x, w ∈ U := uop x (all ⟨hx,e⟩)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [r,eventually_nhdsWithin_iff.mp t] with w hw wu hc
    exact ⟨wu hc,hw hc⟩
  filter_upwards [no_escape sx L ker ny _ isOpen_interior hit,
    continuousAt_id.eventually_ne ny] with v hv nv
  have h : ∀ x ∈ fiber X L v, x ∈ U ∧ branch X L v x := by
    rintro x ⟨hx,rfl⟩
    exact (interior_subset (hv x hx rfl) : x ∈ W) hx
  exact ⟨nv,finite_branch_fiber sx L ker nv (fun x hx => (h _ hx).2),h⟩

end GenericFiber
end

section
namespace GenericFiber
open Set MvPolynomial

private noncomputable def joinRay {d : ℕ} (b v : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))

private lemma eval_joinRay {d : ℕ} (b v : Fin d → ℂ) (p : MvPolynomial (Fin d) ℂ) (t : ℂ) :
    Polynomial.eval t (joinRay b v p) = eval (b + t • v) p := by
  have e : (Polynomial.evalRingHom t).comp (joinRay b v) = eval (b + t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [joinRay]
    intro i
    simp [joinRay]
    exact mul_comm _ _
  exact DFunLike.congr_fun e p

/-- Any set containing a principal open of complex affine space is connected
provided the defining polynomial is nonzero. Each complex line through two
points of the principal open loses only finitely many parameters. -/
theorem connected_big {a : ℕ} {U : Set (Fin (a+1) → ℂ)}
    (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0)
    (sub : ∀ y, MvPolynomial.eval y q ≠ 0 → y ∈ U) : IsPreconnected U := by
  let D := {y : Fin (a+1) → ℂ | eval y q ≠ 0}
  have dens : Dense D := by
    intro x
    rw [mem_closure_iff]
    intro s hs hxs
    obtain ⟨z,hz,hq⟩ := GoodProjection.dominant_nonzero ⟨x,hs.mem_nhds hxs⟩ nq
    exact ⟨z,hz,hq⟩
  suffices IsPreconnected D from this.subset_closure (fun y hy => sub y hy) (fun y _ => dens y)
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let P := joinRay x (y-x) q
  let f := fun t : ℂ => x + t • (y-x)
  have f0 : f 0 = x := by simp [f]
  have f1 : f 1 = y := by simp [f]
  have he (t : ℂ) : P.eval t = eval (f t) q := eval_joinRay _ _ _ _
  have ne : P ≠ 0 := by
    intro e
    apply hx
    have h := he 0
    rwa [f0,e,Polynomial.eval_zero,eq_comm] at h
  let T := {t : ℂ | P.IsRoot t}ᶜ
  have conn : IsPathConnected T :=
    (Polynomial.finite_setOfPred_isRoot ne).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have equiv (t) : t ∈ T ↔ f t ∈ D := by
    change P.eval t ≠ 0 ↔ eval (f t) q ≠ 0
    rw [he]
  refine ⟨f '' T, image_subset_iff.mpr (fun t ht => (equiv t).mp ht),
    ⟨0,(equiv 0).mpr (f0.symm ▸ hx),f0⟩,⟨1,(equiv 1).mpr (f1.symm ▸ hy),f1⟩,?_⟩
  exact conn.isConnected.isPreconnected.image f (show Continuous f by unfold f; fun_prop).continuousOn

end GenericFiber
end

section
open MeasureTheory Set Filter Topology
namespace Transverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- Real equal-dimensional Sard applied to a complex parameterization. -/
theorem singular_null (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (F : E → E) (S : Set E) (diff : ∀ x ∈ S, DifferentiableAt ℂ F x)
    (sing : ∀ x ∈ S, ¬ Function.Surjective (fderiv ℂ F x)) :
    μ (F '' S) = 0 := by
  let J := fun x => (fderiv ℂ F x).restrictScalars ℝ
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := J) (fun x hx => ((diff x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
  intro x hx
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot (f := (J x).toLinearMap)).mpr
  intro e
  apply sing x hx
  exact (LinearMap.injective_iff_surjective (f := (J x).toLinearMap)).mp
    (LinearMap.ker_eq_bot.mp e)

abbrev V (n : ℕ) := Fin (n+1) → ℂ
abbrev Mat (m a : ℕ) := V m →L[ℂ] V a
variable {m a : ℕ}

/-- Any holomorphic parametrization of an incidence relation M(t−z)=0
gives a null set of matrices at which the incidence is nontransverse. -/
theorem incident_null (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (F : Mat m a → Mat m a) (u : Mat m a → V m)
    (S : Set (Mat m a))
    (dF : ∀ x ∈ S, DifferentiableAt ℂ F x)
    (du : ∀ x ∈ S, DifferentiableAt ℂ u x)
    (nz : ∀ x ∈ S, u x ≠ 0)
    (eq : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, F y (u y) = 0)
    (bad : ∀ x ∈ S, ¬ Function.Surjective ((F x).comp (fderiv ℂ u x))) :
    μ (F '' S) = 0 := by
  apply singular_null μ F S dF
  intro x hx sur
  have d := (dF x hx).hasFDerivAt.clm_apply (du x hx).hasFDerivAt
  have e := d.unique ((hasFDerivAt_const (𝕜 := ℂ) (0 : V a) x).congr_of_eventuallyEq (eq x hx))
  obtain ⟨j,nj⟩ : ∃ j, u x j ≠ 0 := by
    by_contra! h
    exact nz x hx (funext h)
  apply bad x hx
  intro v
  let B : Mat m a := (ContinuousLinearMap.proj j).smulRight ((u x j)⁻¹ • (-v))
  obtain ⟨h,hh⟩ := sur B
  refine ⟨h,?_⟩
  have z := DFunLike.congr_fun e h
  change F x (fderiv ℂ u x h) + fderiv ℂ F x h (u x) = 0 at z
  rw [hh,show B (u x) = -v from smul_inv_smul₀ nj _,← sub_eq_add_neg,sub_eq_zero] at z
  exact z
end Transverse
end

section
open Filter MeasureTheory Set Topology MvPolynomial
namespace Transverse

private lemma many_good {d : ℕ} (b v : Fin d → ℂ) (q : MvPolynomial (Fin d) ℂ)
    (good : eval b q ≠ 0) :
    ∀ᵐ t : ℂ, eval (b + t • v) q ≠ 0 := by
  let R := eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))
  have he (t : ℂ) : Polynomial.eval t (R q) = eval (b + t • v) q := by
    have e : (Polynomial.evalRingHom t).comp R = eval (b + t • v) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [R]
      intro i
      simp [R]
      exact mul_comm _ _
    exact DFunLike.congr_fun e q
  have nq : R q ≠ 0 := by
    intro h
    exact good (by simpa [h] using (he 0).symm)
  rw [ae_iff]
  exact measure_mono_null (fun t h => (he t).trans (not_not.mp h))
    ((Polynomial.finite_setOfPred_isRoot nq).measure_zero volume)

/-- Apply Fubini to rays through one point off the divisor. Almost every
homothety pulls the divisor back to a null set, hence so does the identity. -/
theorem column_null {m a : ℕ} (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (j : Fin (m+1)) (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0) :
    μ {M : Mat m a | MvPolynomial.eval (M (Pi.single j 1)) q = 0} = 0 := by
  let e : V m := Pi.single j 1
  obtain ⟨b, hb⟩ : ∃ b, eval b q ≠ 0 := by
    by_contra! h
    exact nq (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  let B : Mat m a := (ContinuousLinearMap.proj j).smulRight b
  have eb : B e = b := by simp only [B,e,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,Pi.single_eq_same,one_smul]
  let P := fun (M : Mat m a) (t : ℂ) => eval (b + t • M e) q ≠ 0
  have cp : Continuous (fun x : Mat m a × ℂ => b + x.2 • x.1 e) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.clm_apply continuous_const))
  have ms : MeasurableSet {x : Mat m a × ℂ | P x.1 x.2} :=
    (isOpen_ne.preimage (q.continuous_eval.comp cp)).measurableSet
  have tgood : ∀ᵐ t : ℂ, ∀ᵐ M ∂μ, P M t :=
    (Measure.ae_ae_comm (p := P) ms).mp (Eventually.of_forall fun M => many_good b (M e) q hb)
  have tn : ∀ᵐ t : ℂ, t ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton 0
  obtain ⟨t, ht, nt⟩ := (tgood.and tn).exists
  let F := fun M : Mat m a => B + t • M
  have df : Differentiable ℝ F :=
    (differentiable_const B).add (differentiable_id.const_smul t)
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    df.differentiableOn (ae_iff.mp ht))
  intro M hM
  let A := t⁻¹ • (M - B)
  have h : F A = M := by simp only [F,A,smul_inv_smul₀ nt,add_sub_cancel]
  refine ⟨A,?_,h⟩
  intro n
  apply n
  change eval (M e) q = 0 at hM
  rwa [← h,show F A e = b + t • A e by change B e + t • A e = _; rw [eb]] at hM

end Transverse

open OMA.S_wp_hodge_conjecture
namespace Transverse
variable {m a : ℕ}

lemma radial_aux {x : V m} {M : Mat m a} {X : Set (HSpace m)}
    (hx : x ∈ ConeDomain.cone X) (reg : GoodProjection.Regular (ConeDomain.cone X) M x) :
    M x ≠ 0 := by
  intro zero
  apply hx.1
  apply reg (fun t => (1 + t) • x) x (by simp) _ _ zero
  · simpa using ((hasDerivAt_id' (𝕜 := ℂ) 0).const_add 1).smul_const x
  · have nz : ∀ᶠ t : ℂ in 𝓝 0, 1 + t ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by simp)
    filter_upwards [nz] with t ht
    exact ⟨smul_ne_zero ht hx.1,(GraphAtlas.projPt_smul x ht).symm ▸ hx.2⟩

theorem patch {A : Set (V m)} (μ : Measure (Mat m a))
    (Bad : V m → Set (Mat m a))
    (h : ∀ x ∈ A, ∃ s ∈ 𝓝[A] x, μ (⋃ y ∈ s, Bad y) = 0) :
    μ (⋃ y ∈ A, Bad y) = 0 := by
  choose! s loc nul using h
  obtain ⟨t, sub, cnt, cov⟩ := TopologicalSpace.countable_cover_nhdsWithin loc
  have aux : μ (⋃ x ∈ t, ⋃ y ∈ s x, Bad y) = 0 :=
    (measure_biUnion_null_iff cnt).mpr fun x hx => nul x (sub hx)
  apply measure_mono_null _ aux
  intro M hM
  obtain ⟨y,hy,hmy⟩ := mem_iUnion₂.mp hM
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp (cov hy)
  exact mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨y,hyx,hmy⟩⟩
end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma strict_diff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x : E} {J : E →L[ℂ] F}
    (hf : HasStrictFDerivAt f J x) (diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    Tendsto (fderiv ℂ f) (𝓝 x) (𝓝 J) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have d := hf.sub J.hasStrictFDerivAt
  rw [sub_self] at d
  let b : NNReal := ⟨ε/2,(half_pos he).le⟩
  have hb : ‖(0 : E →L[ℂ] F)‖₊ < b := by rw [nnnorm_zero]; exact half_pos he
  obtain ⟨S,hS,L⟩ := d.exists_lipschitzOnWith_of_nnnorm_lt b hb
  have loc : ∀ᶠ y in 𝓝 x, S ∈ 𝓝 y := (show ∀ᶠ y in 𝓝 x, y ∈ S from hS).eventually_nhds
  filter_upwards [diff,loc] with y dy sy
  have bound := (dy.hasFDerivAt.sub J.hasFDerivAt).le_of_lipschitzOn sy L
  rw [dist_eq_norm_sub]
  exact bound.trans_lt (half_lt_self he)

lemma choose_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (J : E →L[ℂ] F) (inj : Function.Injective J) :
    ∃ L : F →L[ℂ] E, ∀ y, L (J y) = y := by
  obtain ⟨g,h⟩ := J.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨g.toContinuousLinearMap,fun y => LinearMap.congr_fun h y⟩

lemma inv_near {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {f : E → F} {x : E} {J : E ≃L[ℂ] F}
    (hf : HasStrictFDerivAt f J.toContinuousLinearMap x)
    (diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ∀ᶠ v in 𝓝 (f x), DifferentiableAt ℂ (hf.localInverse _ J x) v := by
  have hit : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℂ f y) :=
    (strict_diff hf diff).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds
      (show Function.Injective J.toContinuousLinearMap from J.injective))
  let g := hf.localInverse _ J x
  have l : ∀ᶠ y in 𝓝 x, g (f y) = y := hf.eventually_left_inverse
  rw [← hf.map_nhds_eq_of_equiv,Filter.eventually_map]
  filter_upwards [hit,diff.eventually_nhds,l.eventually_nhds] with y inj dy ly
  have sur : Function.Surjective (fderiv ℂ f y) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℂ f y).toLinearMap)
      J.toLinearEquiv.finrank_eq).mp inj
  let K := (LinearEquiv.ofBijective (fderiv ℂ f y).toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have df : HasStrictFDerivAt f K.toContinuousLinearMap y :=
    strict (U := {t | DifferentiableAt ℂ f t}) (fun _ h => h.differentiableWithinAt) dy
  exact (df.to_local_left_inverse ly).hasFDerivAt.differentiableAt

end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain GraphAtlas
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma hol_lift (sx : CompactCharted m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : GoodProjection.Param a) (f : GoodProjection.Param a → Space m) (J : GoodProjection.Param a →L[ℂ] Space m) (s : Space m → GoodProjection.Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ (∀ᶠ t in 𝓝 p, DifferentiableAt ℂ f t) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · filter_upwards [snd_mem] with t ht
    exact differentiableAt_fst.smul
      ((hg.2.1.differentiableAt (hg.1.mem_nhds ht)).comp t differentiableAt_snd)
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]

/-- Use an ambient projection as the coordinates on the smooth cone. -/
lemma projected (sx : CompactCharted m a X) {x : V m} (hx : x ∈ cone X) :
    ∃ (L : Mat m a) (f : V a → V m),
      (∀ᶠ y in 𝓝 (L x), DifferentiableAt ℂ f y ∧ L (f y) = y) ∧
      ∀ᶠ t in 𝓝[cone X] x, f (L t) = t := by
  obtain ⟨u,g,J,s,rfl,dg,inj,_,near,ts,gs⟩ := hol_lift sx hx
  obtain ⟨P,l⟩ := choose_linear J inj
  have dim : Module.finrank ℂ (GoodProjection.Param a) = Module.finrank ℂ (V a) := by
    simp [GoodProjection.Param,V,HChartSpace,Module.finrank_prod,add_comm]
  obtain ⟨E⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq dim
  let L := E.toContinuousLinearMap.comp P
  have iden : L.comp J = E.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro z
    exact congrArg E (l z)
  have df := L.hasStrictFDerivAt.comp u dg
  rw [iden] at df
  let r := df.localInverse _ E u
  have dn : ∀ᶠ y in 𝓝 u, DifferentiableAt ℂ (L ∘ g) y :=
    near.mono fun y hy => L.differentiableAt.comp y hy
  refine ⟨L,g ∘ r,?_,?_⟩
  · filter_upwards [inv_near df dn,df.localInverse_tendsto.eventually near,df.eventually_right_inverse]
      with y dy dg' hy
    exact ⟨dg'.comp y dy,hy⟩
  filter_upwards [gs, ts.eventually df.eventually_left_inverse] with t ht e
  change r (L (g (s t))) = s t at e
  rw [ht] at e
  exact (congrArg g e).trans ht

end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma regular_of_injective {L M : Mat m a} {f : V a → V m} {x : V m}
    (diff : DifferentiableAt ℂ f (L x)) (inv : ∀ᶠ t in 𝓝[cone X] x, f (L t) = t)
    (inj : Function.Injective (M.comp (fderiv ℂ f (L x)))) : Regular (cone X) M x := by
  intro u v e d mem kill
  subst x
  have tend := tendsto_nhdsWithin_iff.mpr ⟨d.continuousAt.tendsto,mem⟩
  have eq : f ∘ L ∘ u =ᶠ[𝓝 0] u := tend.eventually inv
  have t : fderiv ℂ f (L (u 0)) (L v) = v :=
    ((diff.hasFDerivAt.comp_hasDerivAt 0 (L.hasFDerivAt.comp_hasDerivAt 0 d)).congr_of_eventuallyEq
      eq.symm).unique d
  have z : L v = 0 := by
    apply inj
    rw [map_zero,ContinuousLinearMap.comp_apply,t,kill]
  rw [z,map_zero] at t
  exact t.symm

lemma exists_regular (sx : CompactCharted m a X) {x : V m} (hx : x ∈ cone X) :
    ∃ L : Mat m a, ∀ᶠ M in 𝓝 L, Regular (cone X) M x := by
  obtain ⟨L,f,near,inv⟩ := projected sx hx
  obtain ⟨diff,_⟩ := near.self_of_nhds
  let D := fderiv ℂ f (L x)
  have e : L.comp D = ContinuousLinearMap.id ℂ (V a) := by
    have eq : (L ∘ f) =ᶠ[𝓝 (L x)] id := near.mono fun _ h => h.2
    exact ((L.hasFDerivAt.comp (L x) diff.hasFDerivAt).congr_of_eventuallyEq eq.symm).unique
      (hasFDerivAt_id _)
  have stay : ∀ᶠ M in 𝓝 L, Function.Injective (M.comp D) := by
    have c : Continuous (fun M : Mat m a => M.comp D) :=
      ((ContinuousLinearMap.compL ℂ (V a) (V m) (V a)).continuous).clm_apply continuous_const
    have o : IsOpen {M : Mat m a | Function.Injective (M.comp D)} :=
      ContinuousLinearMap.isOpen_injective.preimage c
    exact o.mem_nhds (show Function.Injective (L.comp D) by rw [e]; exact Function.injective_id)
  exact ⟨L,stay.mono fun M h => regular_of_injective diff inv h⟩

end Transverse
end

section
open MeasureTheory Set Filter Topology
namespace Transverse
variable {m a : ℕ}
noncomputable section

def col (j : Fin (m+1)) : Mat m a →L[ℂ] V a :=
  ContinuousLinearMap.apply ℂ (V a) (Pi.single j 1)

def ray (j : Fin (m+1)) : V a →L[ℂ] Mat m a :=
  ContinuousLinearMap.smulRightL ℂ (V m) (V a) (ContinuousLinearMap.proj j)

lemma ray_apply (j : Fin (m+1)) (v : V a) (x : V m) : ray j v x = x j • v := rfl

lemma col_ray (j : Fin (m+1)) (v : V a) : col j (ray j v) = v := by
  change ray j v (Pi.single j 1) = v
  rw [ray_apply,Pi.single_eq_same,one_smul]

def sweep (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) : Mat m a :=
  S - ray j ((u S j)⁻¹ • S (u S))

lemma sweep_eq (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) (ne : u S j ≠ 0) :
    sweep j u S (u S) = 0 := by
  unfold sweep
  change S (u S) - ray j ((u S j)⁻¹ • S (u S)) (u S) = 0
  rw [ray_apply,smul_inv_smul₀ ne,sub_self]

lemma sweep_diff (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) (ne : u S j ≠ 0)
    (du : DifferentiableAt ℂ u S) : DifferentiableAt ℂ (sweep j u) S := by
  have c : DifferentiableAt ℂ (fun T => u T j) S :=
    ((ContinuousLinearMap.proj j : V m →L[ℂ] ℂ).differentiableAt.comp S du)
  exact differentiableAt_id.sub ((ray (a:=a) j).differentiableAt.comp S
    ((c.inv ne).smul (differentiableAt_id.clm_apply du)))

lemma sweep_hit (j : Fin (m+1)) (φ : V a → V m) (M : Mat m a) (w : V a)
    (ne : φ w j ≠ 0) (kill : M (φ w) = 0) :
    ∃ S : Mat m a, col j S = w ∧ sweep j (φ ∘ col j) S = M := by
  let v := w - col j M
  let S := M + ray j v
  have e : col j S = w := by unfold S v; rw [map_add,col_ray,add_sub_cancel]
  refine ⟨S,e,?_⟩
  unfold sweep
  rw [Function.comp_apply,e]
  change M + ray j v - ray j ((φ w j)⁻¹ • (M (φ w) + ray j v (φ w))) = M
  rw [kill,zero_add,ray_apply,inv_smul_smul₀ ne,add_sub_cancel_right]

end
end Transverse
end

section
open MeasureTheory Set Filter Topology MvPolynomial
namespace Transverse
variable {m a : ℕ}

theorem swept_null (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (j : Fin (m+1)) (u : Mat m a → V m)
    (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0) :
    μ (sweep j u '' {S | u S j ≠ 0 ∧ DifferentiableAt ℂ u S ∧
      (eval (col j S) q = 0 ∨ ¬ Function.Surjective ((sweep j u S).comp (fderiv ℂ u S)))}) = 0 := by
  let F := sweep j u
  let D := {S | u S j ≠ 0 ∧ DifferentiableAt ℂ u S}
  let A := {S ∈ D | eval (col j S) q = 0}
  let B := {S ∈ D | ¬ Function.Surjective ((F S).comp (fderiv ℂ u S))}
  have nA : μ (F '' A) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    · exact fun S hS => ((sweep_diff j u S hS.1.1 hS.1.2).restrictScalars ℝ).differentiableWithinAt
    · exact measure_mono_null (fun _ h => h.2) (column_null μ j q nq)
  have nB : μ (F '' B) = 0 := by
    refine incident_null μ F u B (fun S h => sweep_diff j u S h.1.1 h.1.2)
      (fun _ h => h.1.2) ?_ ?_ (fun _ h => h.2)
    · intro S h e
      exact h.1.1 (congrFun e j)
    · intro S h
      have c : ContinuousAt (fun T => u T j) S :=
        (continuous_apply j).continuousAt.comp h.1.2.continuousAt
      exact (c.eventually_ne h.1.1).mono fun T ht => sweep_eq j u T ht
  apply measure_mono_null _ (measure_union_null nA nB)
  rintro _ ⟨S,⟨ns,ds,h⟩,rfl⟩
  rcases h with h|h
  · exact Or.inl ⟨S,⟨⟨ns,ds⟩,h⟩,rfl⟩
  · exact Or.inr ⟨S,⟨⟨ns,ds⟩,h⟩,rfl⟩

end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture MvPolynomial
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma singular_of_not_regular {t z : V m} {L M : Mat m a} {f : V a → V m}
    (d : DifferentiableAt ℂ f (L t)) (inv : ∀ᶠ y in 𝓝[cone X] t, f (L y) = y)
    {j : Fin (m+1)} {S : Mat m a} (cs : col j S = L t)
    (bad : ¬ Regular (cone X) M t) :
    ¬ Function.Surjective (M.comp (fderiv ℂ ((fun w => f w - z) ∘ col j) S)) := by
  intro sur
  apply bad
  apply regular_of_injective d inv
  apply (LinearMap.injective_iff_surjective (f := (M.comp (fderiv ℂ f (L t))).toLinearMap)).mpr
  intro v
  obtain ⟨h,e⟩ := sur v
  refine ⟨col j h,?_⟩
  have df : HasFDerivAt (fun w => f w - z) (fderiv ℂ f (L t)) (col j S) := by
    rw [cs]
    exact d.hasFDerivAt.sub_const z
  have eq := (df.comp S (col j).hasFDerivAt).fderiv
  rw [eq] at e
  exact e

def bad (X : Set (HSpace m)) (U : Set (V m)) (z t : V m) : Set (Mat m a) :=
  {M | M (t-z) = 0 ∧ ¬ (t ∈ U ∧ Regular (cone X) M t)}

theorem bad_null (sx : CompactCharted m a X) (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    {U : Set (V m)} {p : MvPolynomial (Fin (m+1)) ℂ}
    (np : ∃ t ∈ cone X, eval t p ≠ 0) (sub : ∀ t ∈ cone X, eval t p ≠ 0 → t ∈ U)
    (z : V m) : μ (⋃ t ∈ cone X \ {z}, bad X U z t) = 0 := by
  apply patch μ
  rintro x ⟨hx,nx⟩
  obtain ⟨j,nj⟩ : ∃ j, (x-z) j ≠ 0 := by
    by_contra! e
    exact nx (sub_eq_zero.mp (funext e))
  obtain ⟨L,f,df,inv⟩ := projected sx hx
  obtain ⟨q,nq,avoid⟩ := GenericFiber.avoid sx L p (cone_density sx np)
  let φ := fun w => f w - z
  let u : Mat m a → V m := φ ∘ col j
  let W := {t | t ∈ cone X ∧ (t-z) j ≠ 0 ∧ f (L t) = t ∧
    DifferentiableAt ℂ f (L t) ∧ ∀ᶠ y in 𝓝[cone X] t, f (L y) = y}
  have w : W ∈ 𝓝[cone X] x := by
    have c : Continuous (fun t : V m => (t-z) j) :=
      (continuous_apply j).comp (continuous_id.sub continuous_const)
    have left : ∀ᶠ y in 𝓝 x, y ∈ cone X → f (L y) = y := eventually_nhdsWithin_iff.mp inv
    filter_upwards [self_mem_nhdsWithin, inv, (c.continuousAt.eventually_ne nj).filter_mono
      nhdsWithin_le_nhds, (L.continuous.continuousAt.eventually df).filter_mono nhdsWithin_le_nhds,
      left.eventually_nhds.filter_mono nhdsWithin_le_nhds] with t h e ne d l
    exact ⟨h,ne,e,d.1,eventually_nhdsWithin_iff.mpr l⟩
  refine ⟨W,nhdsWithin_mono x (fun _ h => h.1) w,?_⟩
  apply measure_mono_null _ (swept_null μ j u q nq)
  intro M hm
  obtain ⟨t,⟨ht,ne,ft,dt,lt⟩,kill,b⟩ := mem_iUnion₂.mp hm
  have et : φ (L t) = t - z := by unfold φ; rw [ft]
  obtain ⟨S,cs,eq⟩ := sweep_hit j φ M (L t) (by rw [et]; exact ne) (by rw [et]; exact kill)
  have du : DifferentiableAt ℂ u S := by
    have d : DifferentiableAt ℂ φ (col j S) := by rw [cs]; exact dt.sub_const z
    exact d.comp S (col j).differentiableAt
  refine ⟨S,⟨?_,du,?_⟩,eq⟩
  · unfold u; rw [Function.comp_apply,cs,et]; exact ne
  · by_cases h : eval (col j S) q = 0
    · exact Or.inl h
    right
    change sweep j u S = M at eq
    rw [eq]
    apply singular_of_not_regular dt lt cs
    intro r
    rw [cs] at h
    exact b ⟨sub _ ht (avoid _ ht h),r⟩

end Transverse
end


section
open MeasureTheory Set Filter Topology OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

theorem outside (sx : CompactCharted m a X) {x z : V m} (hx : x ∈ cone X)
    (nz : z ≠ 0) (hz : z ∉ cone X) :
    ∃ M : Mat m a, Regular (cone X) M x ∧ M z ≠ 0 ∧
     (∀ t ∈ cone X, M t ≠ 0) ∧ ∀ t ∈ cone X, M t = M z → Regular (cone X) M t := by
  let μ : Measure (Mat m a) := Measure.addHaar
  obtain ⟨L,stay⟩ := exists_regular sx hx
  let K : Submodule ℝ (Mat m a) :=
    { carrier := {M | M z = 0}
      zero_mem' := rfl
      add_mem' := by intro A B ha hb; change A z = 0 at ha; change B z = 0 at hb
                     change A z + B z = 0; rw [ha,hb,zero_add]
      smul_mem' := by intro c A ha; change A z = 0 at ha
                      change c • A z = 0; rw [ha,smul_zero] }
  have kn : K ≠ ⊤ := by
    intro e
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! f
      exact nz (funext f)
    let P : Mat m a := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i
    have h : P ∈ K := e.symm ▸ Submodule.mem_top
    change P z = 0 at h
    exact hi (congrFun h 0)
  let B := fun c : V m => ⋃ t ∈ cone X \ {c}, (bad X (cone X) c t : Set (Mat m a))
  have zero (c) : μ (B c) = 0 :=
    bad_null sx μ (p := 1) ⟨x,hx,by simp⟩ (fun _ h _ => h) c
  have none : μ (↑K ∪ (B 0 ∪ B z)) = 0 :=
    measure_union_null (Measure.addHaar_submodule μ K kn) (measure_union_null (zero 0) (zero z))
  obtain ⟨M,reg,out⟩ : ∃ M : Mat m a, Regular (cone X) M x ∧ M ∉ ↑K ∪ (B 0 ∪ B z) := by
    by_contra! h
    have small := measure_mono_null (show {M : Mat m a | Regular (cone X) M x} ⊆ ↑K ∪ (B 0 ∪ B z)
      from fun M hM => h M hM) none
    exact (Measure.measure_pos_of_mem_nhds μ (show {M : Mat m a | Regular (cone X) M x} ∈ 𝓝 L from stay)).ne' small
  refine ⟨M,reg,fun h => out (Or.inl h),?_,?_⟩
  · intro t ht kill
    apply out
    right; left
    apply mem_iUnion₂.mpr
    refine ⟨t,⟨ht,ht.1⟩,?_,fun h => radial_aux ht h.2 kill⟩
    rwa [sub_zero]
  · intro t ht eq
    have e : t ≠ z := by rintro rfl; exact hz ht
    by_contra no
    apply out
    right; right
    exact mem_iUnion₂.mpr ⟨t,⟨ht,e⟩,by rw [map_sub,eq,sub_self],fun h => no h.2⟩
end Transverse

end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial

namespace Chow
variable {d r : ℕ}

noncomputable def normForm (v : (Fin d → ℂ) → Fin r → ℂ) (t : Fin (d+1) → ℂ) :=
  ∏ i, (t 0 - v (Fin.tail t) i)

lemma norm_cont (V : Set (Fin d → ℂ)) (v : (Fin d → ℂ) → Fin r → ℂ)
    (loc : ∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r), ∀ i,
      ContinuousAt (fun x => v x (σ x i)) y) :
    ContinuousOn (normForm v) {t | Fin.tail t ∈ V} := by
  intro t ht
  obtain ⟨σ,h⟩ := loc (Fin.tail t) ht
  have tail : ContinuousAt (fun x : Fin (d+1) → ℂ => Fin.tail x) t :=
    (continuous_pi fun i => continuous_apply i.succ).continuousAt
  have e : normForm v = fun x => ∏ i, (x 0 - v (Fin.tail x) (σ (Fin.tail x) i)) := by
    funext x
    exact (Fintype.prod_equiv (σ (Fin.tail x))
      (fun i => x 0 - v (Fin.tail x) (σ (Fin.tail x) i))
      (fun i => x 0 - v (Fin.tail x) i) (fun i => rfl)).symm
  rw [e]
  apply ContinuousAt.continuousWithinAt
  apply cprod
  intro j
  exact (continuous_apply 0).continuousAt.sub ((h j).comp tail)

lemma norm_alg {V : Set (Fin d → ℂ)} (v : (Fin d → ℂ) → Fin r → ℂ)
    (pv : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (v x i) x) P = 0) :
    ∃ P : MvPolynomial (Fin (d+2)) ℂ, P ≠ 0 ∧
      ∀ t : Fin (d+1) → ℂ, Fin.tail t ∈ V →
        eval (Fin.cons (normForm v t) t) P = 0 := by
  let W := {t : Fin (d+1) → ℂ | Fin.tail t ∈ V}
  let R := MvPolynomial (Fin (d+1)) ℂ
  let ρ := table (fun t : W => t.val)
  let : Algebra R (W → ℂ) := ρ.toAlgebra
  let S := Subalgebra.algebraicClosure R (W → ℂ)
  let u := fun t : W => t.val 0
  let a := fun i (t : W) => v (Fin.tail t.val) i
  have hu : u ∈ S := by
    have e : u = algebraMap R (W → ℂ) (X 0) := funext fun t => (eval_X (f := t.val) 0).symm
    rw [e]
    exact S.algebraMap_mem _
  have ha (i) : a i ∈ S :=
    (root_iff _ (R := R)).mp (lifted v pv W (fun _ h => h) i)
  let F := fun t : W => normForm v t.val
  have mem : F ∈ S := by
    have e : F = ∏ i, (u - a i) := by
      funext t
      simp only [F,normForm,Finset.prod_apply,Pi.sub_apply,u,a]
    rw [e]
    apply S.prod_mem
    intro j _
    exact S.sub_mem hu (ha j)
  have root : rootOver ρ F := (root_iff F (R := R)).mpr mem
  obtain ⟨P,np,z⟩ := (table_roots _ _).mp root
  exact ⟨P,np,fun t ht => z ⟨t,ht⟩⟩

end Chow

end

section

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial
open FiniteDescent Chow
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

theorem liftPoint (sx : CompactCharted m a X) {x : HSpace m} (hx : x ∈ X) :
    ∃ v ∈ cone X, projPt v = x := by
  obtain ⟨D,U,g,_,hg,_,hu,im,_⟩ := sx.2.2 x hx
  obtain ⟨t,ht,rfl⟩ := (show x ∈ (fun t => projPt (g t)) '' D by rw [im]; exact ⟨hx,hu⟩)
  exact ⟨g t,hg.2.2 t ht,rfl⟩

theorem separate (sx : CompactCharted m a X) {z : V m} (nz : z ≠ 0) (hz : z ∉ cone X) :
    ∃ P : R m, eval z P ≠ 0 ∧ ∀ t ∈ cone X, eval t P = 0 := by
  obtain ⟨x0,h0⟩ := sx.2.1.nonempty
  obtain ⟨x,hx,_⟩ := liftPoint sx h0
  obtain ⟨L,rx,ln,ker,regular⟩ := Transverse.outside sx hx nz hz
  obtain ⟨g0,_,_,rg,_⟩ := GoodProjection.local_section sx L hx rx
  have dom : ∃ b, L '' cone X ∈ 𝓝 b := by
    refine ⟨L x,?_⟩
    filter_upwards [rg] with v hv
    exact ⟨g0 v,hv⟩
  let U := cone X
  have op : ∀ x ∈ U, U ∈ 𝓝[cone X] x := fun _ _ => self_mem_nhdsWithin
  have nA : ∃ t ∈ cone X, eval t (1 : R m) ≠ 0 := ⟨x,hx,by simp⟩
  obtain ⟨q,nq,good⟩ := generic_branch sx L dom nA (fun t ht _ => show t ∈ U from ht)
  let B := {y | y ≠ 0 ∧ ∀ x ∈ fiber X L y, x ∈ U ∧ branch X L y x}
  let S := interior B
  have center : L z ∈ S := by
    apply mem_interior_iff_mem_nhds.mpr
    have h := near_special sx L ker ln (fun x h => regular _ h.1 h.2)
      op (fun _ h => h.1)
    exact h.mono fun v hv => ⟨hv.1,hv.2.2⟩
  have large : ∀ y, eval y q ≠ 0 → y ∈ S := fun y n =>
    mem_interior_iff_mem_nhds.mpr ((q.continuous_eval.continuousAt.eventually_ne n).mono good)
  have spec : ∀ y ∈ S, y ∈ B := fun _ h => interior_subset h
  have br : ∀ y ∈ S, ∀ x ∈ fiber X L y, branch X L y x :=
    fun y h x t => ((spec y h).2 x t).2
  have fin : ∀ y ∈ S, (fiber X L y).Finite := fun y h =>
    finite_of_branch sx L ker (spec y h).1 (br y h)
  obtain ⟨r,f,hf,cf⟩ := globalize sx L ker isOpen_interior (connected_big q nq large)
    center (fun y h => (spec y h).1) fin br
  obtain ⟨θ,sep⟩ := GoodProjection.separates_set ((fin _ center).insert z)
  have mem : ∀ y ∈ S, ∀ i, f y i ∈ fiber X L y := by
    intro y hy i
    rw [← (hf y hy).2]
    exact mem_range_self i
  obtain ⟨p,pe⟩ := FiniteDescent.linear_poly θ
  obtain ⟨P,np,hP⟩ := ConeFacts.projection_algebraic sx L p
  let v := fun y i => θ (f y i)
  have vp : ∀ y ∈ S, ∀ i, eval (Fin.cons (v y i) y) P = 0 := by
    intro y hy i
    have e := hP _ (mem y hy i).1
    rw [pe,(mem y hy i).2] at e
    exact e
  have cv := norm_cont S v (by
    intro y hy
    obtain ⟨σ,hs⟩ := cf y hy
    exact ⟨σ, fun i => θ.continuous.continuousAt.comp (hs i)⟩)
  have av := norm_alg (V := S) v ⟨P,np,vp⟩
  let M := L
  let V := S
  have vo : IsOpen V := isOpen_interior
  let b := q
  have nb := nq
  have hb := large
  let W := {t : Fin (a+2) → ℂ | Fin.tail t ∈ V}
  have wo : IsOpen W :=
    vo.preimage (show Continuous (fun t : Fin (a+2) → ℂ => Fin.tail t) from
      continuous_pi fun i => continuous_apply i.succ)
  have wb : ∃ q : MvPolynomial (Fin (a+2)) ℂ, q ≠ 0 ∧ ∀ t, eval t q ≠ 0 → t ∈ W := by
    refine ⟨rename Fin.succ b,(map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective _))).mpr nb,?_⟩
    intro t ht
    rw [eval_rename] at ht
    exact hb _ ht
  let J : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+2) → ℂ) :=
    ContinuousLinearMap.pi (Fin.cons (α := fun _ => (Fin (m+1) → ℂ) →L[ℂ] ℂ)
      θ (fun j => (ContinuousLinearMap.proj j).comp M))
  have je (x) : J x = Fin.cons (α := fun _ => ℂ) (θ x) (M x) := by
    funext i
    cases i using Fin.cases <;> simp [J]
  have jm (x) (h : M x ∈ V) : J x ∈ W := by
    change Fin.tail (J x) ∈ V
    rwa [je,Fin.tail_cons]
  obtain ⟨A,D,nd,ea⟩ := scalarRegularity _ W (normForm v) wo wb cv av _ (jm z center)
  obtain ⟨F,ef⟩ := FiniteDescent.linear_pull J
  refine ⟨F A,?_,?_⟩
  · rw [ef,ea _ (jm z center)]
    apply mul_ne_zero nd
    rw [je]
    simp only [normForm,Fin.tail_cons,Fin.cons_zero]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply sub_ne_zero.mpr
    intro e
    have eq := sep (mem_insert z _) (mem_insert_of_mem _ (mem _ center i)) e
    exact hz (eq.symm ▸ (mem _ center i).1)
  · have dense := GoodProjection.pull_dense sx L dom (V := S) ⟨q,nq,large⟩
    let D0 := {x | x ∈ cone X ∧ L x ∈ S}
    have vanish : EqOn (fun x => eval x (F A)) (fun _ => (0 : ℂ)) D0 := by
      intro t ht
      have tv : t ∈ range (f (L t)) := by rw [(hf _ ht.2).2]; exact ⟨ht.1,rfl⟩
      obtain ⟨i,hi⟩ := tv
      dsimp only
      rw [ef,ea _ (jm _ ht.2),je]
      simp only [normForm,Fin.tail_cons,Fin.cons_zero]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact sub_eq_zero.mpr (congrArg θ hi.symm)
    exact fun t ht => vanish.of_subset_closure (F A).continuous_eval.continuousOn
      continuousOn_const (show D0 ⊆ cone X from fun _ h => h.1) dense ht

theorem smooth_chow (sx : CompactCharted m a X) : ProjAlg m X := by
  let E := {p : R m | (∃ d, p.IsHomogeneous d) ∧ ∀ t ∈ cone X, eval t p = 0}
  refine ⟨E,fun p hp => hp.1,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨v,hv,e⟩ := liftPoint sx hx
    exact ⟨v,hv.1,e,fun p hp => hp.2 _ hv⟩
  · rintro ⟨z,nz,rfl,zero⟩
    by_contra out
    obtain ⟨P,np,hp⟩ := separate sx nz (fun h => out h.2)
    have sum : ∑ d ∈ Finset.range (P.totalDegree+1), eval z (homogeneousComponent d P) ≠ 0 := by
      rw [← map_sum,sum_homogeneousComponent]
      exact np
    obtain ⟨d,_,nd⟩ := Finset.exists_ne_zero_of_sum_ne_zero sum
    apply nd
    apply zero
    refine ⟨⟨d,homogeneousComponent_mem _ _⟩,fun t ht => ?_⟩
    have e : ∀ c : ℂ, c ≠ 0 → eval (c • t) P = eval (c • t) P * 0 := by
      intro c nc
      rw [mul_zero]
      exact hp _ ⟨smul_ne_zero nc ht.1,by rw [GraphAtlas.projPt_smul t nc]; exact ht.2⟩
    simpa using ScalarDescent.homogeneous_ratio P P t 0 e d

end GenericFiber
end

section
/-!
# Linearizing a holomorphic projection

The Segre graph of a projective map with local holomorphic lifts has the
same complex dimension as its source. The two partial traces recover
the original point and its image. Each row is a linear representative
of the latter wherever that row is nonzero. This uses the smooth Chow
theorem to certify algebraicity of the graph.
-/
open Set Filter Topology OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace GraphAtlas
-- Compactness adapted from @tharunekam, https://lefttosolve.com/r/75324 (Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)
end GraphAtlas
open Set Filter Topology OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace SegreGraph
variable {m n N d : ℕ} (e : Fin (N+1) ≃ Fin (m+1) × Fin (n+1))
abbrev V (k : ℕ) := Fin (k+1) → ℂ
noncomputable section

def enc (x : HSpace m) (y : HSpace n) : HSpace N :=
  fun a => x ((e a.1).1,(e a.2).1) * y ((e a.1).2,(e a.2).2)
def first (z : HSpace N) : HSpace m :=
  fun a => ∑ j, z (e.symm (a.1,j),e.symm (a.2,j))
def last (z : HSpace N) : HSpace n :=
  fun a => ∑ j, z (e.symm (j,a.1),e.symm (j,a.2))
def tens (v : V m) (w : V n) : V N :=
  fun i => v (e i).1 * w (e i).2
def row (i : Fin (m+1)) : Fin (n+1) → Fin (N+1) := fun j => e.symm (i,j)

lemma first_diff : ContDiff ℝ ω (first e) := by unfold first; fun_prop
lemma last_diff : ContDiff ℝ ω (last e) := by unfold last; fun_prop
lemma enc_diff : ContDiff ℝ ω (fun p : HSpace m × HSpace n => enc e p.1 p.2) := by
  unfold enc
  fun_prop

lemma row_tens (v : V m) (w : V n) (i) :
    tens e v w ∘ row e i = v i • w := by
  funext j
  simp [tens,row]

lemma ne_tens {v : V m} {w : V n} (nv : v ≠ 0) (nw : w ≠ 0) : tens e v w ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact nv (funext h)
  intro he
  exact smul_ne_zero hi nw ((row_tens e v w i).symm.trans (congrArg (· ∘ row e i) he))

lemma proj_tens (v : V m) (w : V n) :
    projPt (tens e v w) = enc e (projPt v) (projPt w) := by
  have eq : ∑ i, tens e v w i * star (tens e v w i) =
      (∑ i, v i * star (v i)) * ∑ j, w j * star (w j) := by
    unfold tens
    rw [e.sum_comp (fun p => v p.1 * w p.2 * star (v p.1 * w p.2)),
      Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul]
    ring
  funext a
  simp only [projPt,enc,eq,div_mul_div_comm]
  congr 1
  simp only [tens,star_mul]
  ring

lemma trace {k : ℕ} {v : V k} (nv : v ≠ 0) : ∑ j, projPt v (j,j) = 1 := by
  simp only [projPt,← Finset.sum_div]
  exact div_self (GraphAtlas.normSum_ne_zero' nv)

lemma first_enc (x : HSpace m) {w : V n} (nw : w ≠ 0) :
    first e (enc e x (projPt w)) = x := by
  funext i
  simp [first,enc,← Finset.mul_sum,trace nw]

lemma last_enc {v : V m} (nv : v ≠ 0) (y : HSpace n) :
    last e (enc e (projPt v) y) = y := by
  funext i
  simp [last,enc,← Finset.sum_mul,trace nv]

lemma row_proj {v : V m} {w : V n} (nv : v ≠ 0) (nw : w ≠ 0)
    {z : V N} (nz : z ≠ 0) (eq : projPt z = enc e (projPt v) (projPt w)) (i)
    (nr : z ∘ row e i ≠ 0) : projPt (z ∘ row e i) = projPt w := by
  obtain ⟨c,nc,rfl⟩ := GraphAtlas.proportional nz (ne_tens e nv nw) (eq.trans (proj_tens e v w).symm)
  have e' : (c • tens e v w) ∘ row e i = (c * v i) • w := by
    rw [mul_smul,← row_tens e]
    rfl
  rw [e'] at nr ⊢
  exact GraphAtlas.projPt_smul _ (fun h => nr (by rw [h,zero_smul]))
end
end SegreGraph
namespace SegreGraph
variable {m n N d : ℕ} (e : Fin (N+1) ≃ Fin (m+1) × Fin (n+1))
variable {M : Set (HSpace m)} {F : HSpace m → HSpace n}
noncomputable section

def lifted (M : Set (HSpace m)) (F : HSpace m → HSpace n) (d : ℕ) : Prop :=
  ∀ {U : Set (HChartSpace d)} {g : HChartSpace d → V m},
    HolLiftInto M U g → ∀ a ∈ U,
    ∃ (U' : Set (HChartSpace d)) (f : HChartSpace d → V n),
      IsOpen U' ∧ a ∈ U' ∧ U' ⊆ U ∧ DifferentiableOn ℂ f U' ∧
      ∀ u ∈ U', f u ≠ 0 ∧ projPt (f u) = F (projPt (g u))

def graph (M : Set (HSpace m)) (F : HSpace m → HSpace n) :=
  (fun x => enc e x (F x)) '' M

lemma image_reps (sm : SmoothProj m d M) (H : lifted M F d) {x} (hx : x ∈ M) :
    ∃ (v : V m) (w : V n), v ≠ 0 ∧ w ≠ 0 ∧ projPt v = x ∧ projPt w = F x := by
  obtain ⟨U,V',g,_,hg,_,hv,img,_⟩ := sm.2.2 x hx
  obtain ⟨a,ha,rfl⟩ : x ∈ (fun u => projPt (g u)) '' U := by rw [img]; exact ⟨hx,hv⟩
  obtain ⟨_,f,_,hf,_,_,good⟩ := H hg a ha
  exact ⟨g a,f a,(hg.2.2 a ha).1,(good a hf).1,rfl,(good a hf).2⟩

lemma first_graph (sm : SmoothProj m d M) (H : lifted M F d) {x} (hx : x ∈ M) :
    first e (enc e x (F x)) = x := by
  obtain ⟨_,w,_,nw,_,ew⟩ := image_reps sm H hx
  rw [← ew,first_enc e _ nw]

lemma last_graph (sm : SmoothProj m d M) (H : lifted M F d) {x} (hx : x ∈ M) :
    last e (enc e x (F x)) = F x := by
  obtain ⟨v,_,nv,_,rfl,_⟩ := image_reps sm H hx
  rw [last_enc e nv]

lemma compact_graph (sm : SmoothProj m d M) (cf : ContinuousOn F M) (H : lifted M F d) :
    CompactCharted N d (graph e M F) := by
  have c : ContinuousOn (fun x => enc e x (F x)) M :=
    (enc_diff e).continuous.comp_continuousOn (continuousOn_id.prodMk cf)
  refine ⟨(GraphAtlas.projective_compact sm.1).image_of_continuousOn c,
    sm.2.1.image _ c,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨U,V',g,k,hg,op,hv,img,inv,ek,imm⟩ := sm.2.2 x hx
  obtain ⟨a,ha,ea⟩ : x ∈ (fun u => projPt (g u)) '' U := by rw [img]; exact ⟨hx,hv⟩
  obtain ⟨B,f,ob,ab,sub,df,good⟩ := H hg a ha
  obtain ⟨O,oo,eo⟩ := continuousOn_iff'.mp inv B ob
  let J := fun u => tens e (g u) (f u)
  let W := first e ⁻¹' (V' ∩ O)
  have back (u) (hu : u ∈ U) : projPt (g u) ∈ M ∩ V' := by
    rw [← img]
    exact mem_image_of_mem _ hu
  have eq (u) (hu : u ∈ B) :
      projPt (J u) = enc e (projPt (g u)) (F (projPt (g u))) := by
    unfold J
    rw [proj_tens,(good u hu).2]
  have left (u) (hu : u ∈ B) : first e (projPt (J u)) = projPt (g u) := by
    rw [eq u hu,first_graph e sm H (back u (sub hu)).1]
  have hJ : HolLiftInto (graph e M F) B J := by
    refine ⟨ob,?_,?_⟩
    · intro u hu
      apply differentiableWithinAt_pi.mpr
      intro i
      exact (differentiableWithinAt_pi.mp ((hg.2.1.mono sub) u hu) (e i).1).mul
        (differentiableWithinAt_pi.mp (df u hu) (e i).2)
    intro u hu
    exact ⟨ne_tens e (hg.2.2 u (sub hu)).1 (good u hu).1,
      projPt (g u),(back u (sub hu)).1,(eq u hu).symm⟩
  have o : IsOpen W := (op.inter oo).preimage (first_diff e).continuous
  have fw : MapsTo (first e) (graph e M F ∩ W) (M ∩ V') := by
    rintro z ⟨⟨y,hy,rfl⟩,hw⟩
    exact ⟨(first_graph e sm H hy).symm ▸ hy,hw.1⟩
  refine ⟨B,W,J,k ∘ first e,hJ,o,?_,?_,inv.comp (first_diff e).continuous.continuousOn fw,?_,?_⟩
  · change first e (enc e x (F x)) ∈ V' ∩ O
    rw [first_graph e sm H hx]
    refine ⟨hv,?_⟩
    have hk : k x ∈ B := by rw [← ea,ek _ ha]; exact ab
    exact (show x ∈ O ∩ (M ∩ V') from eo ▸ (show x ∈ k ⁻¹' B ∩ (M ∩ V') from ⟨hk,hx,hv⟩)).1
  · ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨(hJ.2.2 u hu).2,?_⟩
      change first e (projPt (J u)) ∈ V' ∩ O
      rw [left u hu]
      have hm := back u (sub hu)
      have ko : projPt (g u) ∈ k ⁻¹' B ∩ (M ∩ V') :=
        ⟨by change k (projPt (g u)) ∈ B; rw [ek _ (sub hu)]; exact hu,hm⟩
      rw [eo] at ko
      exact ⟨hm.2,ko.1⟩
    rintro ⟨⟨x,hx,rfl⟩,hw⟩
    change first e (enc e x (F x)) ∈ V' ∩ O at hw
    rw [first_graph e sm H hx] at hw
    have ko : x ∈ O ∩ (M ∩ V') := ⟨hw.2,hx,hw.1⟩
    rw [← eo] at ko
    obtain ⟨u,hu,eu⟩ : x ∈ (fun u => projPt (g u)) '' U := by rw [img]; exact ko.2
    have bu : u ∈ B := by
      have kx : k x ∈ B := ko.1
      rwa [← eu,ek _ hu] at kx
    exact ⟨u,bu,(eq u bu).trans (congrArg (fun t => enc e t (F t)) eu)⟩
  · intro u hu
    rw [Function.comp_apply,left u hu,ek _ (sub hu)]
  intro u hu
  have dJ := GraphAtlas.chart_proj (hJ.2.1.differentiableAt (ob.mem_nhds hu)) (hJ.2.2 u hu).1
  have dfj := ((first_diff e).differentiable (by simp) (projPt (J u))).hasFDerivAt.comp u dJ.hasFDerivAt
  have agree : (fun v => projPt (g v)) =ᶠ[𝓝 u] first e ∘ (projPt ∘ J) :=
    (ob.eventually_mem hu).mono fun y hy => (left y hy).symm
  have deq := (dfj.congr_of_eventuallyEq agree).fderiv
  intro v w he
  apply imm u (sub hu)
  rw [deq]
  exact congrArg (fderiv ℝ (first e) (projPt (J u))) he
end
end SegreGraph
namespace SegreGraph
variable {m n d : ℕ} {M : Set (HSpace m)} {F : HSpace m → HSpace n}

theorem continuous_lifted (sm : SmoothProj m d M) (H : lifted M F d) : ContinuousOn F M := by
  intro x hx
  obtain ⟨U,V',g,k,hg,op,hv,img,inv,ek,_⟩ := sm.2.2 x hx
  obtain ⟨a,ha,ea⟩ : x ∈ (fun u => projPt (g u)) '' U := by rw [img]; exact ⟨hx,hv⟩
  obtain ⟨B,f,ob,ab,_,df,good⟩ := H hg a ha
  have ht : Tendsto k (𝓝[M] x) (𝓝 a) := by
    have h := (inv x ⟨hx,hv⟩).tendsto
    rw [nhdsWithin_inter_of_mem' (s := M) (mem_nhdsWithin_of_mem_nhds (op.mem_nhds hv))] at h
    have eq : k x = a := ea ▸ ek a ha
    rwa [eq] at h
  have r : Tendsto (projPt ∘ f ∘ k) (𝓝[M] x) (𝓝 (projPt (f a))) :=
    ((GraphAtlas.chart_proj (df.differentiableAt (ob.mem_nhds ab)) (good a ab).1).continuousAt.tendsto).comp ht
  have eq : projPt (f a) = F x := (good _ ab).2.trans (congrArg F ea)
  rw [eq] at r
  apply r.congr'
  have v : ∀ᶠ y in 𝓝[M] x, y ∈ V' := (op.eventually_mem hv).filter_mono nhdsWithin_le_nhds
  filter_upwards [ht.eventually (ob.eventually_mem ab),self_mem_nhdsWithin,v] with y ym hy vy
  obtain ⟨b,hb,rfl⟩ : y ∈ (fun u => projPt (g u)) '' U := by rw [img]; exact ⟨hy,vy⟩
  exact (good _ ym).2.trans (congrArg (fun v => F (projPt (g v))) (ek b hb))
end SegreGraph
open Set Filter Topology OMA.S_wp_hodge_conjecture MvPolynomial
open scoped ContDiff
namespace SegreGraph
variable {m n d : ℕ} {M : Set (HSpace m)} {F : HSpace m → HSpace n}

def LocallyLifted (M : Set (HSpace m)) (F : HSpace m → HSpace n) :=
  ∀ x ∈ M, ∃ f : HSpace m → V n, ContinuousAt f x ∧
    ∀ᶠ y in 𝓝 x, y ∈ M → f y ≠ 0 ∧ projPt (f y) = F y ∧
      ∀ v : V m, v ≠ 0 → projPt v = y → DifferentiableAt ℂ (f ∘ projPt) v

lemma LocallyLifted.continuous (h : LocallyLifted M F) : ContinuousOn F M := by
  intro x hx
  obtain ⟨f,cf,nf⟩ := h x hx
  have e := nf.self_of_nhds hx
  have c := (GraphAtlas.projector_diff e.1).continuousAt.comp cf
  apply c.continuousWithinAt.congr_of_eventuallyEq _ e.2.1.symm
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [nf] with y hy my
  exact (hy my).2.1.symm

lemma LocallyLifted.hol (h : LocallyLifted M F) (d : ℕ) : lifted M F d := by
  intro U g hg a ha
  obtain ⟨f,_,nf⟩ := h _ (hg.2.2 a ha).2
  have cg := (GraphAtlas.chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds ha))
    (hg.2.2 a ha).1).continuousAt
  have hit := cg.eventually nf
  obtain ⟨B,sub,op,ab⟩ := mem_nhds_iff.mp ((hg.1.eventually_mem ha).and hit)
  refine ⟨B,f ∘ projPt ∘ g,op,ab,fun u hu => (sub hu).1,?_,?_⟩
  · intro u hu
    have hm := hg.2.2 u (sub hu).1
    exact (((sub hu).2 hm.2).2.2 _ hm.1 rfl).comp_differentiableWithinAt u
      ((hg.2.1.mono fun _ h => (sub h).1) u hu)
  intro u hu
  have hw := (sub hu).2 (hg.2.2 u (sub hu).1).2
  exact ⟨hw.1,hw.2.1⟩

end SegreGraph
open Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace SegreGraph
variable {m n a N s : ℕ}
def Rows (M : Set (HSpace m)) (F : HSpace m → HSpace n) :=
  ∀ z : V m, z ≠ 0 → projPt z ∈ M →
    ∃ σ : Fin (n+1) → Fin (m+1), z ∘ σ ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ M → w ∘ σ ≠ 0 → projPt (w ∘ σ) = F (projPt w)

end SegreGraph
open Set Filter Topology OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace SegreGraph
variable {m n N d : ℕ} (e : Fin (N+1) ≃ Fin (m+1) × Fin (n+1))
variable {M : Set (HSpace m)} {F : HSpace m → HSpace n}

lemma all_rows (sm : SmoothProj m d M) (H : lifted M F d)
    {w : V N} (nw : w ≠ 0) (hw : projPt w ∈ graph e M F)
    (i : Fin (m+1)) (non : w ∘ row e i ≠ 0) :
    projPt (w ∘ row e i) = last e (projPt w) := by
  obtain ⟨x,hx,eq⟩ := hw
  obtain ⟨v,y,nv,ny,rfl,ey⟩ := image_reps sm H hx
  rw [← eq,last_graph e sm H hx,← ey]
  exact row_proj e nv ny nw ((eq.symm).trans (congrArg (enc e _) ey.symm)) i non

lemma has_row (sm : SmoothProj m d M) (H : lifted M F d)
    (z : V N) (nz : z ≠ 0) (_ : projPt z ∈ graph e M F) :
    ∃ σ : Fin (n+1) → Fin (N+1), z ∘ σ ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ graph e M F → w ∘ σ ≠ 0 →
      projPt (w ∘ σ) = last e (projPt w) := by
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  refine ⟨row e (e k).1,?_,fun _ nw hw => all_rows e sm H nw hw _⟩
  intro he
  apply hk
  simpa [row] using congrFun he (e k).2

theorem compact_model
    (sm : SmoothProj m d M) (H : lifted M F d) :
    ∃ (N : ℕ) (G : Set (HSpace N)) (B : HSpace N → HSpace m)
      (A : HSpace N → HSpace n) (J : HSpace m → HSpace n → HSpace N),
      SmoothProj N d G ∧
      ContDiff ℝ ω B ∧ ContDiff ℝ ω A ∧ ContDiff ℝ ω (fun p : HSpace m × HSpace n => J p.1 p.2) ∧
      (∀ x ∈ M, J x (F x) ∈ G ∧ B (J x (F x)) = x ∧ A (J x (F x)) = F x) ∧
      (∀ y ∈ G, B y ∈ M ∧ F (B y) = A y ∧ J (B y) (A y) = y) ∧
      ∀ z : V N, z ≠ 0 → projPt z ∈ G →
      ∃ σ : Fin (n+1) → Fin (N+1), z ∘ σ ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ G → w ∘ σ ≠ 0 → projPt (w ∘ σ) = A (projPt w) := by
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos (α := Fin (m+1) × Fin (n+1))).ne'
  let e := (finCongr hN.symm).trans (Fintype.equivFin (Fin (m+1) × Fin (n+1))).symm
  have hg := compact_graph e sm (continuous_lifted sm H) H
  refine ⟨N,graph e M F,first e,last e,enc e,⟨GenericFiber.smooth_chow hg,hg.2⟩,first_diff e,last_diff e,
     enc_diff e,fun x hx => ⟨⟨x,hx,rfl⟩,first_graph e sm H hx,last_graph e sm H hx⟩,?_,
     has_row e sm H⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [first_graph e sm H hx,last_graph e sm H hx]
  exact ⟨hx,rfl,rfl⟩
end SegreGraph
end
namespace AffineLift
-- Projector differentiability adapted from @longvvy, OMA #363294.
-- https://github.com/lefttosolve2/open-math-agents/pull/363294
open OMA.S_wp_hodge_conjecture Set Filter Topology
noncomputable section
abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)
lemma contDiffOn_projPt (n : ℕ) :
    ContDiffOn ℝ CInf (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [contDiffOn_pi]
  intro ij
  have hproj : ∀ j : Fin (n + 1), ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) j).contDiff
  have hnum : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z ij.1 * star (z ij.2)) :=
    (hproj ij.1).mul (Complex.conjCLE.contDiff.comp (hproj ij.2))
  have hden : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => ∑ j : Fin (n + 1), z j * star (z j)) :=
    ContDiff.sum fun j _ => (hproj j).mul (Complex.conjCLE.contDiff.comp (hproj j))
  have hdiv : (fun z : Fin (n + 1) → ℂ => projPt z ij) =
      fun z => (z ij.1 * star (z ij.2)) * (∑ j : Fin (n + 1), z j * star (z j))⁻¹ := by
    ext z; simp [projPt, div_eq_mul_inv]
  rw [hdiv]
  exact hnum.contDiffOn.mul (hden.contDiffOn.inv fun z hz => GraphAtlas.normSum_ne_zero' hz)
end
end AffineLift
-- Source: https://github.com/openai/math/tree/42907c9e999cc00d6abe7a50bfc1023250edd1b9/lean/OAI/AlgebraicGeometry
-- Credit: OpenAI, Apache-2.0 (2026-10-26). Adapted for an independent OMA proof.
-- Based on StandardSmoothJacobian.lean

/-! # Standard Smooth Jacobian -/

namespace OAI.AlgebraicGeometry.Foundations.Scheme.StandardSmoothJacobian.Algebraic

noncomputable section

/-!
# Jacobians of standard smooth presentations at field-valued points

This file uses mathlib's actual algebra presentations and algebra homomorphisms.
It proves that a submersive presentation has an invertible selected Jacobian
minor at every field-valued point, hence full row rank. It makes no claim about
analytic coordinate charts or an implicit function theorem.
-/

open _root_.MvPolynomial

universe u v w t

variable {K : Type u} {S : Type v} {ι : Type w} {σ : Type t}
variable [Field K] [CommRing S] [Algebra K S]

/-- The usual relation-by-variable Jacobian of a presentation, evaluated at an
actual field-valued point of its algebra. -/
def pointJacobian (P : Algebra.Presentation K S ι σ) (x : S →ₐ[K] K) :
    Matrix σ ι K :=
  fun j i => aeval (fun k => x (P.val k)) (pderiv i (P.relation j))

/-- Every defining relation vanishes at the coordinates of an algebra point. -/
theorem point_relation_zero (P : Algebra.Presentation K S ι σ) (x : S →ₐ[K] K)
    (j : σ) : aeval (fun i => x (P.val i)) (P.relation j) = 0 := by
  rw [← MvPolynomial.comp_aeval_apply]
  simp

/-- The square minor selected by a pre-submersive presentation. -/
def pointJacobianMinor (P : Algebra.PreSubmersivePresentation K S ι σ)
    (x : S →ₐ[K] K) : Matrix σ σ K :=
  (pointJacobian P.toPresentation x).submatrix id P.map

variable [Fintype σ] [DecidableEq σ]

/-- Mathlib uses the variable-by-relation convention for its selected matrix;
the usual Jacobian convention is its transpose. -/
theorem pointJacobianMinor_eq_map_transpose
    (P : Algebra.PreSubmersivePresentation K S ι σ) (x : S →ₐ[K] K) :
    pointJacobianMinor P x =
      ((aeval (fun k => x (P.val k))).mapMatrix P.jacobiMatrix).transpose := by
  ext i j
  simp [pointJacobianMinor, pointJacobian, P.jacobiMatrix_apply]

/-- Evaluation of the algebraic Jacobian agrees with the determinant of the
selected ordinary Jacobian minor at the point. -/
theorem pointJacobianMinor_det
    (P : Algebra.PreSubmersivePresentation K S ι σ) (x : S →ₐ[K] K) :
    (pointJacobianMinor P x).det = x P.jacobian := by
  rw [pointJacobianMinor_eq_map_transpose, Matrix.det_transpose, ← AlgHom.map_det]
  rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply]
  exact (MvPolynomial.comp_aeval_apply P.val x P.jacobiMatrix.det).symm

/-- A submersive presentation has a nonzero selected Jacobian determinant at
every field-valued point. -/
theorem pointJacobianMinor_det_ne_zero
    (P : Algebra.SubmersivePresentation K S ι σ) (x : S →ₐ[K] K) :
    (pointJacobianMinor P.toPreSubmersivePresentation x).det ≠ 0 := by
  rw [pointJacobianMinor_det]
  exact (P.jacobian_isUnit.map x).ne_zero

/-- The selected square minor has full rank. -/
theorem pointJacobianMinor_rank
    (P : Algebra.SubmersivePresentation K S ι σ) (x : S →ₐ[K] K) :
    (pointJacobianMinor P.toPreSubmersivePresentation x).rank = Fintype.card σ :=
  Matrix.rank_of_det_ne_zero (pointJacobianMinor_det_ne_zero P x)

/-- The full Jacobian of all relations has full row rank, not merely the square
minor singled out in the definition of a submersive presentation. -/
theorem pointJacobian_rank [Fintype ι]
    (P : Algebra.SubmersivePresentation K S ι σ) (x : S →ₐ[K] K) :
    (pointJacobian P.toPresentation x).rank = Fintype.card σ := by
  apply le_antisymm (Matrix.rank_le_card_height _)
  calc
    Fintype.card σ =
        (pointJacobianMinor P.toPreSubmersivePresentation x).rank :=
      (pointJacobianMinor_rank P x).symm
    _ ≤ (pointJacobian P.toPresentation x).rank :=
      Matrix.rank_submatrix_le _ id P.map

/-- Standard smoothness supplies a finite polynomial presentation with full
Jacobian row rank at a given field-valued point. -/
theorem exists_pointJacobian_full_row_rank [Algebra.IsStandardSmooth K S]
    (x : S →ₐ[K] K) :
    ∃ (n m : ℕ) (P : Algebra.SubmersivePresentation K S (Fin n) (Fin m)),
      (pointJacobian P.toPresentation x).rank = m := by
  classical
  obtain ⟨ι', σ', hσ, hι, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := K) (S := S)
  let : Finite σ' := hσ
  let : Finite ι' := hι
  let : Fintype ι' := Fintype.ofFinite ι'
  let : Fintype σ' := Fintype.ofFinite σ'
  let Q := P.reindex (Fintype.equivFin ι').symm (Fintype.equivFin σ').symm
  refine ⟨Fintype.card ι', Fintype.card σ', Q, ?_⟩
  simpa using pointJacobian_rank Q x

end

end OAI.AlgebraicGeometry.Foundations.Scheme.StandardSmoothJacobian.Algebraic
-- Based on PolynomialImplicit.lean

/-! # Polynomial Implicit -/

namespace OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialImplicit

noncomputable section

/-!
# Local graphs of regular complex polynomial zero sets

These are analytic lemmas about actual polynomial evaluation on finite-dimensional
complex vector spaces. The regularity hypothesis is the invertibility of the
specified partial derivative. No assertion identifying that hypothesis with
scheme-theoretic smoothness is made in this file.
-/

open Filter
open scoped _root_.Topology ContDiff

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Evaluation of a multivariate complex polynomial is complex smooth of every
order, including the analytic order `ω`. -/
theorem contDiff_polynomial_eval (p : MvPolynomial ι ℂ) (n : ℕ∞ω) :
    ContDiff ℂ n (fun x : ι → ℂ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using hp.add hq
  | mul_X p i hp =>
      simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
        hp.mul (contDiff_apply ℂ ℂ i)

/-- Actual simultaneous evaluation, separating free and solved-for coordinates. -/
def splitPolynomialMap (P : κ → MvPolynomial (ι ⊕ κ) ℂ)
    (z : (ι → ℂ) × (κ → ℂ)) : κ → ℂ :=
  fun k => MvPolynomial.eval (Sum.elim z.1 z.2) (P k)

theorem contDiff_splitPolynomialMap (P : κ → MvPolynomial (ι ⊕ κ) ℂ)
    (n : ℕ∞ω) : ContDiff ℂ n (splitPolynomialMap P) := by
  apply contDiff_pi.mpr
  intro k
  apply (contDiff_polynomial_eval (P k) n).comp
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i => exact (contDiff_apply ℂ ℂ i).comp contDiff_fst
  | inr i => exact (contDiff_apply ℂ ℂ i).comp contDiff_snd

/-- A regular polynomial zero set is locally the graph of a complex analytic
function. The pointwise smoothness is `ContDiffAt ℂ ω`, mathlib's analytic order.
Both existence on a neighbourhood and uniqueness inside a neighbourhood of the
base point are asserted, rather than merely a one-way parametrization. -/
theorem exists_polynomial_zero_graph
    (P : κ → MvPolynomial (ι ⊕ κ) ℂ)
    (u : (ι → ℂ) × (κ → ℂ))
    (hu : splitPolynomialMap P u = 0)
    (hreg : (fderiv ℂ (splitPolynomialMap P) u ∘L
      ContinuousLinearMap.inr ℂ (ι → ℂ) (κ → ℂ)).IsInvertible) :
    ∃ ψ : (ι → ℂ) → (κ → ℂ),
      ψ u.1 = u.2 ∧
      ContDiffAt ℂ ω ψ u.1 ∧
      (∀ᶠ x in 𝓝 u.1, splitPolynomialMap P (x, ψ x) = 0) ∧
      (∀ᶠ z in 𝓝 u, splitPolynomialMap P z = 0 ↔ ψ z.1 = z.2) := by
  have hP := (contDiff_splitPolynomialMap P ω).contDiffAt (x := u)
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hP.implicitFunction hn hreg, hP.implicitFunction_apply_self hn hreg,
    hP.contDiffAt_implicitFunction hn hreg, ?_, ?_⟩
  · simpa only [hu] using hP.eventually_apply_implicitFunction hn hreg
  · simpa only [hu] using hP.eventually_apply_eq_iff_implicitFunction hn hreg

end

end OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialImplicit
-- Based on PolynomialDerivative.lean

/-! # Polynomial Derivative -/

namespace OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialDerivative

/-!
# Analytic derivatives are the formal polynomial partial derivatives

This identifies the analytic derivative used by the implicit function theorem
with the evaluated algebraic Jacobian, in ordinary complex coordinates.
-/

open scoped BigOperators ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem differentiable_polynomial_eval (p : MvPolynomial ι ℂ) :
    Differentiable ℂ (fun x : ι → ℂ => MvPolynomial.eval x p) :=
  (PolynomialImplicit.contDiff_polynomial_eval p 1).differentiable_one

/-- Each column of the analytic derivative is the corresponding evaluated
formal partial derivative. -/
theorem fderiv_polynomial_eval_single (p : MvPolynomial ι ℂ)
    (x : ι → ℂ) (i : ι) :
    fderiv ℂ (fun y : ι → ℂ => MvPolynomial.eval y p) x (Pi.single i 1) =
      MvPolynomial.eval x (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      simp only [map_add]
      rw [fderiv_fun_add (differentiable_polynomial_eval p x)
        (differentiable_polynomial_eval q x)]
      change
        fderiv ℂ (fun y : ι → ℂ => MvPolynomial.eval y p) x (Pi.single i 1) +
        fderiv ℂ (fun y : ι → ℂ => MvPolynomial.eval y q) x (Pi.single i 1) = _
      rw [hp, hq]
  | mul_X p j hp =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      rw [fderiv_fun_mul (differentiable_polynomial_eval p x)
        (differentiableAt_apply j x)]
      rw [(hasFDerivAt_apply j x).fderiv]
      change MvPolynomial.eval x p * (Pi.single i (1 : ℂ) : ι → ℂ) j +
        x j * fderiv ℂ (fun y : ι → ℂ => MvPolynomial.eval y p) x (Pi.single i 1) = _
      rw [hp]
      rw [MvPolynomial.pderiv_mul]
      simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X]
      by_cases h : i = j
      · subst j
        simp
        ring
      · simp [Pi.single_eq_of_ne (Ne.symm h), MvPolynomial.pderiv_X_of_ne (Ne.symm h),
          mul_comm]

/-- The full analytic differential is multiplication by the row of evaluated
formal partial derivatives. -/
theorem fderiv_polynomial_eval_apply (p : MvPolynomial ι ℂ)
    (x v : ι → ℂ) :
    fderiv ℂ (fun y : ι → ℂ => MvPolynomial.eval y p) x v =
      ∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i p) * v i := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, fderiv_polynomial_eval_single, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

end OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialDerivative
-- Based on JacobianRegularity.lean

/-! # Jacobian Regularity -/

namespace OAI.AlgebraicGeometry.ComplexPoints.Analytic.JacobianRegularity

noncomputable section

/-!
# Selected Jacobian minors and analytic regularity

The selected coordinates are given by the actual injective map in a
submersive presentation. We split all variables into those in its image and
its complement, preserving the ordering of the selected minor.
-/

open scoped Classical ContDiff _root_.Topology

open Filter

variable {ι σ : Type*}

/-- Variables outside the image of the chosen injection are free coordinates. -/
abbrev FreeCoordinates (s : σ → ι) := {i : ι // i ∉ Set.range s}

/-- Order the variables as free coordinates followed by the chosen coordinates.
The latter retain exactly the order of the selected Jacobian columns. -/
def selectedIndexEquiv (s : σ → ι) (hs : Function.Injective s) :
    FreeCoordinates s ⊕ σ ≃ ι :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective s hs)).trans
    (Equiv.sumComm _ _)).trans (Equiv.Set.sumCompl (Set.range s))

@[simp]
theorem selectedIndexEquiv_free (s : σ → ι) (hs : Function.Injective s)
    (i : FreeCoordinates s) : selectedIndexEquiv s hs (Sum.inl i) = i.val := by
  simp [selectedIndexEquiv, Equiv.Set.sumCompl]

@[simp]
theorem selectedIndexEquiv_selected (s : σ → ι) (hs : Function.Injective s)
    (j : σ) : selectedIndexEquiv s hs (Sum.inr j) = s j := by
  simp [selectedIndexEquiv, Equiv.Set.sumCompl]

@[simp]
theorem selectedIndexEquiv_symm_free (s : σ → ι) (hs : Function.Injective s)
    (i : FreeCoordinates s) : (selectedIndexEquiv s hs).symm i.val = Sum.inl i := by
  apply (selectedIndexEquiv s hs).injective
  simp

@[simp]
theorem selectedIndexEquiv_symm_selected (s : σ → ι) (hs : Function.Injective s)
    (j : σ) : (selectedIndexEquiv s hs).symm (s j) = Sum.inr j := by
  apply (selectedIndexEquiv s hs).injective
  simp

/-- Split a vector into its free coordinates and its selected coordinates. -/
def splitCoordinates (s : σ → ι) (x : ι → ℂ) :
    (FreeCoordinates s → ℂ) × (σ → ℂ) :=
  (fun i => x i.val, fun j => x (s j))

/-- Recombining the two coordinate blocks recovers every original coordinate. -/
theorem splitCoordinates_reconstruct (s : σ → ι) (hs : Function.Injective s)
    (x : ι → ℂ) :
    (Sum.elim (splitCoordinates s x).1 (splitCoordinates s x).2) ∘
      (selectedIndexEquiv s hs).symm = x := by
  have h : Sum.elim (splitCoordinates s x).1 (splitCoordinates s x).2 =
      x ∘ selectedIndexEquiv s hs := by
    funext j
    cases j with
    | inl i => simp [splitCoordinates]
    | inr j => simp [splitCoordinates]
  rw [h]
  funext i
  simp

/-- The selected/free coordinate decomposition is an actual linear equivalence. -/
def selectedCoordinateLinearEquiv (s : σ → ι) (hs : Function.Injective s) :
    (ι → ℂ) ≃ₗ[ℂ] (FreeCoordinates s → ℂ) × (σ → ℂ) where
  toFun := splitCoordinates s
  invFun z := Sum.elim z.1 z.2 ∘ (selectedIndexEquiv s hs).symm
  left_inv := splitCoordinates_reconstruct s hs
  right_inv z := by
    ext j <;> simp [splitCoordinates]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Rewrite the actual polynomial relations in the selected/free coordinates. -/
def selectedPolynomialFamily (s : σ → ι) (hs : Function.Injective s)
    (P : σ → MvPolynomial ι ℂ) : σ → MvPolynomial (FreeCoordinates s ⊕ σ) ℂ :=
  fun j => MvPolynomial.rename (selectedIndexEquiv s hs).symm (P j)

/-- The reindexed relations have exactly the original values. -/
theorem selectedPolynomialFamily_eval (s : σ → ι) (hs : Function.Injective s)
    (P : σ → MvPolynomial ι ℂ) (x : ι → ℂ) (j : σ) :
    MvPolynomial.eval (Sum.elim (splitCoordinates s x).1 (splitCoordinates s x).2)
      (selectedPolynomialFamily s hs P j) = MvPolynomial.eval x (P j) := by
  rw [selectedPolynomialFamily, MvPolynomial.eval_rename, splitCoordinates_reconstruct]

/-- Differentiation in a selected block coordinate gives precisely that
selected column of the original formal Jacobian, with no rank-only replacement. -/
theorem selectedPolynomialFamily_pderiv_eval (s : σ → ι) (hs : Function.Injective s)
    (P : σ → MvPolynomial ι ℂ) (x : ι → ℂ) (j k : σ) :
    MvPolynomial.eval (Sum.elim (splitCoordinates s x).1 (splitCoordinates s x).2)
      (MvPolynomial.pderiv (Sum.inr k) (selectedPolynomialFamily s hs P j)) =
      MvPolynomial.eval x (MvPolynomial.pderiv (s k) (P j)) := by
  rw [selectedPolynomialFamily, ← selectedIndexEquiv_symm_selected s hs k,
    MvPolynomial.pderiv_rename (selectedIndexEquiv s hs).symm.injective,
    MvPolynomial.eval_rename, splitCoordinates_reconstruct]

section FiniteCoordinates

variable [Fintype ι]

/-- In finite dimensions, the coordinate splitting and its inverse are continuous. -/
def selectedCoordinateEquiv (s : σ → ι) (hs : Function.Injective s) :
    (ι → ℂ) ≃L[ℂ] (FreeCoordinates s → ℂ) × (σ → ℂ) :=
  (selectedCoordinateLinearEquiv s hs).toContinuousLinearEquiv

@[simp]
theorem selectedCoordinateEquiv_apply (s : σ → ι) (hs : Function.Injective s)
    (x : ι → ℂ) : selectedCoordinateEquiv s hs x = splitCoordinates s x := rfl

end FiniteCoordinates

section Invertibility

variable [Fintype σ]

/-- An actual continuous linear map is invertible when its columns on the
standard basis form a matrix with nonzero determinant. -/
theorem isInvertible_of_matrix_columns (L : (σ → ℂ) →L[ℂ] (σ → ℂ))
    (M : Matrix σ σ ℂ)
    (hcolumns : ∀ i j, L (Pi.single j 1) i = M i j)
    (hdet : M.det ≠ 0) : L.IsInvertible := by
  have hM : LinearMap.toMatrix' L.toLinearMap = M := by
    ext i j
    simpa only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe] using hcolumns i j
  have hL : L.det ≠ 0 := by
    change LinearMap.det L.toLinearMap ≠ 0
    rw [← LinearMap.det_toMatrix', hM]
    exact hdet
  exact ⟨L.toContinuousLinearEquivOfDetNeZero hL, by simp⟩

end Invertibility

section PolynomialDifferential

variable [Fintype ι] [Fintype σ]

/-- The usual concatenation of free and selected coordinate vectors. -/
def sumCoordinateMap : ((ι → ℂ) × (σ → ℂ)) →L[ℂ] (ι ⊕ σ → ℂ) :=
  (LinearEquiv.sumArrowLequivProdArrow ι σ ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem sumCoordinateMap_apply (z : (ι → ℂ) × (σ → ℂ)) :
    sumCoordinateMap z = Sum.elim z.1 z.2 := rfl

@[simp]
theorem sumCoordinateMap_selected_single (j : σ) :
    (sumCoordinateMap (ι := ι)) (0, Pi.single j (1 : ℂ)) = Pi.single (Sum.inr j) 1 := by
  ext k
  cases k <;> simp [Pi.single_apply]

/-- The analytic derivative in each selected coordinate is the corresponding
formal partial derivative of the actual polynomial map. -/
theorem fderiv_splitPolynomialMap_selected_single
    (P : σ → MvPolynomial (ι ⊕ σ) ℂ)
    (u : (ι → ℂ) × (σ → ℂ)) (j k : σ) :
    (fderiv ℂ (PolynomialImplicit.splitPolynomialMap P) u (0, Pi.single j 1)) k =
      MvPolynomial.eval (Sum.elim u.1 u.2) (MvPolynomial.pderiv (Sum.inr j) (P k)) := by
  have hd : DifferentiableAt ℂ (PolynomialImplicit.splitPolynomialMap P) u :=
    (PolynomialImplicit.contDiff_splitPolynomialMap P 1).differentiable_one u
  have hc : HasFDerivAt (fun z => PolynomialImplicit.splitPolynomialMap P z k)
      ((fderiv ℂ (fun x => MvPolynomial.eval x (P k)) (sumCoordinateMap u)).comp
        sumCoordinateMap) u :=
    (PolynomialDerivative.differentiable_polynomial_eval (P k) (sumCoordinateMap u)).hasFDerivAt.comp u
      sumCoordinateMap.hasFDerivAt
  have h := congrArg (fun L => L (0, Pi.single j 1)) (fderiv_apply hd k)
  rw [hc.fderiv] at h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h
  rw [sumCoordinateMap_selected_single, PolynomialDerivative.fderiv_polynomial_eval_single] at h
  simpa only [sumCoordinateMap_apply] using h.symm

end PolynomialDifferential

variable {S : Type*} [CommRing S] [Algebra ℂ S]
variable [Fintype ι] [Fintype σ] [DecidableEq ι]

/-- The defining equations of a presentation, in its actual selected/free
coordinate splitting. -/
def presentationSplitPolynomials (P : Algebra.PreSubmersivePresentation ℂ S ι σ) :
    σ → MvPolynomial (FreeCoordinates P.map ⊕ σ) ℂ :=
  selectedPolynomialFamily P.map P.map_inj P.relation

/-- A field-valued point of the presented algebra in selected/free coordinates. -/
def presentationSplitPoint (P : Algebra.PreSubmersivePresentation ℂ S ι σ)
    (x : S →ₐ[ℂ] ℂ) : (FreeCoordinates P.map → ℂ) × (σ → ℂ) :=
  splitCoordinates P.map (fun i => x (P.val i))

omit [Fintype ι] [Fintype σ] [DecidableEq ι] in
/-- Every presented algebra point satisfies the actual reindexed equations. -/
theorem presentationSplitPoint_zero
    (P : Algebra.PreSubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    PolynomialImplicit.splitPolynomialMap (presentationSplitPolynomials P) (presentationSplitPoint P x) = 0 := by
  ext j
  change MvPolynomial.eval _ (selectedPolynomialFamily P.map P.map_inj P.relation j) = 0
  simp only [presentationSplitPoint]
  rw [selectedPolynomialFamily_eval]
  exact Foundations.Scheme.StandardSmoothJacobian.Algebraic.point_relation_zero P.toPresentation x j

/-- The partial analytic derivative is represented by precisely the selected
algebraic Jacobian minor at the algebra point. -/
theorem presentation_partialDerivative_columns
    (P : Algebra.PreSubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) (i j : σ) :
    ((fderiv ℂ (PolynomialImplicit.splitPolynomialMap (presentationSplitPolynomials P))
      (presentationSplitPoint P x)).comp
      (ContinuousLinearMap.inr ℂ (FreeCoordinates P.map → ℂ) (σ → ℂ)))
        (Pi.single j 1) i = Foundations.Scheme.StandardSmoothJacobian.Algebraic.pointJacobianMinor P x i j := by
  change (fderiv ℂ (PolynomialImplicit.splitPolynomialMap (presentationSplitPolynomials P))
    (presentationSplitPoint P x) (0, Pi.single j 1)) i = _
  rw [fderiv_splitPolynomialMap_selected_single]
  change MvPolynomial.eval _
      (MvPolynomial.pderiv (Sum.inr j)
        (selectedPolynomialFamily P.map P.map_inj P.relation i)) = _
  simp only [presentationSplitPoint]
  rw [selectedPolynomialFamily_pderiv_eval]
  rfl

/-- Submersive presentation data proves the exact analytic regularity hypothesis
of the implicit function theorem; no analytic rank assumption is added. -/
theorem standardSmooth_partialDerivative_isInvertible
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    ((fderiv ℂ (PolynomialImplicit.splitPolynomialMap
      (presentationSplitPolynomials P.toPreSubmersivePresentation))
      (presentationSplitPoint P.toPreSubmersivePresentation x)).comp
      (ContinuousLinearMap.inr ℂ (FreeCoordinates P.map → ℂ) (σ → ℂ))).IsInvertible := by
  apply isInvertible_of_matrix_columns _
    (Foundations.Scheme.StandardSmoothJacobian.Algebraic.pointJacobianMinor P.toPreSubmersivePresentation x)
  · exact presentation_partialDerivative_columns P.toPreSubmersivePresentation x
  · exact Foundations.Scheme.StandardSmoothJacobian.Algebraic.pointJacobianMinor_det_ne_zero P x

/-- At every field-valued point, the zero set of a standard-smooth presentation
is locally an actual complex analytic graph in its selected coordinates. -/
theorem exists_standardSmooth_zero_graph
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    let Q := presentationSplitPolynomials P.toPreSubmersivePresentation
    let u := presentationSplitPoint P.toPreSubmersivePresentation x
    ∃ ψ : (FreeCoordinates P.map → ℂ) → (σ → ℂ),
      ψ u.1 = u.2 ∧
      ContDiffAt ℂ ω ψ u.1 ∧
      (∀ᶠ y in 𝓝 u.1, PolynomialImplicit.splitPolynomialMap Q (y, ψ y) = 0) ∧
      (∀ᶠ z in 𝓝 u, PolynomialImplicit.splitPolynomialMap Q z = 0 ↔ ψ z.1 = z.2) := by
  exact PolynomialImplicit.exists_polynomial_zero_graph
    (presentationSplitPolynomials P.toPreSubmersivePresentation)
    (presentationSplitPoint P.toPreSubmersivePresentation x)
    (presentationSplitPoint_zero P.toPreSubmersivePresentation x)
    (standardSmooth_partialDerivative_isInvertible P x)

end

end OAI.AlgebraicGeometry.ComplexPoints.Analytic.JacobianRegularity


/-! # Presentation Dimension -/

namespace OAI.AlgebraicGeometry.Foundations.Scheme.PresentationDimension.Algebraic

noncomputable section

/-!
# Free-coordinate dimension of a submersive presentation

These finite-dimensional identities apply to the actual injection selecting
Jacobian columns. They identify the number of remaining coordinates with
mathlib's presentation dimension; they make no geometric dimension assertion.
-/

open scoped Classical

universe u v w t

variable {ι : Type w} {σ : Type t} [Fintype ι] [Fintype σ]

/-- The complement of the image of an injection has the expected finite size. -/
theorem card_complement_range (s : σ → ι) (hs : Function.Injective s) :
    Fintype.card {i : ι // i ∉ Set.range s} = Fintype.card ι - Fintype.card σ := by
  have hcard : Fintype.card (Set.range s) = Fintype.card σ :=
    (Fintype.card_congr (Equiv.ofInjective s hs)).symm
  simpa only [hcard] using Fintype.card_subtype_compl (fun i : ι => i ∈ Set.range s)

/-- Free coordinates and selected coordinates together account for every
coordinate, including the empty-index cases. -/
theorem card_complement_range_add (s : σ → ι) (hs : Function.Injective s) :
    Fintype.card {i : ι // i ∉ Set.range s} + Fintype.card σ = Fintype.card ι := by
  rw [card_complement_range s hs]
  exact Nat.sub_add_cancel (Fintype.card_le_of_injective s hs)

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- For a pre-submersive presentation, the number of unselected variables is
exactly its mathlib presentation dimension. -/
theorem card_free_variables_eq_dimension
    (P : Algebra.PreSubmersivePresentation R S ι σ) :
    Fintype.card {i : ι // i ∉ Set.range P.map} = P.dimension := by
  rw [card_complement_range P.map P.map_inj]
  simp only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card]

/-- The scalar coordinate space on the free variables has the same finite
dimension. This supplies the vector-space dimension for analytic chart work. -/
theorem finrank_free_variables_eq_dimension (K : Type*) [DivisionRing K]
    (P : Algebra.PreSubmersivePresentation R S ι σ) :
    Module.finrank K ({i : ι // i ∉ Set.range P.map} → K) = P.dimension := by
  rw [Module.finrank_pi, card_free_variables_eq_dimension P]

end

end OAI.AlgebraicGeometry.Foundations.Scheme.PresentationDimension.Algebraic
noncomputable section
namespace AffineLift
open OMA.S_wp_hodge_conjecture MvPolynomial Filter Set Topology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.JacobianRegularity
open OAI.AlgebraicGeometry.Foundations.Scheme.PresentationDimension.Algebraic
open scoped Classical ContDiff

variable {ι σ R : Type} [CommRing R] [Algebra ℂ R]

lemma lift (P : Algebra.Presentation ℂ R ι σ) (x : ι → ℂ)
    (h : ∀ j, eval x (P.relation j) = 0) :
    ∃ y : R →ₐ[ℂ] ℂ, (fun i => y (P.val i)) = x := by
  have le : RingHom.ker (aeval (R := ℂ) P.val) ≤ RingHom.ker (aeval (R := ℂ) x) := by
    rw [← P.ker_eq_ker_aeval_val,← P.span_range_relation_eq_ker, Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact h j
  refine ⟨AlgHom.liftOfSurjective _ P.aeval_val_surjective (aeval x) le, funext fun i => ?_⟩
  have e := AlgHom.liftOfSurjective_apply _ P.aeval_val_surjective (aeval x) le (MvPolynomial.X i)
  simpa only [aeval_X] using e

lemma eval_char (P : Algebra.Presentation ℂ R ι σ) (x : R →ₐ[ℂ] ℂ) (r : R) :
    eval (fun i => x (P.val i)) (P.σ r) = x r := by
  rw [← MvPolynomial.aeval_eq_eval,← MvPolynomial.comp_aeval_apply, P.aeval_val_σ]

lemma coords_inj (P : Algebra.Presentation ℂ R ι σ) (x y : R →ₐ[ℂ] ℂ)
    (h : (fun i => x (P.val i)) = fun i => y (P.val i)) : x = y := by
  ext r
  rw [← eval_char P x r,h,eval_char]

variable [Fintype ι]

lemma point_of_graph (P : Algebra.PreSubmersivePresentation ℂ R ι σ)
    (w : (FreeCoordinates P.map → ℂ) × (σ → ℂ))
    (h : PolynomialImplicit.splitPolynomialMap (presentationSplitPolynomials P) w = 0) :
    ∃ y : R →ₐ[ℂ] ℂ, presentationSplitPoint P y = w := by
  let e := selectedCoordinateEquiv P.map P.map_inj
  obtain ⟨u,rfl⟩ := e.surjective w
  obtain ⟨y,hy⟩ := lift P.toPresentation u (fun j => by
    rw [← selectedPolynomialFamily_eval P.map P.map_inj P.relation u j]
    exact congrFun h j)
  exact ⟨y,by rw [presentationSplitPoint,hy]; rfl⟩

lemma eval_split (P : Algebra.PreSubmersivePresentation ℂ R ι σ)
    (y : R →ₐ[ℂ] ℂ) (r : R) :
    eval ((selectedCoordinateEquiv P.map P.map_inj).symm (presentationSplitPoint P y))
      (P.σ r) = y r := by
  exact (congrArg (fun w => eval w (P.σ r))
    ((selectedCoordinateEquiv P.map P.map_inj).symm_apply_apply
      (fun i => y (P.val i)))).trans (eval_char P.toPresentation y r)

lemma split_inj (P : Algebra.PreSubmersivePresentation ℂ R ι σ) :
    Function.Injective (presentationSplitPoint P) :=
  fun a b h => coords_inj P.toPresentation a b
    ((selectedCoordinateEquiv P.map P.map_inj).injective h)
end AffineLift
end

noncomputable section
namespace AffineLift
open OMA.S_wp_hodge_conjecture MvPolynomial Filter Set Topology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.JacobianRegularity
open OAI.AlgebraicGeometry.Foundations.Scheme.PresentationDimension.Algebraic
open scoped Classical ContDiff

variable {R : Type} [CommRing R] [Algebra ℂ R] {d : ℕ}

def HasRegularChart (d : ℕ) (x : R →ₐ[ℂ] ℂ) : Prop :=
  ∃ (e : Fin d → R) (ψ : HChartSpace d → R →ₐ[ℂ] ℂ),
    let a := fun i => x (e i)
    ψ a = x ∧
    (∀ r, ContDiffAt ℂ ω (fun z => ψ z r) a) ∧
    (∀ᶠ z in 𝓝 a, (fun i => ψ z (e i)) = z) ∧
    ∀ᶠ y : R → ℂ in 𝓝 (fun r => x r), ∀ φ : R →ₐ[ℂ] ℂ, y = ⇑φ →
      ψ (fun i => φ (e i)) = φ

set_option maxHeartbeats 650000 in
lemma regular_of_submersive {ι σ : Type} [Fintype ι] [Fintype σ]
    (P : Algebra.SubmersivePresentation ℂ R ι σ) (hd : P.dimension = d)
    (x : R →ₐ[ℂ] ℂ) : HasRegularChart d x := by
  let A := P.toPreSubmersivePresentation
  let ie : Fin d ≃ FreeCoordinates P.map :=
    (Fintype.equivFinOfCardEq ((card_free_variables_eq_dimension A).trans hd)).symm
  let e : Fin d → R := fun i => P.val (ie i).val
  let a := fun i => x (e i)
  let m : HChartSpace d → (FreeCoordinates A.map → ℂ) := fun z i => z (ie.symm i)
  have cm : ContDiff ℂ ω m := contDiff_pi.mpr fun i => contDiff_apply ℂ ℂ (ie.symm i)
  have em : ∀ y : R →ₐ[ℂ] ℂ, m (fun i => y (e i)) = (presentationSplitPoint A y).1 := by
    intro y
    funext i
    simp only [m,e,ie.apply_symm_apply]
    rfl
  have ma : m a = (presentationSplitPoint A x).1 := em x
  obtain ⟨φ,hφ,dφ,sφ,uφ⟩ := exists_standardSmooth_zero_graph P x
  let g := fun z => (m z, φ (m z))
  have dg : ContDiffAt ℂ ω g a :=
    cm.contDiffAt.prodMk ((ma.symm ▸ dφ : ContDiffAt ℂ ω φ (m a)).comp a cm.contDiffAt)
  let ψ := fun z => if h : ∃ y, presentationSplitPoint A y = g z then h.choose else x
  have hψ : ∀ᶠ z in 𝓝 a, presentationSplitPoint A (ψ z) = g z := by
    have tm : Tendsto m (𝓝 a) (𝓝 (presentationSplitPoint A x).1) :=
      ma ▸ cm.continuous.continuousAt
    filter_upwards [tm.eventually sφ] with z hz
    have h : ∃ y, presentationSplitPoint A y = g z := point_of_graph A (g z) hz
    unfold ψ
    split
    next hc => exact hc.choose_spec
    next hc => exact (hc h).elim
  refine ⟨e,ψ,?_,?_,?_,?_⟩
  · apply split_inj A
    rw [hψ.self_of_nhds]
    unfold g
    rw [ma]
    exact Prod.ext rfl hφ
  · intro r
    have dc := ((PolynomialImplicit.contDiff_polynomial_eval (A.σ r) ω).comp
      (selectedCoordinateEquiv A.map A.map_inj).symm.contDiff).contDiffAt.comp a dg
    apply dc.congr_of_eventuallyEq
    filter_upwards [hψ] with z hz
    simp only [Function.comp_apply,← hz,eval_split]
  · filter_upwards [hψ] with z hz
    ext i
    have k := congrFun (congrArg Prod.fst hz) (ie i)
    change ψ z (e i) = z (ie.symm (ie i)) at k
    exact k.trans (congrArg z (ie.symm_apply_apply i))
  · let v := fun y : R → ℂ => splitCoordinates A.map (fun i => y (A.val i))
    have cv : Continuous v := by unfold v splitCoordinates; fun_prop
    have cv' : Tendsto v (𝓝 (fun r => x r)) (𝓝 (presentationSplitPoint A x)) :=
      cv.continuousAt
    have ce : Continuous (fun y : R → ℂ => fun i => y (e i)) := by fun_prop
    have ce' : Tendsto (fun y : R → ℂ => fun i => y (e i)) (𝓝 (fun r => x r)) (𝓝 a) :=
      ce.continuousAt
    filter_upwards [cv'.eventually uφ,ce'.eventually hψ] with y hv hy
    rintro b rfl
    apply split_inj A
    rw [hy]
    unfold g
    rw [em b]
    exact Prod.ext rfl (hv.mp (presentationSplitPoint_zero A b))

lemma regular_of_standard [Algebra.IsStandardSmoothOfRelativeDimension d ℂ R]
    (x : R →ₐ[ℂ] ℂ) : HasRegularChart d x := by
  obtain ⟨ι,σ,hs,hi,P,hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := d) (R := ℂ) (S := R)
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  exact regular_of_submersive P hP x
end AffineLift
end

noncomputable section
namespace AffineLift
open OMA.S_wp_hodge_conjecture MvPolynomial Filter Set Topology
open scoped ContDiff

variable {d n : ℕ} {x : HSpace n} {X : Set (HSpace n)}

def Local (d : ℕ) (X : Set (HSpace n)) (x : HSpace n) : Prop :=
    ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → HChartSpace (n+1)) (h : HSpace n → HChartSpace d),
      HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

theorem germ_chart (a : HChartSpace d) (g : HChartSpace d → HChartSpace (n+1))
    (h : HSpace n → HChartSpace d)
    (dg : ContDiffAt ℂ ω g a) (dh : ContDiffAt ℝ ω h x)
    (nz : g a ≠ 0) (ga : projPt (g a) = x)
    (hg : ∀ᶠ u in 𝓝 a, projPt (g u) ∈ X ∧ h (projPt (g u)) = u)
    (hh : ∀ᶠ y in 𝓝[X] x, projPt (g (h y)) = y) :
    Local d X x := by
  let f := fun u => projPt (g u)
  have gx : f a = x := ga
  have hx : h x = a := ga ▸ hg.self_of_nhds.2
  have ds : ContDiffAt ℝ 1 f a := by
    have ce : {z : HChartSpace (n+1) | z ≠ 0} ∈ 𝓝 (g a) :=
      isOpen_ne_fun continuous_id continuous_const |>.mem_nhds nz
    have cd := ((contDiffOn_projPt n).contDiffAt ce).of_le (m := 1) (by simp [CInf])
    exact cd.comp a ((dg.restrict_scalars ℝ).of_le (by simp))
  have dh' : ContDiffAt ℝ 1 h x := dh.of_le (by simp)
  have V0 : ∀ᶠ y in 𝓝 x, (y ∈ X → f (h y) = y) ∧ DifferentiableAt ℝ h y :=
    (eventually_nhdsWithin_iff.mp hh).and
      ((dh'.eventually (by simp)).mono fun _ c => c.differentiableAt (by simp))
  obtain ⟨V,hV,ov,xV⟩ := mem_nhds_iff.mp V0
  have fV : ∀ᶠ u in 𝓝 a, f u ∈ V := ds.continuousAt (ov.mem_nhds (gx.symm ▸ xV))
  have U0 := fV.and (hg.and ((dg.continuousAt.eventually_ne nz).and
    ((dg.eventually (by simp)).and (ds.eventually (by simp)))))
  obtain ⟨U,hU,ou,aU⟩ := mem_nhds_iff.mp U0
  refine ⟨U,V ∩ interior (h ⁻¹' U),g,h,⟨ou,?_,?_⟩,ov.inter isOpen_interior,?_,?_,?_,?_,?_⟩
  · exact fun u hu => ((hU hu).2.2.2.1.differentiableAt (by simp)).differentiableWithinAt
  · exact fun u hu => ⟨(hU hu).2.2.1,(hU hu).2.1.1⟩
  · exact ⟨xV,mem_interior_iff_mem_nhds.mpr (dh.continuousAt (ou.mem_nhds (hx.symm ▸ aU)))⟩
  · ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      have e : h (f u) ∈ U := by rwa [(hU hu).2.1.2]
      exact ⟨(hU hu).2.1.1,(hU hu).1,mem_interior_iff_mem_nhds.mpr
        ((hV (hU hu).1).2.continuousAt (ou.mem_nhds e))⟩
    · rintro ⟨hy,yV,yU⟩
      exact ⟨h y,(show y ∈ h ⁻¹' U from interior_subset yU),(hV yV).1 hy⟩
  · exact fun _ hy => (hV hy.2.1).2.continuousAt.continuousWithinAt
  · exact fun _ hu => (hU hu).2.1.2
  intro u hu
  have cg : DifferentiableAt ℝ f u := (hU hu).2.2.2.2.differentiableAt (by simp)
  have ch : DifferentiableAt ℝ h (f u) := (hV (hU hu).1).2
  have e : (h ∘ f) =ᶠ[𝓝 u] id :=
    (eventually_mem_set.mpr (ou.mem_nhds hu)).mono fun _ hv => (hU hv).2.1.2
  have e' := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u ch cg, fderiv_id] at e'
  exact Function.LeftInverse.injective (g := fderiv ℝ h (f u))
    (fun v => DFunLike.congr_fun e' v)
end AffineLift
end

noncomputable section
namespace AffineLift
open OMA.S_wp_hodge_conjecture MvPolynomial Filter Topology Set
open scoped ContDiff Classical
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialImplicit

abbrev Poly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
variable {n : ℕ} {X : Set (HSpace n)}
def normVec (i : Fin (n+1)) (x : HSpace n) : HChartSpace (n+1) :=
  fun j => x (j,i)/x (i,i)
lemma normVec_at {i : Fin (n+1)} {z : HChartSpace (n+1)} (hz : z i = 1) :
    normVec i (projPt z) = z := by
  have h : z ≠ 0 := fun e => one_ne_zero (hz.symm.trans (congrFun e i))
  ext j
  simp only [normVec,projPt,hz,star_one,mul_one]
  rw [div_div_div_cancel_right₀ (GraphAtlas.normSum_ne_zero' h),div_one]

lemma patch_at (hx : ProjAlg n X) {x : HSpace n} (h : x ∈ X)
    {i : Fin (n+1)} (hi : x (i,i) ≠ 0) :
    normVec i x i = 1 ∧ projPt (normVec i x) = x := by
  obtain ⟨_,_,e⟩ := hx
  obtain ⟨z,_,rfl,_⟩ := (e x).mp h
  have zi : z i ≠ 0 := by
    intro ez
    exact hi (by simp [projPt,ez])
  have w : ((z i)⁻¹ • z) i = 1 := inv_mul_cancel₀ zi
  have nw := normVec_at w
  have eq := GraphAtlas.projPt_smul z (inv_ne_zero zi)
  rw [eq] at nw
  rw [nw]
  exact ⟨w,eq⟩

lemma normVec_cd {i : Fin (n+1)} {x : HSpace n} (hi : x (i,i) ≠ 0) :
    ContDiffAt ℝ ω (normVec i) x := by
  apply contDiffAt_pi.mpr
  intro j
  simp only [normVec,div_eq_mul_inv]
  exact ((contDiff_apply ℝ ℂ (j,i)).contDiffAt).mul
    (((contDiff_apply ℝ ℂ (i,i)).contDiffAt).inv hi)

abbrev CR (I : Ideal (Poly n)) := Poly n ⧸ I

def AffineAt (X : Set (HSpace n)) (i : Fin (n+1)) (I : Ideal (Poly n)) : Prop :=
  ∀ z, (∀ p ∈ I, eval z p = 0) ↔ z i = 1 ∧ projPt z ∈ X

def a (I : Ideal (Poly n)) (j : Fin (n+1)) : CR I :=
  Ideal.Quotient.mkₐ ℂ I (MvPolynomial.X j)

def rep (I : Ideal (Poly n)) (r : CR I) : Poly n :=
  (Ideal.Quotient.mkₐ_surjective ℂ I r).choose

lemma eval_a (I : Ideal (Poly n)) (φ : CR I →ₐ[ℂ] ℂ) (p : Poly n) :
    eval (φ ∘ a I) p = φ (Ideal.Quotient.mkₐ ℂ I p) := by
  exact DFunLike.congr_fun (aeval_unique (φ.comp (Ideal.Quotient.mkₐ ℂ I))).symm p

def read (I : Ideal (Poly n)) (i : Fin (n+1)) (y : HSpace n) (r : CR I) : ℂ :=
  eval (normVec i y) (rep I r)

lemma read_cd (I : Ideal (Poly n)) {i : Fin (n+1)} {y : HSpace n}
    (hi : y (i,i) ≠ 0) (r : CR I) : ContDiffAt ℝ ω (fun b => read I i b r) y :=
  ((contDiff_polynomial_eval (rep I r) ω).restrict_scalars ℝ).contDiffAt.comp y (normVec_cd hi)

lemma read_point {I : Ideal (Poly n)} {i : Fin (n+1)} (hi : AffineAt X i I)
    (φ : CR I →ₐ[ℂ] ℂ) :
    φ ∘ a I ≠ 0 ∧ projPt (φ ∘ a I) ∈ X ∧ read I i (projPt (φ ∘ a I)) = ⇑φ := by
  have he : (φ ∘ a I) i = 1 ∧ projPt (φ ∘ a I) ∈ X := by
    apply (hi _).mp
    intro p hp
    rw [eval_a,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
  refine ⟨fun e => one_ne_zero (he.1.symm.trans (congrFun e i)),he.2,?_⟩
  ext r
  unfold read
  rw [normVec_at he.1,eval_a]
  exact congrArg φ (Ideal.Quotient.mkₐ_surjective ℂ I r).choose_spec

lemma read_surj (hx : ProjAlg n X) {I : Ideal (Poly n)} {i : Fin (n+1)}
    (hi : AffineAt X i I) {x : HSpace n} (h : x ∈ X) (hz : x (i,i) ≠ 0) :
    ∃ φ : CR I →ₐ[ℂ] ℂ, read I i x = ⇑φ ∧ projPt (φ ∘ a I) = x := by
  obtain ⟨hw,e⟩ := patch_at hx h hz
  have hI := (hi (normVec i x)).mpr ⟨hw,by rwa [e]⟩
  let φ := Ideal.Quotient.liftₐ I (aeval (normVec i x)) hI
  have eq : φ ∘ a I = normVec i x := by
    funext j
    exact aeval_X (normVec i x) j
  have ey : projPt (φ ∘ a I) = x := eq.symm ▸ e
  exact ⟨φ,ey ▸ (read_point hi φ).2.2,ey⟩
end AffineLift
end

-- Source: https://github.com/openai/math/tree/42907c9e999cc00d6abe7a50bfc1023250edd1b9/lean/OAI/AlgebraicGeometry/Foundations/Scheme/LocalizationComplexPoints.lean
-- Credit: OpenAI, Apache-2.0 (2026-10-26). Adapted localization formulas.

/-! # Localization Complex Points -/

namespace OAI.AlgebraicGeometry.Foundations.Scheme.LocalizationComplexPoints.Algebraic

noncomputable section

/-!
# Field-valued points of a principal localization

Restriction along `A → A[g⁻¹]` identifies field-valued characters of the
localization with characters of `A` at which `g` does not vanish. The inverse
is the universal-property extension, with an explicit fractional evaluation
formula and compatibility with algebra morphisms.
-/

universe u v w

variable {K : Type u} {S : Type v}
variable [Field K] [CommRing S] [Algebra K S]

/-- Extend a field-valued point to a principal localization when the inverted
element does not vanish at that point. -/
def localizePoint (x : S →ₐ[K] K) (g : S) (hg : x g ≠ 0) :
    Localization.Away g →ₐ[K] K :=
  IsLocalization.Away.liftAlgHom (S := Localization.Away g) (f := x) g
    (isUnit_iff_ne_zero.mpr hg)

@[simp]
theorem localizePoint_algebraMap (x : S →ₐ[K] K) (g : S) (hg : x g ≠ 0)
    (a : S) : localizePoint x g hg (algebraMap S (Localization.Away g) a) = x a := by
  simp [localizePoint]

/-- The localized character restricts to the original character. -/
@[simp]
theorem localizePoint_comp (x : S →ₐ[K] K) (g : S) (hg : x g ≠ 0) :
    (localizePoint x g hg).comp (Algebra.algHom K S (Localization.Away g)) = x := by
  ext a
  exact localizePoint_algebraMap x g hg a

/-- A character extension to this localization is unique. -/
theorem localizePoint_unique (x : S →ₐ[K] K) (g : S) (hg : x g ≠ 0)
    (y : Localization.Away g →ₐ[K] K)
    (hy : y.comp (Algebra.algHom K S (Localization.Away g)) = x) :
    y = localizePoint x g hg := by
  apply IsLocalization.algHom_ext (Submonoid.powers g)
  exact hy.trans (localizePoint_comp x g hg).symm

/-- Restricting a character from a principal localization gives a character
at which the inverted element is nonzero. -/
def localizationPointRestrict (g : S) (y : Localization.Away g →ₐ[K] K) :
    {x : S →ₐ[K] K // x g ≠ 0} :=
  ⟨y.comp (Algebra.algHom K S (Localization.Away g)), by
    exact isUnit_iff_ne_zero.mp
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map y)⟩

/-- Field-valued points of `A[g⁻¹]` are exactly points of `A` where `g ≠ 0`. -/
def localizationPointEquiv (g : S) :
    (Localization.Away g →ₐ[K] K) ≃ {x : S →ₐ[K] K // x g ≠ 0} where
  toFun := localizationPointRestrict g
  invFun x := localizePoint x.val g x.property
  left_inv y := by
    symm
    apply localizePoint_unique
    rfl
  right_inv x := by
    apply Subtype.ext
    exact localizePoint_comp x.val g x.property

@[simp]
theorem localizationPointEquiv_apply_val (g : S)
    (y : Localization.Away g →ₐ[K] K) :
    (localizationPointEquiv g y).val =
      y.comp (Algebra.algHom K S (Localization.Away g)) := rfl

@[simp]
theorem localizationPointEquiv_symm_apply (g : S)
    (x : {x : S →ₐ[K] K // x g ≠ 0}) :
    (localizationPointEquiv g).symm x = localizePoint x.val g x.property := rfl

/-- Evaluating an extended character is a quotient of two evaluations on the
original algebra. The numerator and exponent depend only on the localized element. -/
theorem localizePoint_eq_div_sec (x : S →ₐ[K] K) (g : S) (hg : x g ≠ 0)
    (z : Localization.Away g) :
    localizePoint x g hg z =
      x (IsLocalization.Away.sec g z).1 / (x g) ^ (IsLocalization.Away.sec g z).2 := by
  apply (eq_div_iff (pow_ne_zero _ hg)).mpr
  have h := congrArg (localizePoint x g hg)
    (IsLocalization.Away.sec_spec (S := Localization.Away g) g z)
  simpa only [map_mul, localizePoint_algebraMap, map_pow] using h
end
end OAI.AlgebraicGeometry.Foundations.Scheme.LocalizationComplexPoints.Algebraic

namespace AffineLift
open AlgebraicGeometry

variable {R : Type} [CommRing R] [Algebra ℂ R] {d : ℕ}

theorem principal_of_smooth
    (hs : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))))
    (x : R →ₐ[ℂ] ℂ) :
    ∃ g : R, x g ≠ 0 ∧ Algebra.IsStandardSmoothOfRelativeDimension d ℂ (Localization.Away g) := by
  have hr : RingHom.Locally (@RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap ℂ R) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).mp hs
  obtain ⟨S,hS,h⟩ := hr
  obtain ⟨g,hg,hx⟩ : ∃ g ∈ S, x g ≠ 0 := by
    by_contra! hn
    have hz : (⊤ : Ideal R) ≤ RingHom.ker x := by
      rw [← hS,Ideal.span_le]
      exact fun r h => hn r h
    have e : x 1 = 0 := hz (show (1 : R) ∈ (⊤ : Ideal R) from trivial)
    exact one_ne_zero ((map_one x).symm.trans e)
  refine ⟨g,hx,?_⟩
  rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap,IsScalarTower.algebraMap_eq ℂ R]
  exact h g hg
end AffineLift

noncomputable section
namespace AffineLift
open OMA.S_wp_hodge_conjecture Filter Topology Set
open scoped ContDiff
variable {R : Type} [CommRing R] [Algebra ℂ R] {n d : ℕ} {X : Set (HSpace n)}

theorem local_of_chart
    (p : R →ₐ[ℂ] ℂ) (cp : HasRegularChart d p) (a : Fin (n+1) → R)
    (b : HSpace n → R → ℂ)
    (ha : ∀ φ : R →ₐ[ℂ] ℂ, (φ ∘ a) ≠ 0 ∧ projPt (φ ∘ a) ∈ X ∧
      b (projPt (φ ∘ a)) = ⇑φ)
    (db : ∀ r, ContDiffAt ℝ ω (fun x => b x r) (projPt (p ∘ a)))
    (hb : ∀ᶠ y in 𝓝[X] (projPt (p ∘ a)),
      ∃ φ : R →ₐ[ℂ] ℂ, b y = ⇑φ ∧ projPt (φ ∘ a) = y) :
    Local d X (projPt (p ∘ a)) := by
  obtain ⟨e,ψ,he,dψ,hu,hv⟩ := cp
  let u := fun i => p (e i)
  let g := fun z : HChartSpace d => (ψ z) ∘ a
  let h := fun x => b x ∘ e
  have eu : g u = p ∘ a := by unfold g u; rw [he]
  apply germ_chart u g h
  · exact contDiffAt_pi.mpr fun i => dψ (a i)
  · exact contDiffAt_pi.mpr fun i => db (e i)
  · rw [eu]
    exact (ha p).1
  · rw [eu]
  · filter_upwards [hu] with z hz
    refine ⟨(ha _).2.1,?_⟩
    unfold h g
    rw [(ha _).2.2]
    exact hz
  · have cv : Tendsto b (𝓝[X] (projPt (p ∘ a))) (𝓝 (fun r => p r)) := by
      have cb : ContinuousWithinAt b X (projPt (p ∘ a)) :=
        (continuousAt_pi.mpr fun r => (db r).continuousAt).continuousWithinAt
      unfold ContinuousWithinAt at cb
      rwa [(ha p).2.2] at cb
    filter_upwards [hb,cv.eventually hv] with y hy key
    obtain ⟨φ,hφ,eq⟩ := hy
    have hψ : ψ (h y) = φ := by unfold h; rw [hφ]; exact key φ hφ
    unfold g
    rw [hψ]
    exact eq

end AffineLift
end

noncomputable section
namespace AffineLift
open OMA.S_wp_hodge_conjecture Filter Topology Set
open AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.LocalizationComplexPoints.Algebraic
open scoped ContDiff
variable {d n : ℕ} {X : Set (HSpace n)}

lemma localize_chart {R : Type} [CommRing R] [Algebra ℂ R]
    (p : R →ₐ[ℂ] ℂ)
    (hs : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))))
    (a : Fin (n+1) → R) (b : HSpace n → R → ℂ)
    (ha : ∀ φ : R →ₐ[ℂ] ℂ, (φ ∘ a) ≠ 0 ∧ projPt (φ ∘ a) ∈ X ∧ b (projPt (φ ∘ a)) = ⇑φ)
    (db : ∀ r, ContDiffAt ℝ ω (fun x => b x r) (projPt (p ∘ a)))
    (hb : ∀ᶠ y in 𝓝[X] (projPt (p ∘ a)),
      ∃ φ : R →ₐ[ℂ] ℂ, b y = ⇑φ ∧ projPt (φ ∘ a) = y) :
    Local d X (projPt (p ∘ a)) := by
  obtain ⟨g,hg,std⟩ := principal_of_smooth hs p
  let A := Localization.Away g
  let i := algebraMap R A
  let a' := i ∘ a
  let b' := fun (x : HSpace n) (r : A) =>
      b x (IsLocalization.Away.sec g r).1 / (b x g) ^ (IsLocalization.Away.sec g r).2
  let p' := localizePoint p g hg
  have eq (φ : R →ₐ[ℂ] ℂ) (hφ : φ g ≠ 0) : (localizePoint φ g hφ) ∘ a' = φ ∘ a :=
    funext fun j => localizePoint_algebraMap φ g hφ (a j)
  have eqb (φ : R →ₐ[ℂ] ℂ) (hφ : φ g ≠ 0) (x : HSpace n) (hx : b x = ⇑φ) :
      b' x = ⇑(localizePoint φ g hφ) := by
    ext r
    unfold b'
    rw [hx,localizePoint_eq_div_sec]
  have bg : b (projPt (p ∘ a)) g ≠ 0 := by rwa [(ha p).2.2]
  have pe : p' ∘ a' = p ∘ a := eq p hg
  rw [← pe]
  refine local_of_chart p' (regular_of_standard p') a' b' ?_ ?_ ?_
  · intro θ
    let v := localizationPointRestrict g θ
    obtain ⟨hne,hm,hc⟩ := ha v.val
    refine ⟨hne,hm,?_⟩
    exact (eqb v.val v.property _ hc).trans
      (congrArg (fun ψ : A →ₐ[ℂ] ℂ => (⇑ψ : A → ℂ)) (localizePoint_unique v.val g v.property θ rfl).symm)
  · intro r
    rw [pe]
    simp only [b',div_eq_mul_inv]
    exact (db _).mul (((db g).pow _).inv (pow_ne_zero _ bg))
  rw [pe]
  filter_upwards [hb,((db g).continuousAt.eventually_ne bg).filter_mono nhdsWithin_le_nhds] with y hy hne
  obtain ⟨φ,hφ,e⟩ := hy
  have hφg : φ g ≠ 0 := by rwa [hφ] at hne
  exact ⟨localizePoint φ g hφg,eqb φ hφg y hφ,by rw [eq,e]⟩

theorem analytic_chart (hx : ProjAlg n X) {x : HSpace n} (h : x ∈ X)
    {I : Ideal (Poly n)} {i : Fin (n+1)} (hi : x (i,i) ≠ 0)
    (hc : AffineAt X i I)
    (hs : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap ℂ (CR I))))) :
    Local d X x := by
  obtain ⟨p,_,he⟩ := read_surj hx hc h hi
  rw [← he]
  refine localize_chart p hs (a I) (read I i) (read_point hc) ?_ ?_
  · rw [he]
    exact read_cd I hi
  rw [he]
  have hv : ∀ᶠ y in 𝓝 x, y (i,i) ≠ 0 := (continuous_apply (i,i)).continuousAt.eventually_ne hi
  filter_upwards [self_mem_nhdsWithin,hv.filter_mono nhdsWithin_le_nhds] with y hy hne
  exact read_surj hx hc hy hne

/-- Algebraic smoothness on ordinary affine patches of the actual embedded locus
    implies the real projective chart and holomorphic lift conditions of OMA. -/
theorem smoothProj_of_affine_smooth (hx : ProjAlg n X) (conn : IsConnected X)
    (hs : ∀ x ∈ X, ∃ (i : Fin (n+1)) (I : Ideal (MvPolynomial (Fin (n+1)) ℂ)),
      x (i,i) ≠ 0 ∧
      (∀ z, (∀ p ∈ I, MvPolynomial.eval z p = 0) ↔ z i = 1 ∧ projPt z ∈ X) ∧
      SmoothOfRelativeDimension d
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (n+1)) ℂ ⧸ I))))) :
    SmoothProj n d X := by
  refine ⟨hx,conn,?_⟩
  intro x h
  obtain ⟨_,_,hi,hc,hs⟩ := hs x h
  exact analytic_chart hx h hi hc hs
end AffineLift
end

noncomputable section
namespace AffineLift
open AlgebraicGeometry CategoryTheory OMA.S_wp_hodge_conjecture Set Metric Filter Topology
variable {n d : ℕ} {S : Set (HSpace n)} {x y : HSpace n}

lemma proj_cont {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    (hg : HolLiftInto S U g) : ContinuousOn (fun u => projPt (g u)) U :=
  fun u hu => (GraphAtlas.projector_diff (hg.2.2 u hu).1).continuousAt.comp_continuousWithinAt
    (hg.2.1.continuousOn u hu)

lemma component_open (h : Local d S y) (hy : y ∈ connectedComponentIn S x) :
    connectedComponentIn S x ∈ 𝓝[S] y := by
  obtain ⟨U,V,g,b,hg,hv,ym,im,cb,inv,_⟩ := h
  have ys := connectedComponentIn_subset S x hy
  let f := fun u => projPt (g u)
  have ymf : y ∈ f '' U := by rw [show f '' U = S ∩ V from im]; exact ⟨ys,ym⟩
  obtain ⟨a,ha,ea⟩ := ymf
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hg.1 a ha
  have pre := (convex_ball a r).isPreconnected.image f ((proj_cont hg).mono sub)
  have incl : f '' ball a r ⊆ S := by
    rintro _ ⟨u,hu,rfl⟩
    exact (hg.2.2 u (sub hu)).2
  have inside : f '' ball a r ⊆ connectedComponentIn S x := by
    rw [connectedComponentIn_eq hy]
    exact pre.subset_connectedComponentIn ⟨a,mem_ball_self hr,ea⟩ incl
  have b0 : b y = a := (congrArg b ea.symm).trans (inv a ha)
  rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hv.mem_nhds ym))]
  have hb : ball a r ∈ 𝓝 (b y) := by rw [b0]; exact ball_mem_nhds _ hr
  filter_upwards [(cb y ⟨ys,ym⟩).preimage_mem_nhdsWithin hb,self_mem_nhdsWithin] with z hz hzs
  rw [← im] at hzs
  obtain ⟨u,hu,rfl⟩ := hzs
  exact inside ⟨u,by simpa only [mem_preimage,inv u hu] using hz,rfl⟩

lemma sub_chart {T : Set (HSpace n)} (h : Local d S y) (sub : T ⊆ S) (ho : T ∈ 𝓝[S] y) :
    Local d T y := by
  obtain ⟨U,V,g,b,hg,hv,ym,im,cb,inv,inj⟩ := h
  obtain ⟨W,hw,yw,inc⟩ := mem_nhdsWithin.mp ho
  let f := fun u => projPt (g u)
  refine ⟨U ∩ f ⁻¹' W,V ∩ W,g,b,⟨(proj_cont hg).isOpen_inter_preimage hg.1 hw,
    hg.2.1.mono inter_subset_left,fun u hu => ⟨(hg.2.2 u hu.1).1,inc ⟨hu.2,(hg.2.2 u hu.1).2⟩⟩⟩,
    hv.inter hw,⟨ym,yw⟩,?_,cb.mono (fun z hz => ⟨sub hz.1,hz.2.1⟩),
    fun u hu => inv u hu.1,fun u hu => inj u hu.1⟩
  change f '' (U ∩ f ⁻¹' W) = _
  change f '' U = _ at im
  rw [image_inter_preimage,im]
  exact Subset.antisymm (fun _ h => ⟨inc ⟨h.2,h.1.1⟩,h.1.2,h.2⟩)
    (fun _ h => ⟨⟨sub h.1,h.2.1⟩,h.2.2⟩)

lemma component_chart (h : ∀ y ∈ S, Local d S y) (hs : IsCompact S) (hx : x ∈ S) :
    SmoothProj n d (connectedComponentIn S x) ∧
    ∀ z ∈ connectedComponentIn S x, connectedComponentIn S x ∈ 𝓝[S] z := by
  have op := fun z (hz : z ∈ connectedComponentIn S x) =>
    component_open (h z (connectedComponentIn_subset S x hz)) hz
  have loc := fun z (hz : z ∈ connectedComponentIn S x) =>
    sub_chart (h z (connectedComponentIn_subset S x hz)) (connectedComponentIn_subset S x) (op z hz)
  have con : IsConnected (connectedComponentIn S x) :=
    ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩
  have cl : IsClosed (connectedComponentIn S x) := closure_subset_iff_isClosed.mp <|
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset _ _) hs.isClosed)
  have cp := hs.of_isClosed_subset cl (connectedComponentIn_subset S x)
  exact ⟨⟨GenericFiber.smooth_chow (a := d) ⟨cp,con,loc⟩,con,loc⟩,op⟩

end AffineLift
end
open OMA.S_wp_hodge_conjecture Set Filter Topology
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro N d X S sx sc m M F I alg plots into lifts sec
  have loc : ∀ x ∈ M, AffineLift.Local d M x := by
    intro x hx
    obtain ⟨i,J,hi,eq,sm⟩ := plots x hx
    exact AffineLift.analytic_chart alg hx hi eq sm
  have ci : ContinuousOn I S := by
    intro x hx
    obtain ⟨L,dL,hL⟩ := sec x hx
    have e := hL.mono fun _ h => h.1.symm
    exact dL.continuousAt.continuousWithinAt.congr_of_eventuallyEq
      (e.filter_mono (nhdsWithin_mono _ sx)) ((eventually_nhdsWithin_iff.mp e).self_of_nhds (sx hx))
  have im : I '' S ⊆ M := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨L,dL,hL⟩ := sec x hx
    exact (mem_of_mem_nhdsWithin (sx hx) hL).2.1
  obtain ⟨y,hy⟩ := sc.nonempty
  let R := connectedComponentIn M (I y)
  have sub : R ⊆ M := connectedComponentIn_subset _ _
  have si : I '' S ⊆ R :=
    (sc.image I ci).isPreconnected.subset_connectedComponentIn (mem_image_of_mem I hy) im
  obtain ⟨smooth,op⟩ := AffineLift.component_chart loc (GraphAtlas.projective_compact alg)
    (im (mem_image_of_mem I hy))
  have hf : SegreGraph.LocallyLifted R F := by
    intro x hx
    obtain ⟨f,cf,hf⟩ := lifts x (sub hx)
    exact ⟨f,cf,hf.mono fun _ h hz => h (sub hz)⟩
  obtain ⟨b,B,_,A,J,sm,_,da,dj,left,right,rows⟩ :=
    SegreGraph.compact_model smooth (hf.hol d)
  refine ⟨b,B,A,fun z => J (I z) z,sm,?_,da,rows,?_⟩
  · intro z hz
    obtain ⟨hr,hf,_⟩ := right z hz
    rw [← hf]
    exact into (sub hr)
  intro x hx
  obtain ⟨L,dL,hL⟩ := sec x hx
  have lx := (mem_of_mem_nhdsWithin (sx hx) hL).1
  have inside : ∀ᶠ z in 𝓝[M] (L x), z ∈ R := by
    rw [lx]
    exact op _ (si (mem_image_of_mem I hx))
  refine ⟨fun z => J (L z) z,dj.contDiffAt.comp _ (dL.prodMk contDiffAt_id),?_⟩
  filter_upwards [hL,(dL.continuousAt.eventually (eventually_nhdsWithin_iff.mp inside)).filter_mono
    nhdsWithin_le_nhds] with z hz h
  obtain ⟨eq,hz,hf⟩ := hz
  have ri : I z ∈ R := by rw [eq] at h; exact h hz
  obtain ⟨mb,_,he⟩ := left _ ri
  rw [hf] at mb he
  exact ⟨by rw [eq],mb,he⟩
