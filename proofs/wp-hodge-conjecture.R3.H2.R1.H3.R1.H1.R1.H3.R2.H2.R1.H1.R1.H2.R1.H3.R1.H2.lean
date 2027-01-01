import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib
-- Credit: @drdedge. Step of @Zihanbubu.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/428532
-- Credit: @William7743 for smooth projective domination, @drdedge for the earlier adaptation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/427979
-- Credit: @drdedge for connectedness, using the projective geometry of @William7743 and @longvvy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1.H1.R1.H3.lean

-- Credit: @Zihanbubu for the rank hypotheses in #421832.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421832
-- Credit: @William7743 for implicit coordinates, slice_rank and the hyperplane chart argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a97cdc1beae15b09c737cc670f14120008f638f/proofs/wp-hodge-conjecture.R1.H3.R1.H1.R2.H1.lean#L9124-L9356
-- Credit: @longvvy for the projective model and @William7743 for lift comparison.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363294
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400267

/-!
# One smooth divisor model through a finite family of small supports

Take equations of a common degree for the union and form the projective
incidence with their direction. A smooth model dominates a component
projecting onto X. Cut the source down to the original dimension while
preserving surjectivity. Every fibre over the union is infinite. Otherwise
a linear form avoiding the finitely many directions gives a holomorphic
function whose zero set is locally too small, by the maximum principle
on translated discs and the Hausdorff dimension of a projection.
A smooth connected hyperplane section now meets every required fibre.
-/

-- Credit: @drdedge adapting @William7743's #400606, with its source credits retained.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/98ef0f2ba43be92f412666939106721f5583028c/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.lean



-- Credit: the k = d lemmas (patch_domain_null, patch_image_null, row_in_patch, smoothProj_smallSupport)
-- are a port of @Baseball6438's lefttosolve desk notes 458328-458391, auxiliary defs inlined.
-- Credit: @matthewalbert-tech for the R2 projective and chain lemmas below.
namespace SupportLiftBase

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set
open scoped BigOperators

theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Projective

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

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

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

theorem projAlg_empty' (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    constructor
    · intro h
      exact absurd h (Set.notMem_empty x)
    · rintro ⟨z, _, _, h⟩
      have h1 := h 1 (Set.mem_singleton 1)
      simp at h1

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

theorem projAlg_union {n : ℕ} {A B : Set (HSpace n)} (hA : ProjAlg n A) (hB : ProjAlg n B) :
    ProjAlg n (A ∪ B) := by
  obtain ⟨E₁, hE₁h, hE₁⟩ := hA
  obtain ⟨E₂, hE₂h, hE₂⟩ := hB
  refine ⟨{h | ∃ f ∈ E₁, ∃ g ∈ E₂, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hE₁h f hf
    obtain ⟨e₂, he₂⟩ := hE₂h g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨z, hz, rfl, h1⟩ := (hE₁ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, h1 f hf, zero_mul]
      · obtain ⟨z, hz, rfl, h2⟩ := (hE₂ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, h2 g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hall⟩
      by_cases h1 : ∀ f ∈ E₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hE₁ _).mpr ⟨z, hz, rfl, h1⟩)
      · push_neg at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

end Projective

section TopCase

theorem patch_domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
      (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} = 0 := by
  let S : Submodule ℝ (Fin (d + 1) → Fin (n + 1) → ℂ) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a _ _ + b _ _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change r • a _ _ = 0
        rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Fin (d + 1) → Fin (n + 1) → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

theorem patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (patch_domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin (d + 1) → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a.castSucc i)) M := by fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin (d + 1) → Fin (n + 1) → ℂ => g (fun a : Fin d => A a.castSucc i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

theorem row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin (d + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} := by
  let M : Fin (d + 1) → Fin (n + 1) → ℂ := fun j l =>
    if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : (fun a : Fin d => M a.castSucc i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  try dsimp only
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

/-- Port of @Baseball6438's theorem: d+1 generic hyperplanes miss a smooth d-dimensional X. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin (d + 1) → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g x (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U x ∧ g x (fun a : Fin d => M a.castSucc i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (d + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

end TopCase
end SupportLiftBase

/-! For the geometric input, project to a hypersurface and work over roots
of the discriminant. Separate colliding sections by successive blowups.
Orders along arcs through the boundary control termination. We keep the
coordinate maps of the smooth branches, with their dimension bounds.

Adaptations include the chain and analytic arguments of @scipher888
(#366223), the common-projection argument of @zxcipo753 and @William7743,
and the argument for two generators in Mathlib/FieldTheory/PrimitiveElement.lean
at 0df444a360eaa60ab8c11dca51a86af692955474. Sources are identified below.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Uniform bound for a scalar family, using the directional Cauchy
-- argument of @scipher888, PR #366223. The radius and sup bound
-- here are independent of the chosen cochain.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- The one-dimensional Cauchy bounds below adapt @scipher888, PR #366223.
-- Keep the complex derivative. We need continuity and a local Lipschitz
-- estimate on this derivative itself in the tangent incidence argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H3.R2.lean
-- Credit: @William7743. Git blob e38dc31754be1de08b49089995469873308b2fc8.
-- The concluding witness is retained, with a specified evaluation at the original matrix.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H1.R1.H2.R1.lean
-- Credit: @William7743 with earlier sources marked below. Only elementary
-- scaling and homogenization facts are duplicated to isolate dependencies.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R1.lean
-- Adapted from the common-projection argument of @zxcipo753 and
-- @William7743, reductions/wp-hodge-conjecture.R2.H3.R2.lean, lines 254–273.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/reductions/wp-hodge-conjecture.R2.H1.R1.H2.R1.lean#L275-L278
-- Countability argument from @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Reused from @scipher888, PR #366223.
-- Modified convexity to star convexity. Extracted and adapted the retraction chain map.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Reused from @scipher888, PR #366223.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H2.R1.H1.lean (verified merged Git blob)
-- Reused from @scipher888, PR #366223.
-- Expose the subdivision operators and their carrier identities.
-- The two-open-sets bound below is strengthened to arbitrary chains,
-- simultaneously with the iteration count. No cycle is assumed.

noncomputable section

-- UniformCauchy
namespace SmallHodge
open Set Filter Metric
open scoped Topology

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
  have hfd_bound := bounded_local_derivative hr₀pos hpos hU hr₀sub hg hM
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

-- UniformAnalytic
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

-- ComplexCharts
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

theorem ComplexCharts.HolAt.mul (hf : A.HolAt f x) (hg : A.HolAt g x) :
    A.HolAt (fun y => f y * g y) x :=
  fun e he hx => (hf e he hx).mul (hg e he hx)

theorem ComplexCharts.HolAt.congr (hf : A.HolAt f x) (h : f =ᶠ[𝓝 x] g) : A.HolAt g x := by
  intro e he hx
  have hlim : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [ContinuousAt,e.left_inv hx] using e.continuousAt_symm (e.map_source hx)
  exact (hf e he hx).congr_of_eventuallyEq (h.symm.comp_tendsto hlim)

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
end SmallHodge

-- AnalyticTables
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

theorem AnalyticTables.hol_of (b : R.B) (i) : A.Hol (R.U i) (AnalyticTables.atRow b i) :=
  b.property.2.1 i

theorem AnalyticTables.zero_of (b : R.B) (i x) (h : x ∉ R.U i) :
    AnalyticTables.atRow b i x = 0 := b.property.2.2 i x h

theorem AnalyticTables.norm_row (b : R.B) (i x) :
    ‖AnalyticTables.atRow b i x‖ ≤ ‖b‖ := norm_coe_le_norm b.val ⟨i,x⟩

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

-- TableMaps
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
end SmallHodge

-- BallTables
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

-- AnalyticIntegral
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

-- CauchyParameter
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

-- DirectionalHol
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

-- HolomorphicSmooth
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

-- AdaptedCoordinates
namespace SupportDimension
open Module LinearMap
variable {𝕜 E F W : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

def splitProjection (V : Submodule 𝕜 E) : E →L[𝕜] V :=
  V.subtype.leftInverse.toContinuousLinearMap

theorem splitProjection_fix (V : Submodule 𝕜 E) (x : V) : splitProjection V x.val = x :=
  LinearMap.leftInverse_apply_of_inj V.ker_subtype x

theorem splitProjection_zero (V : Submodule 𝕜 E) (x : E) (hx : x ∈ V)
    (hz : splitProjection V x = 0) : x = 0 := by
  let y : V := ⟨x,hx⟩
  have h : y = 0 := (splitProjection_fix V y).symm.trans hz
  exact congrArg Subtype.val h

theorem adapted_equiv (A : E →L[𝕜] F) :
    ∃ e : E ≃L[𝕜] (ker A.toLinearMap × LinearMap.range A.toLinearMap),
      (e : E →L[𝕜] _) = (splitProjection (ker A.toLinearMap)).prod
        ((splitProjection (LinearMap.range A.toLinearMap)).comp A) := by
  let K := ker A.toLinearMap
  let R := LinearMap.range A.toLinearMap
  let T := (splitProjection K).prod ((splitProjection R).comp A)
  have inj : Function.Injective T.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change (splitProjection K x,splitProjection R (A x)) = (0,0) at hx
    apply splitProjection_zero K x _ (congrArg Prod.fst hx)
    exact splitProjection_zero R (A x) ⟨x,rfl⟩ (congrArg Prod.snd hx)
  have eq : finrank 𝕜 E = finrank 𝕜 (K × R) := by
    rw [finrank_prod,add_comm]
    exact A.toLinearMap.finrank_range_add_finrank_ker.symm
  exact ⟨(LinearMap.linearEquivOfInjective T.toLinearMap inj eq).toContinuousLinearEquiv,rfl⟩
omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem kernel_of_maximal_rank (A : E →L[𝕜] F) (Q : F →L[𝕜] W)
    (rank : finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ finrank 𝕜 W)
    (onto : ∀ w : W, ∃ v, Q (A v) = w) (v : E) (hv : Q (A v) = 0) : A v = 0 := by
  let R := LinearMap.range A.toLinearMap
  let T := Q.toLinearMap.comp R.subtype
  have sur : Function.Surjective T := by
    intro w
    obtain ⟨x,hx⟩ := onto w
    exact ⟨⟨A x,x,rfl⟩,hx⟩
  have eq : finrank 𝕜 R = finrank 𝕜 W :=
    le_antisymm rank (LinearMap.finrank_le_finrank_of_surjective sur)
  have inj : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur
  have hz : (⟨A v,v,rfl⟩ : R) = 0 := inj (hv.trans (map_zero T).symm)
  exact congrArg Subtype.val hz
end SupportDimension

-- InversePatch
namespace SupportDimension
open Set Filter
open scoped Topology
variable {𝕜 E F : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem inverse_patch {f : E → F} {x : E} {e : E ≃L[𝕜] F}
    (smooth : ContDiffAt 𝕜 1 f x) (diff : HasFDerivAt f (e : E →L[𝕜] F) x) :
    ∃ g : F → E, g (f x) = x ∧ ContDiffAt 𝕜 1 g (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  let : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have st := smooth.hasStrictFDerivAt' diff one_ne_zero
  let h := st.toOpenPartialHomeomorph f
  have pt : h.symm (f x) = x := st.localInverse_apply_image
  refine ⟨h.symm,pt,?_,st.eventually_right_inverse,st.eventually_left_inverse⟩
  apply h.contDiffAt_symm (f₀' := e) st.image_mem_toOpenPartialHomeomorph_target
  · rw [pt]
    exact diff
  · rw [pt]
    exact smooth
end SupportDimension

-- ImmersionInverse
namespace SupportDimension
open Set Filter
open scoped Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem immersion_inverse {f : E → F} {u : E} (smooth : ContDiffAt ℂ 1 f u)
    (inj : Function.Injective (fderiv ℂ f u)) :
    ∃ g : F → E, DifferentiableAt ℂ g (f u) ∧ (∀ᶠ v in 𝓝 u, g (f v) = v) := by
  let A := fderiv ℂ f u
  let P := A.toLinearMap.leftInverse.toContinuousLinearMap
  have iden : P.comp A = ContinuousLinearMap.id ℂ E :=
    ContinuousLinearMap.ext (fun x => LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective A.toLinearMap from inj)) x)
  have der : HasFDerivAt (P ∘ f) ((ContinuousLinearEquiv.refl ℂ E) : E →L[ℂ] E) u := by
    have h := P.hasFDerivAt.comp u (smooth.differentiableAt one_ne_zero).hasFDerivAt
    change HasFDerivAt (P ∘ f) (P.comp A) u at h
    rw [iden] at h
    exact h
  obtain ⟨g,_,reg,_,ret⟩ := inverse_patch (P.contDiff.contDiffAt.comp u smooth) der
  exact ⟨g ∘ P,(reg.differentiableAt one_ne_zero).comp (f u) P.differentiableAt,ret⟩
end SupportDimension

-- SmoothInverse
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

-- HolomorphicC1
namespace SupportDimension
open OMA.S_wp_hodge_conjecture
open scoped Topology NNReal

lemma complex_derivative_lipschitz {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u₀ : HChartSpace d} (hu₀ : u₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall u₀ r ⊆ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ g) (Metric.closedBall u₀ r) := by
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let r₀ : ℝ := R / 2
  have hr₀pos : 0 < r₀ := by positivity
  have hr₀sub : Metric.closedBall u₀ r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith : r₀ < R)).trans hRsub
  have hcomp : IsCompact (Metric.closedBall u₀ r₀) := isCompact_closedBall u₀ r₀
  have hcont : ContinuousOn g (Metric.closedBall u₀ r₀) :=
    (hg.continuousOn).mono hr₀sub
  obtain ⟨M₀, hM₀⟩ := (hcomp.image_of_continuousOn hcont.norm).bddAbove
  let M : ℝ := max M₀ 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hM : ∀ w ∈ Metric.closedBall u₀ r₀, ‖g w‖ ≤ M := fun w hw =>
    le_trans (hM₀ ⟨w, hw, rfl⟩) (le_max_left _ _)
  have hfd_bound : ∀ u ∈ Metric.closedBall u₀ (r₀ / 2), ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
    intro u hu
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let γ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u + z • v₁)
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
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  have hfd_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 4), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 4),
      ‖fderiv ℂ g u₁ - fderiv ℂ g u₂‖ ≤ (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let δ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u₁ + z • v₁) - g (u₂ + z • v₁)
      have hmaps : ∀ u ∈ Metric.closedBall u₀ (r₀ / 4), ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 4),
          u + z • v₁ ∈ Metric.closedBall u₀ (r₀ / 2) := by
        intro u hu z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 4 + r₀ / 4 := by linarith
          _ = r₀ / 2 := by ring
      have hδ_diff : DiffContOnCl ℂ δ (Metric.ball 0 (r₀ / 4)) := by
        have h1 : DifferentiableOn ℂ (fun z : ℂ => g (u₁ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₁).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₁ hu₁ z hz)))
        have h2 : DifferentiableOn ℂ (fun z : ℂ => g (u₂ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₂).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₂ hu₂ z hz)))
        refine ⟨(h1.sub h2).mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact (h1.sub h2).continuousOn
      have hderiv_δ : HasDerivAt δ ((fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁) 0 := by
        have h1 : HasDerivAt (fun z : ℂ => g (u₁ + z • v₁)) ((fderiv ℂ g u₁) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₁) (u₁ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₁)))).hasFDerivAt
            have h0eq : u₁ + (0 : ℂ) • v₁ = u₁ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₁ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₁
          exact hgu.comp_hasDerivAt 0 hline
        have h2 : HasDerivAt (fun z : ℂ => g (u₂ + z • v₁)) ((fderiv ℂ g u₂) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₂) (u₂ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₂)))).hasFDerivAt
            have h0eq : u₂ + (0 : ℂ) • v₁ = u₂ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₂ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₂
          exact hgu.comp_hasDerivAt 0 hline
        exact h1.sub h2
      have hbd_sph : ∀ z ∈ Metric.sphere (0 : ℂ) (r₀ / 4), ‖δ z‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
        intro z hz
        have h1 := hg_lip (u₁ + z • v₁) (hmaps u₁ hu₁ z (Metric.sphere_subset_closedBall hz))
          (u₂ + z • v₁) (hmaps u₂ hu₂ z (Metric.sphere_subset_closedBall hz))
        have hsub : (u₁ + z • v₁) - (u₂ + z • v₁) = u₁ - u₂ := by abel
        simpa [δ, hsub] using h1
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 4)
        (C := (2 * M / r₀) * ‖u₁ - u₂‖) (by positivity) hδ_diff hbd_sph
      rw [hderiv_δ.deriv] at hca
      have hscale : (fderiv ℂ g u₁ - fderiv ℂ g u₂) v = (‖v‖ : ℂ) • (fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]; simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hEq : (2 * M / r₀) * ‖u₁ - u₂‖ / (r₀ / 4) = (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by field_simp; ring
      rw [hEq] at hca
      nlinarith
  refine ⟨r₀ / 4, by positivity,
    (Metric.closedBall_subset_closedBall (by linarith : r₀ / 4 ≤ r₀)).trans hr₀sub,
    ⟨8 * M / r₀ ^ 2,by positivity⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  exact hfd_lip u hu v hv

theorem complex_c1 {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u : HChartSpace d} (hu : u ∈ U) : ContDiffAt ℂ 1 g u := by
  obtain ⟨r,hr,sub,K,lip⟩ := complex_derivative_lipschitz hU hg hu
  refine contDiffAt_one_iff.mpr ⟨fderiv ℂ g,_,Metric.closedBall_mem_nhds u hr,
    lip.continuousOn,?_⟩
  exact fun v hv => (hg.differentiableAt (hU.mem_nhds (sub hv))).hasFDerivAt
end SupportDimension

-- MaximumSlice
namespace SupportDimension
open Set Filter Module Metric
open scoped Topology
variable {E F K W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

def derivativeRank (f : E → F) (x : E) : ℕ :=
  finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)

theorem maximum_rank {U : Set E} (ne : U.Nonempty) (f : E → F) :
    ∃ x ∈ U, ∀ y ∈ U, derivativeRank f y ≤ derivativeRank f x := by
  have fin : (derivativeRank f '' U).Finite := by
    apply (finite_le_nat (finrank ℝ E)).subset
    rintro _ ⟨x,_,rfl⟩
    exact (fderiv ℝ f x).toLinearMap.finrank_range_le
  obtain ⟨_,⟨x,hx,rfl⟩,max⟩ := Set.exists_max_image _ id fin (ne.image _)
  exact ⟨x,hx,fun y hy => max _ (mem_image_of_mem _ hy)⟩

theorem derivative_slice {f : E → F} {g : K × W → E} {z : K × W}
    (Q : F →L[ℝ] W) (df : DifferentiableAt ℝ f (g z)) (dg : DifferentiableAt ℝ g z)
    (proj : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2)
    (rank : derivativeRank f (g z) ≤ finrank ℝ W) :
    HasFDerivAt (fun u => f (g (u,z.2))) (0 : K →L[ℝ] F) z.1 := by
  let A := fderiv ℝ f (g z)
  let B := fderiv ℝ g z
  have chain : HasFDerivAt (fun v => f (g v)) (A.comp B) z :=
    df.hasFDerivAt.comp z dg.hasFDerivAt
  have snd : HasFDerivAt (fun t => Q (f (g t))) (ContinuousLinearMap.snd ℝ K W) z :=
    hasFDerivAt_snd.congr_of_eventuallyEq proj
  have eq := (Q.hasFDerivAt.comp z chain).unique snd
  have eval (v : K × W) : Q (A (B v)) = v.2 := DFunLike.congr_fun eq v
  have onto (w : W) : ∃ x, Q (A x) = w := ⟨B (0,w),eval (0,w)⟩
  have zero : (A.comp B).comp (ContinuousLinearMap.inl ℝ K W) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact kernel_of_maximal_rank A Q rank onto (B (v,0)) (eval (v,0))
  rw [← zero]
  exact chain.comp (f := fun u : K => (u,z.2)) z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)

theorem maximum_slice {f : E → F} {g : K × W → E} {z : K × W}
    (Q : F →L[ℝ] W) (dg : ContDiffAt ℝ 1 g z)
    (proj : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2)
    (good : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f (g t) ∧
      derivativeRank f (g t) ≤ finrank ℝ W) :
    ∀ᶠ u in 𝓝 z.1, f (g (u,z.2)) = f (g z) := by
  let G (u : K) := f (g (u,z.2))
  have tend : Tendsto (fun u => (u,z.2)) (𝓝 z.1) (𝓝 z) :=
    (continuousAt_id.prodMk_nhds continuousAt_const)
  have zero : ∀ᶠ u in 𝓝 z.1, HasFDerivAt G (0 : K →L[ℝ] F) u := by
    filter_upwards [tend.eventually (dg.eventually (by simp)),tend.eventually good,
      tend.eventually proj.eventually_nhds] with u d h p
    exact derivative_slice Q h.1 (d.differentiableAt one_ne_zero) p h.2
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp zero
  filter_upwards [ball_mem_nhds z.1 hr] with u hu
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z.1 r).isPreconnected
    (show DifferentiableOn ℝ G (ball z.1 r) from fun x hx =>
      (b hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (b hx).fderiv) hu (mem_ball_self hr)
end SupportDimension

-- SlicingDimension
namespace SupportDimension
open Set Filter Module
open scoped Topology ENNReal
variable {E F K W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma dim_projection_lower {S : Set E} {x : K} (p : E →L[ℝ] K)
    (near : ∀ᶠ y in 𝓝 x, y ∈ p '' S) :
    (finrank ℝ K : ℝ≥0∞) ≤ dimH S := by
  have eq := Real.dimH_of_mem_nhds (show p '' S ∈ 𝓝 x from near)
  exact eq.symm.le.trans (p.lipschitz.dimH_image_le S)

theorem local_slicing {U : Set E} {f : E → F} {g : K × W → E} {z : K × W}
    (P : E →L[ℝ] K) (Q : F →L[ℝ] W) (dg : ContDiffAt ℝ 1 g z)
    (ret : ∀ᶠ t in 𝓝 z, (P (g t),Q (f (g t))) = t)
    (good : ∀ᶠ t in 𝓝 z, g t ∈ U ∧ DifferentiableAt ℝ f (g t) ∧
      derivativeRank f (g t) ≤ finrank ℝ W) :
    (finrank ℝ W : ℝ≥0∞) ≤ dimH (f '' U) ∧
    (finrank ℝ K : ℝ≥0∞) ≤ dimH {x ∈ U | f x = f (g z)} := by
  have h₂ : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2 :=
    ret.mono (fun _ ht => congrArg Prod.snd ht)
  have slice := maximum_slice Q dg h₂ (good.mono (fun _ ht => ht.2))
  have left : Tendsto (fun u => (u,z.2)) (𝓝 z.1) (𝓝 z) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have right : Tendsto (fun w => (z.1,w)) (𝓝 z.2) (𝓝 z) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  constructor
  · apply dim_projection_lower (x := z.2) Q
    filter_upwards [right.eventually good,right.eventually h₂] with w hw eq
    exact ⟨f (g (z.1,w)),⟨g (z.1,w),hw.1,rfl⟩,eq⟩
  · apply dim_projection_lower (x := z.1) P
    filter_upwards [left.eventually good,left.eventually ret,slice] with u hu eq same
    exact ⟨g (u,z.2),⟨hu.1,same⟩,congrArg Prod.fst eq⟩

theorem slicing_dimension {U : Set E} {f : E → F} (op : IsOpen U) (ne : U.Nonempty)
    (smooth : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ x ∈ U, (finrank ℝ E : ℝ≥0∞) ≤ dimH (f '' U) + dimH {u ∈ U | f u = f x} := by
  obtain ⟨x,hx,max⟩ := maximum_rank ne f
  let A := fderiv ℝ f x
  let K := LinearMap.ker A.toLinearMap
  let W := LinearMap.range A.toLinearMap
  let P := splitProjection K
  let Q := splitProjection W
  let T (u : E) := (P u,Q (f u))
  have sm := smooth x hx
  have st : ContDiffAt ℝ 1 T x :=
    P.contDiff.contDiffAt.prodMk (Q.contDiff.contDiffAt.comp x sm)
  obtain ⟨e,eq⟩ := adapted_equiv A
  have der : HasFDerivAt T (e : E →L[ℝ] _) x := by
    rw [eq]
    exact P.hasFDerivAt.prodMk (Q.hasFDerivAt.comp x
      (sm.differentiableAt one_ne_zero).hasFDerivAt)
  obtain ⟨g,pt,dg,ret,_⟩ := inverse_patch st der
  have near : ∀ᶠ t in 𝓝 (T x), g t ∈ U :=
    dg.continuousAt.preimage_mem_nhds (op.mem_nhds (by rw [pt]; exact hx))
  have bounds := local_slicing (f := f) (U := U) P Q dg ret
    (near.mono fun _ hu => ⟨hu,(smooth _ hu).differentiableAt one_ne_zero,max _ hu⟩)
  rw [pt] at bounds
  refine ⟨x,hx,?_⟩
  have rank : finrank ℝ W + finrank ℝ K = finrank ℝ E :=
    A.toLinearMap.finrank_range_add_finrank_ker
  rw [← rank,Nat.cast_add]
  exact add_le_add bounds.1 bounds.2

theorem fibre_bound {U : Set E} {S : Set F} {f : E → F} (op : IsOpen U)
    (ne : U.Nonempty) (smooth : ∀ x ∈ U, ContDiffAt ℝ 1 f x)
    (into : MapsTo f U S) {b : ℝ≥0∞}
    (fibres : ∀ y ∈ S, dimH {x ∈ U | f x = y} ≤ b) :
    (finrank ℝ E : ℝ≥0∞) ≤ dimH S + b := by
  obtain ⟨x,hx,le⟩ := slicing_dimension op ne smooth
  exact le.trans (add_le_add (dimH_mono into.image_subset) (fibres _ (into hx)))
end SupportDimension

-- MetricLower
namespace SupportDimension
open Set Filter
open scoped Topology NNReal ENNReal

lemma pointwise_dim {E F : Type} [MetricSpace E] [MetricSpace F] [SecondCountableTopology E]
    {s : Set E} (h : E → F) (bound : ∀ x ∈ s, ∃ C : ℝ,
      ∀ᶠ y in 𝓝[s] x, dist (h y) (h x) ≤ C * dist y x) :
    dimH (h '' s) ≤ dimH s := by
  let A (i : ℕ × ℕ) := {x ∈ s | ∀ y ∈ s, dist y x < 1 / ((i.2 : ℝ)+1) →
    dist (h y) (h x) ≤ i.1 * dist y x}
  have cover : s ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨C,b⟩ := bound _ hx
    obtain ⟨k,hk⟩ := exists_nat_gt C
    obtain ⟨r,hr,near⟩ := Metric.mem_nhdsWithin_iff.mp b
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hr
    apply mem_iUnion.mpr
    refine ⟨(k,j),hx,fun y hy dist_lt => ?_⟩
    exact (near ⟨Metric.mem_ball.mpr (dist_lt.trans hj),hy⟩).trans
      (mul_le_mul_of_nonneg_right hk.le dist_nonneg)
  refine (dimH_mono (image_mono cover)).trans ?_
  rw [image_iUnion,dimH_iUnion]
  refine iSup_le fun i => le_trans ?_ (dimH_mono (show A i ⊆ s from fun _ h => h.1))
  apply dimH_image_le_of_locally_lipschitzOn
  intro x hx
  let r := 1 / ((i.2 : ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  let V := Metric.ball x (r/2) ∩ A i
  have near : V ∈ 𝓝[A i] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr))) self_mem_nhdsWithin
  refine ⟨(i.1 : ℝ≥0),V,near,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨hu,au⟩ v ⟨hv,av⟩
  have lut : dist u x < r/2 := Metric.mem_ball.mp hu
  have lvt : dist x v < r/2 := by rw [dist_comm]; exact Metric.mem_ball.mp hv
  have lt : dist u v < r := (dist_triangle _ x _).trans_lt (by linarith)
  simpa only [NNReal.coe_natCast] using av.2 u au.1 lt
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]

theorem chart_dim_le {U : Set E} {s : Set F} (f : E → F) (h : F → E)
    (image : f '' U = s) (continuous : ContinuousOn h s)
    (ret : ∀ x ∈ U, h (f x) = x)
    (diff : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (inj : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    dimH U ≤ dimH s := by
  have inv (z) (hz : z ∈ s) : f (h z) = z := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [ret x hx]
  have inc : U ⊆ h '' s := fun x hx => ⟨f x, by rw [← image]; exact mem_image_of_mem _ hx,ret x hx⟩
  refine (dimH_mono inc).trans (pointwise_dim h ?_)
  intro z hz
  have hu : h z ∈ U := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rwa [ret x hx]
  obtain ⟨K,_,hk⟩ :=
    (fderiv ℝ f (h z)).toLinearMap.injective_iff_antilipschitz.mp (inj _ hu)
  have ind : Topology.IsInducing (fderiv ℝ f (h z)) :=
    hk.isInducing (fderiv ℝ f (h z)).continuous
  obtain ⟨C,b⟩ := ((diff _ hu).hasFDerivAt.isTheta_sub ind).isBigO_symm.bound
  refine ⟨C,?_⟩
  filter_upwards [(continuous z hz).eventually b,self_mem_nhdsWithin] with y hy ys
  rw [dist_eq_norm,dist_eq_norm]
  simpa only [inv _ ys,inv _ hz] using hy
end SupportDimension

-- NoAlgInputs
namespace SupportDimension
open MvPolynomial Cardinal Set
variable {I J F K : Type} [Field F] [Field K] [Algebra F K]

lemma span_tuple (t : J → K) :
    let S := Algebra.adjoin F (range t)
    let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
    Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := by
  intro S v
  constructor
  intro x
  have mem : x ∈ Algebra.adjoin F (range v) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨q,hq⟩ := (Algebra.adjoin_range_eq_range_aeval F t).le x.property
    refine ⟨q, Subtype.ext ?_⟩
    change S.val (aeval v q) = x.val
    rw [comp_aeval_apply]
    exact hq
  exact isAlgebraic_algebraMap (⟨x,mem⟩ : Algebra.adjoin F (range v))

lemma algebraic_tuple [Finite J] (t : J → K) (ht : ¬ AlgebraicIndependent F t)
    (y : I → K) (hy : ∀ i, IsAlgebraic (Algebra.adjoin F (range t)) (y i))
    (u : J → MvPolynomial I F) :
    ¬ AlgebraicIndependent F ((aeval y) ∘ u) := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let B := Subalgebra.algebraicClosure S K
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr
    (fun a b h => Subtype.ext (congrArg (Subtype.val : B → K) h))
  have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := span_tuple t
  have inside (p : MvPolynomial I F) : aeval y p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact (B.restrictScalars F).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact B.mul_mem hp (hy i)
  intro hi
  let w : J → B := fun j => ⟨aeval y (u j), inside (u j)⟩
  have hw : AlgebraicIndependent F w :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars F) hi
  have bound := hw.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero] at bound
  have indep := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v bound).1
  exact ht (indep.map (f := S.val) Subtype.val_injective.injOn)

lemma algebraic_from_scale (t : J → K) (p : MvPolynomial J F)
    (hp : aeval (0 : J → K) p = 1) (z : K) (h : aeval (fun i => t i / z) p = 0) :
    IsAlgebraic (Algebra.adjoin F (range t)) z := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let w : J → Polynomial S := fun j => Polynomial.C (v j) * Polynomial.X
  let r : Polynomial S := aeval w p
  have eq (u : K) : Polynomial.aeval u r = aeval (fun j => t j * u) p := by
    let φ := (Polynomial.aeval u : Polynomial S →ₐ[S] K).restrictScalars F
    change φ (aeval w p) = _
    rw [comp_aeval_apply]
    have e : (fun j => φ (w j)) = fun j => t j * u := by
      funext j
      change Polynomial.aeval u (Polynomial.C (v j) * Polynomial.X) = _
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [e]
  have hr : r ≠ 0 := by
    intro hz
    have e := eq 0
    rw [hz, map_zero, show (fun j => t j * (0 : K)) = 0 from funext fun _ => mul_zero _, hp] at e
    exact zero_ne_one e
  apply IsAlgebraic.inv_iff.mp
  exact ⟨r,hr, by rw [eq]; simpa only [div_eq_mul_inv] using h⟩

lemma countable_equations [Finite I] (P : I → MvPolynomial J K) :
    ∃ F : Subfield K, Countable F ∧
      ∃ Q : I → MvPolynomial J F, ∀ i, ∀ y : J → K, aeval y (Q i) = aeval y (P i) := by
  classical
  let S : Set K := ⋃ i, ((P i).coeffs : Set K)
  have finite : S.Finite := finite_iUnion fun i => Finset.finite_toSet _
  let F := Subfield.closure S
  have ct : Countable F := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr finite.countable) le_rfl))
  have lift (i : I) : P i ∈ range (MvPolynomial.map (algebraMap F K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, Subfield.subset_closure (mem_iUnion.mpr ⟨i,hc⟩)⟩,rfl⟩
  choose Q hQ using show ∀ i, ∃ q : MvPolynomial J F,
      MvPolynomial.map (algebraMap F K) q = P i from lift
  refine ⟨F,ct,Q,?_⟩
  intro i y
  rw [← hQ i, aeval_map_algebraMap]
end SupportDimension

-- RowCertificate
namespace SupportDimension
open OMA.S_wp_hodge_conjecture SupportLiftBase
section Avoidance
open MvPolynomial
open scoped Pointwise
variable {σ τ : Type}

theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem row_certificate {n k : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ)
      (L : Fin (k+1) × Fin (n+1) → ℂ), eval L p = 1 ∧
      ∀ T : Fin (k+1) × Fin (n+1) → ℂ, eval T p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, T (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (k+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,L,hp,?_⟩
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩
end Avoidance
end SupportDimension

-- ColumnCertificate
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SupportLiftBase
variable {n k : ℕ}

lemma column_equations {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (L : Fin (k+1) × Fin (n+1) → ℂ) (P : Fin (n+1) → MvPolynomial (Fin (k+1)) ℂ),
      (∀ b, aeval (0 : Fin (k+1) → ℂ) (P b) = 1) ∧
      ∀ y, y ≠ 0 → projPt y ∈ Y →
      ∀ b, y b ≠ 0 → aeval (fun r => (∑ i, L (r,i) * y i) / y b) (P b) = 0 := by
  obtain ⟨p,L,one,good⟩ := row_certificate hY
  let V (b : Fin (n+1)) (ij : Fin (k+1) × Fin (n+1)) : MvPolynomial (Fin (k+1)) ℂ :=
    C (L ij) - if ij.2 = b then X ij.1 else 0
  let T (b : Fin (n+1)) (u : Fin (k+1) → ℂ) (ij : Fin (k+1) × Fin (n+1)) :=
    L ij - if ij.2 = b then u ij.1 else 0
  let P (b) := aeval (V b) p
  have e (b) (u : Fin (k+1) → ℂ) : aeval u (P b) = eval (T b u) p := by
    unfold P
    rw [comp_aeval_apply, aeval_eq_eval]
    have eq : (fun ij => aeval u (V b ij)) = T b u := by
      funext ij
      by_cases h : ij.2 = b <;> simp [V,T,h,aeval_eq_eval]
    rw [eq]
  refine ⟨L,P,?_,?_⟩
  · intro b
    rw [e, show T b 0 = L by funext ij; simp [T]]
    exact one
  intro y hy hmem b hb
  rw [e]
  by_contra nz
  obtain ⟨r,hr⟩ := good _ nz y hy hmem
  apply hr
  simp only [T, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, div_mul_cancel₀ _ hb, sub_self]
end SupportDimension

-- ProjectiveCoordinates
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SupportLiftBase
variable {n k : ℕ}

theorem coordinates_of_small {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ F : Subfield ℂ, Countable F ∧
      ∀ z, z ≠ 0 → projPt z ∈ Y →
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v) := by
  obtain ⟨L,P,one,eq⟩ := column_equations hY
  obtain ⟨F,ct,Q,hQ⟩ := countable_equations P
  have unit (i) : aeval (0 : Fin (k+1) → ℂ) (Q i) = 1 := by rw [hQ,one]
  refine ⟨F,ct,?_⟩
  intro z hz hy b hb
  let y := fun i => z i / z b
  let t := fun r => ∑ i, L (r,i) * y i
  have yb : y b = 1 := div_self hb
  have ny : y ≠ 0 := by
    intro h
    rw [h,Pi.zero_apply] at yb
    exact zero_ne_one yb
  have my : projPt y ∈ Y := by
    have e : y = (z b)⁻¹ • z := by funext i; simp [y,div_eq_mul_inv,mul_comm]
    rwa [e,projPt_smul _ (inv_ne_zero hb)]
  have rel (i) (hi : y i ≠ 0) : aeval (fun j => t j / y i) (Q i) = 0 := by
    rw [hQ]
    exact eq y ny my i hi
  have dep : ¬ AlgebraicIndependent F t := by
    intro ht
    have h := rel b (yb.symm ▸ one_ne_zero)
    rw [yb, show (fun j => t j / 1) = t by funext; simp] at h
    have zero := ht.eq_zero_of_aeval_eq_zero _ h
    have impossible := unit b
    rw [zero, map_zero] at impossible
    exact zero_ne_one impossible
  have alg (i) : IsAlgebraic (Algebra.adjoin F (range t)) (y i) := by
    by_cases zero : y i = 0
    · rw [zero]; exact isAlgebraic_zero
    exact algebraic_from_scale t (Q i) (unit i) _ (rel i zero)
  exact algebraic_tuple t dep y alg
end SupportDimension

-- PolynomialDerivative
namespace SupportDimension
open MvPolynomial
variable {F : Type} [Field F] {K : Type} [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma eval_derivative (x : Fin n → K) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    ∃ L : (Fin n → K) →L[K] K,
      HasStrictFDerivAt (fun y => aeval y p) L x ∧
      L (Pi.single i 1) = aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · simp only [aeval_C]
      exact hasStrictFDerivAt_const _ _
    · simp
  | add p q hp hq =>
    obtain ⟨P, dP, eP⟩ := hp
    obtain ⟨Q, dQ, eQ⟩ := hq
    refine ⟨P + Q, ?_, ?_⟩
    · simp only [map_add]
      exact dP.add dQ
    · simp only [_root_.add_apply, eP, eQ, map_add]
  | mul_X p j hp =>
    obtain ⟨P, dP, eP⟩ := hp
    let J : (Fin n → K) →L[K] K := ContinuousLinearMap.proj j
    have dJ : HasStrictFDerivAt (fun y : Fin n → K => y j) J x := J.hasStrictFDerivAt
    refine ⟨aeval x p • J + x j • P, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact dP.mul dJ
    · rw [_root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, eP, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : j = i
      · subst j
        simp [J, mul_comm, add_comm]
      · simp [J, h, Pi.single_eq_of_ne, mul_comm]
end SupportDimension

-- ReplaceDerivative
namespace SupportDimension
open MvPolynomial
variable {F K : Type} [Field F] [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma replace_bijective (i : Fin (n+1)) (x : Fin (n+1) → K)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → K) →L[K] ((Fin n → K) × K),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p)) L x ∧ Function.Bijective L := by
  obtain ⟨P, dP, eP⟩ := eval_derivative x i p
  let D : (Fin (n+1) → K) →L[K] (Fin n → K) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))
  let T := (D.prod P).toLinearMap
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro u hu
    have h₁ : D u = 0 := congrArg Prod.fst hu
    have h₂ : P u = 0 := congrArg Prod.snd hu
    have he : u = u i • (Pi.single i 1 : Fin (n+1) → K) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrFun h₁ a
    have hui : u i = 0 := by
      have hzero : P (u i • (Pi.single i 1 : Fin (n+1) → K)) = 0 :=
        (congrArg P he.symm).trans h₂
      rw [map_smul, eP, smul_eq_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hi
    exact he.trans (by rw [hui, zero_smul])
  have eqdim : Module.finrank K (Fin (n+1) → K) =
      Module.finrank K ((Fin n → K) × K) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
  have sur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim (f := T)).mp inj
  exact ⟨D.prod P,D.hasStrictFDerivAt.prodMk dP,inj,sur⟩
end SupportDimension

-- RegularRelation
section
open MvPolynomial

namespace SupportDimension
variable {F : Type} [Field F] [CharZero F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
omit [CharZero F] in
lemma partial_lower {p : MvPolynomial (Fin n) F} {i : Fin n}
    (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _
    (MvPolynomial.support_nonempty.mpr hp) (fun u => u.sum fun _ a => a)
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have h := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at h
  change (pderiv i p).support.sup (fun u => u.sum fun _ a => a) < _
  rw [he]
  exact h

lemma nonzero_partial (x : Fin n → K) (p : MvPolynomial (Fin n) F)
    (hp : p ≠ 0) (hz : aeval x p = 0) :
    ∃ i, pderiv i p ≠ 0 := by
  classical
  have h : ∃ m ∈ p.support, m ≠ 0 := by
    by_contra h
    have hmono : p = C (coeff 0 p) :=
      MvPolynomial.eq_monomial_of_support_subset_singleton
        (fun m hm => Classical.byContradiction fun hn => h ⟨m, hm, hn⟩)
    rw [hmono, aeval_C] at hz
    have hz' := (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp hz
    exact hp (hmono.trans (by rw [hz', map_zero]))
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi' : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let u := m - Finsupp.single i 1
  have hu : u + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi'
  have hnat : (u i : F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hnz : coeff u (pderiv i p) ≠ 0 := by
    rw [coeff_pderiv, hu]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hnat
  exact ⟨i, fun he => hnz (by rw [he, coeff_zero])⟩

lemma regular_relation (x : Fin n → K) (hx : ¬ AlgebraicIndependent F x) :
    ∃ p : MvPolynomial (Fin n) F, ∃ i : Fin n,
      aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ p : MvPolynomial (Fin n) F,
      p.totalDegree = d ∧ p ≠ 0 ∧ aeval x p = 0 := by
    by_contra h
    apply hx
    rw [algebraicIndependent_iff]
    intro p hp
    exact Classical.byContradiction fun hne => h ⟨_, p, rfl, hne, hp⟩
  obtain ⟨p, hd, hp, hz⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := nonzero_partial x p hp hz
  refine ⟨p, i, hz, fun he => ?_⟩
  have lower := partial_lower hi
  rw [hd] at lower
  exact Nat.find_min hex lower ⟨_, rfl, hi, he⟩
end SupportDimension
end

-- LocalChart
section
open Set MvPolynomial Filter
open scoped Topology NNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma local_lipschitz_cover {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    ∀ x ∈ s, ∃ (K : ℝ≥0) (g : V → U) (v : Set V), v ⊆ t ∧
      LipschitzOnWith K g v ∧ g '' v ∈ 𝓝[s] x := by
  intro x hx
  obtain ⟨L, hL⟩ := regular x hx
  let g := hL.localInverse f L x
  obtain ⟨K, v, hv, hvL⟩ := hL.to_localInverse.exists_lipschitzOnWith
  have hvf : ∀ᶠ y in 𝓝 x, f y ∈ v := hL.continuousAt.preimage_mem_nhds hv
  have hm : g '' (v ∩ t) ∈ 𝓝[s] x := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨{y | f y ∈ v ∧ g (f y) = y}, hvf.and hL.eventually_left_inverse, ?_⟩
    rintro y ⟨⟨hy, e⟩, hys⟩
    exact ⟨f y, ⟨hy, maps hys⟩, e⟩
  exact ⟨K,g,v ∩ t,inter_subset_right,hvL.mono inter_subset_left,hm⟩

lemma replace_regular (i : Fin (n+1)) (x : Fin (n+1) → ℂ)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p))
        (L : (Fin (n+1) → ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)) x := by
  obtain ⟨L,hL,bij⟩ := replace_bijective i x p hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquivOfContinuous L.continuous,hL⟩
end SupportDimension
end

-- AffineEstimate
section
open Set MvPolynomial Filter
open scoped Topology ENNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma dim_le_of_regular {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    [SecondCountableTopology U] (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    dimH s ≤ dimH t := by
  by_contra! h
  obtain ⟨x, hx, hd⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  obtain ⟨_, _, _, sub, lip, mem⟩ := local_lipschitz_cover s t f maps regular x hx
  exact (hd _ mem).not_ge (lip.dimH_image_le.trans (dimH_mono sub))

lemma dim_regular_piece (s : Set (Fin (n+1) → ℂ)) (i : Fin (n+1))
    (p : MvPolynomial (Fin (n+1)) F) :
    dimH {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0} ≤
      dimH ((fun x : Fin (n+1) → ℂ => x ∘ i.succAbove) '' s) := by
  refine le_trans ?_ ((LipschitzWith.prodMk_right (0 : ℂ)).dimH_image_le _)
  apply dim_le_of_regular _ _ (fun y => (y ∘ i.succAbove, aeval y p))
  · rintro y ⟨hy, he, _⟩
    exact ⟨y ∘ i.succAbove, ⟨y, hy, rfl⟩, by simp [he]⟩
  · rintro y ⟨_, _, hn⟩
    exact replace_regular i y p hn

lemma affine_bound (F : Type) [Field F] [CharZero F] [Algebra F ℂ]
    [Countable F] (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (s : Set (Fin n → ℂ))
    (h : ∀ x ∈ s, ∀ e : Fin (k+1) → Fin n, ¬ AlgebraicIndependent F (x ∘ e)) :
    dimH s ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  induction n with
  | zero =>
    rw [dimH_subsingleton (show s.Subsingleton from fun _ _ _ _ => Subsingleton.elim _ _)]
    exact bot_le
  | succ n ih =>
    by_cases hnk : n + 1 ≤ k
    · apply le_trans (dimH_mono (subset_univ s))
      rw [Real.dimH_univ_eq_finrank, finrank_real_of_complex, Module.finrank_pi,
        Fintype.card_fin]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hnk)
    have hk : k + 1 ≤ n + 1 := lt_of_not_ge hnk
    let := polys (n+1)
    let U (p : MvPolynomial (Fin (n+1)) F) (i : Fin (n+1)) :=
      {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0}
    have cover : s ⊆ ⋃ p, ⋃ i, U p i := by
      intro x hx
      have dep : ¬ AlgebraicIndependent F x :=
        fun hxi => h x hx (Fin.castLE hk) (hxi.comp _ (Fin.castLE_injective hk))
      obtain ⟨p, i, hp⟩ := regular_relation x dep
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨i, hx, hp⟩⟩
    refine (dimH_mono cover).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro p
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    refine (dim_regular_piece s i p).trans (ih _ ?_)
    rintro _ ⟨x, hx, rfl⟩ e
    exact h x hx (i.succAbove ∘ e)
end SupportDimension
end

-- ProjectiveEstimate
section
open Set MvPolynomial
open scoped Topology ENNReal
open OMA.S_wp_hodge_conjecture SupportLiftBase

namespace SupportDimension

lemma proj_smooth {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))

lemma projective_bound (F : Subfield ℂ) [Countable F]
    (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (S : Set (HSpace n))
    (h : ∀ x ∈ S, ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = x ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)) :
    dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  let s := {y : Fin (n+1) → ℂ | y ≠ 0 ∧
    ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)}
  have hsub : S ⊆ projPt '' s := by
    intro x hx
    obtain ⟨y, hy, he, hdep⟩ := h x hx
    exact ⟨y, ⟨hy, hdep⟩, he⟩
  refine (dimH_mono hsub).trans (le_trans ?_ (affine_bound F polys k (n+1)
    s (fun _ hy => hy.2)))
  apply dimH_image_le_of_locally_lipschitzOn
  intro y hy
  obtain ⟨K, V, hV, lip⟩ := (proj_smooth hy.1).exists_lipschitzOnWith
  exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, lip⟩

lemma normalized_lift {n k : ℕ} {F : Subfield ℂ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0)
    (h : ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)) :
    ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = projPt z ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e) := by
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! hzero
    exact hz (funext hzero)
  let y := fun i => z i / z b
  have hy : y = (z b)⁻¹ • z := by
    funext i
    simp [y, div_eq_mul_inv, mul_comm]
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [hy]
    exact smul_ne_zero (inv_ne_zero hb) hz
  · rw [hy, projPt_smul z (inv_ne_zero hb)]
  · intro e he
    apply h b hb (fun j => X (e j))
    simpa only [Function.comp_def, aeval_X, y] using he
end SupportDimension
end

-- AnalyticPatch
namespace SupportDimension
open Set Filter MvPolynomial
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma line_identity {U : Set E} {f : E → ℂ} {x : E}
    (op : IsOpen U) (cv : Convex ℝ U) (hd : DifferentiableOn ℂ f U)
    (hx : x ∈ U) (hz : f =ᶠ[𝓝 x] 0) :
    EqOn f 0 U := by
  intro y hy
  let path (t : ℂ) := (1-t) • x + t • y
  have der : Differentiable ℂ path :=
    ((differentiable_const _).sub differentiable_id).smul_const x |>.add
      (differentiable_id.smul_const y)
  have op' : IsOpen (path ⁻¹' U) := op.preimage der.continuous
  have ds : DifferentiableOn ℂ (f ∘ path) (path ⁻¹' U) :=
    hd.comp der.differentiableOn (fun _ h => h)
  have sub : segment ℝ (0 : ℂ) 1 ⊆ path ⁻¹' U := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have e : (1 : ℂ) - b • (1 : ℂ) = a • (1 : ℂ) := by
      rw [sub_eq_iff_eq_add,← add_smul,hab,one_smul]
    simp only [Set.mem_preimage,path,smul_zero,zero_add,e,smul_assoc,one_smul]
    exact cv hx hy ha hb hab
  have ha := (ds.analyticOnNhd op').mono sub
  have start : Tendsto path (𝓝 0) (𝓝 x) := by
    simpa [path] using (der.continuous.tendsto (0 : ℂ))
  have hz' : (f ∘ path) =ᶠ[𝓝 (0 : ℂ)] 0 := hz.comp_tendsto start
  have eq := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_segment (0 : ℂ) 1).isPreconnected (left_mem_segment ℝ _ _) hz'
  simpa [path] using eq (right_mem_segment ℝ (0 : ℂ) 1)

lemma differentiable_eval {I : Type} [Fintype I] {U : Set E} {g : E → I → ℂ}
    (hg : DifferentiableOn ℂ g U) (p : MvPolynomial I ℂ) :
    DifferentiableOn ℂ (fun u => eval (g u) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact differentiableOn_const c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (differentiableOn_pi.mp hg i)
end SupportDimension

-- LocalPropagation
namespace SupportDimension
open Set
variable {E : Type} [TopologicalSpace E]

theorem propagate (S : Set E) (conn : IsPreconnected S) (P : E → Prop)
    (seed : ∃ U, IsOpen U ∧ (S ∩ U).Nonempty ∧ ∀ x ∈ S ∩ U, P x)
    (step : ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ U, IsOpen U → (S ∩ (V ∩ U)).Nonempty →
        (∀ z ∈ S ∩ U, P z) → ∀ z ∈ S ∩ V, P z) :
    ∀ x ∈ S, P x := by
  let A := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, P z}
  let B := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, z ∉ A}
  have oa : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have ob : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have cover : S ⊆ A ∪ B := by
    intro x hx
    by_cases a : x ∈ A
    · exact .inl a
    obtain ⟨V,ov,vx,reach⟩ := step x hx
    refine .inr ⟨V,ov,vx,?_⟩
    rintro z ⟨sz,vz⟩ ⟨U,ou,uz,p⟩
    exact a ⟨V,ov,vx,reach U ou ⟨z,sz,vz,uz⟩ p⟩
  obtain ⟨U,ou,⟨y,sy,uy⟩,hy⟩ := seed
  have sa : (S ∩ A).Nonempty := ⟨y,sy,U,ou,uy,hy⟩
  intro x hx
  rcases cover hx with ⟨V,_,vx,p⟩|b
  · exact p x ⟨hx,vx⟩
  obtain ⟨z,sz,az,V,_,vz,p⟩ := conn A B oa ob cover sa ⟨x,hx,b⟩
  exact (p z ⟨sz,vz⟩ az).elim
end SupportDimension

-- RelativeImage
namespace SupportDimension
open Set
variable {E H : Type} [TopologicalSpace E] [TopologicalSpace H]

lemma relative_open_image {S V : Set H} {U B : Set E}
    {f : E → H} {h : H → E} (op : IsOpen V) (ran : f '' U = S ∩ V)
    (cont : ContinuousOn h (S ∩ V)) (ret : ∀ u ∈ U, h (f u) = u)
    (ob : IsOpen B) (sub : B ⊆ U) :
    ∃ W, IsOpen W ∧ f '' B = S ∩ W := by
  obtain ⟨T,ot,eq⟩ := continuousOn_iff'.mp cont B ob
  refine ⟨V ∩ T,op.inter ot,?_⟩
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have mem : f u ∈ S ∩ V := ran ▸ Set.mem_image_of_mem f (sub hu)
    have pre : f u ∈ h ⁻¹' B := by rw [Set.mem_preimage,ret u (sub hu)]; exact hu
    have hT : f u ∈ T ∩ (S ∩ V) := eq ▸ (show f u ∈ h ⁻¹' B ∩ (S ∩ V) from ⟨pre,mem⟩)
    exact ⟨mem.1,mem.2,hT.1⟩
  · rintro ⟨sx,vx,tx⟩
    have mem : x ∈ S ∩ V := ⟨sx,vx⟩
    have pre : x ∈ h ⁻¹' B ∩ (S ∩ V) := by rw [eq]; exact ⟨tx,mem⟩
    obtain ⟨u,hu,rfl⟩ := (show x ∈ f '' U from ran.symm ▸ mem)
    refine ⟨u,?_,rfl⟩
    rw [← ret u hu]
    exact pre.1
end SupportDimension

-- ReciprocalColumn
namespace SupportDimension
open MvPolynomial
variable {K J : Type} [Field K]

def radial : MvPolynomial J K →+* Polynomial (MvPolynomial J K) :=
  eval₂Hom (Polynomial.C.comp C) (fun j => Polynomial.C (X j) * Polynomial.X)

lemma radial_zero (p : MvPolynomial J K) :
    (radial p).coeff 0 = C (eval (0 : J → K) p) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul,eval_X]
    simp [radial]

lemma radial_eval (p : MvPolynomial J K) (t : J → K) (x : K) :
    Polynomial.eval₂ (eval t) x (radial p) = eval (fun j => t j * x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,map_mul,eval_X]
    simp [radial,Polynomial.eval₂_mul]

def reciprocal (p : MvPolynomial J K) : Polynomial (MvPolynomial J K) :=
  Polynomial.X * (radial p).reverse

theorem reciprocal_monic (p : MvPolynomial J K) (h : eval (0 : J → K) p = 1) :
    (reciprocal p).Monic := by
  have hc : (radial p).coeff 0 = 1 := by rw [radial_zero,h,map_one]
  apply Polynomial.monic_X.mul
  rw [Polynomial.Monic,Polynomial.reverse_leadingCoeff,
    Polynomial.trailingCoeff_eq_coeff_zero (by rw [hc]; exact one_ne_zero),hc]

theorem reciprocal_root (p : MvPolynomial J K) (t : J → K) (y : K)
    (root : y ≠ 0 → eval (fun j => t j / y) p = 0) :
    Polynomial.eval₂ (eval t) y (reciprocal p) = 0 := by
  rw [reciprocal,Polynomial.eval₂_mul,Polynomial.eval₂_X]
  by_cases hy : y = 0
  · rw [hy,zero_mul]
  have : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy)
  have he := (Polynomial.eval₂_reverse_eq_zero_iff (eval t) y⁻¹ (radial p)).mpr
    (by rw [radial_eval]; simpa only [div_eq_mul_inv] using root hy)
  rw [invOf_eq_inv,inv_inv] at he
  rw [he,mul_zero]
end SupportDimension

-- RegularFunctional
namespace SupportDimension
variable {R K U : Type} [CommRing R] [CommRing K]

def RegularOn (e : U → R →+* K) (A : Set U) (p : R) : Prop :=
  ∀ q, (∀ z ∈ A, e z p ≠ 0 → e z q = 0) → ∀ z ∈ A, e z q = 0
end SupportDimension

-- EliminateDivisor
namespace SupportDimension
open MvPolynomial
variable {K I J : Type} [Field K]

def rowValues (g : J → MvPolynomial I K) (x : I → K) (j : J) := eval x (g j)

lemma eval_row_poly (g : J → MvPolynomial I K) (x : I → K)
    (p : MvPolynomial I K) (q : Polynomial (MvPolynomial J K)) :
    eval x (Polynomial.eval₂ (bind₁ g).toRingHom p q) =
      Polynomial.eval₂ (eval (rowValues g x)) (eval x p) q := by
  rw [Polynomial.hom_eval₂]
  have eq : (eval x).comp (bind₁ g).toRingHom = eval (rowValues g x) := by
    apply RingHom.ext
    intro u
    exact eval₂Hom_bind₁ (RingHom.id K) x g u
  rw [eq]

theorem eliminate_divisor (S : Set (I → K)) (g : J → MvPolynomial I K)
    (p : MvPolynomial I K) (reg : RegularOn eval S p)
    (q : Polynomial (MvPolynomial J K)) (hq : q ≠ 0)
    (ann : ∀ x ∈ S, Polynomial.eval₂ (eval (rowValues g x)) (eval x p) q = 0) :
    ∃ b : MvPolynomial J K, b ≠ 0 ∧ ∀ x ∈ S, eval x p = 0 → eval (rowValues g x) b = 0 := by
  obtain ⟨r,hr,nd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  simp only [map_zero,sub_zero] at hr nd
  have hnz : r.coeff 0 ≠ 0 := mt Polynomial.X_dvd_iff.mpr nd
  let a := Polynomial.eval₂ (bind₁ g).toRingHom p r
  have h : ∀ x ∈ S, eval x a = 0 := by
    apply reg
    intro x hx hp
    have hh := ann x hx
    rw [hr,Polynomial.eval₂_mul,Polynomial.eval₂_X_pow] at hh
    unfold a
    rw [eval_row_poly]
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hp)
  refine ⟨r.coeff 0,hnz,?_⟩
  intro x hx hp
  have hh := h x hx
  unfold a at hh
  rwa [eval_row_poly,hp,Polynomial.eval₂_at_zero] at hh
end SupportDimension

-- TupleIntegral
namespace SupportDimension
open MvPolynomial
variable {K I J : Type} [Field K]

theorem integral_coordinates (S : Set (I → K)) (g : J → MvPolynomial I K)
    (coord : ∀ i, ∃ f : Polynomial (MvPolynomial J K), f.Monic ∧
      ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (z i) f = 0)
    (p : MvPolynomial I K) :
    ∃ q : Polynomial (MvPolynomial J K), q.Monic ∧
      ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (eval z p) q = 0 := by
  let φ : MvPolynomial J K →+* (S → K) :=
    RingHom.pi (fun z : S => eval (rowValues g z.val))
  let : Algebra (MvPolynomial J K) (S → K) := φ.toAlgebra
  let asFun : MvPolynomial I K →+* (S → K) := RingHom.pi (fun z : S => eval z.val)
  have ev (r : S → K) (f : Polynomial (MvPolynomial J K)) (z : S) :
      Polynomial.eval₂ φ r f z = Polynomial.eval₂ (eval (rowValues g z.val)) (r z) f := by
    let π := Pi.evalRingHom (fun _ : S => K) z
    change π (Polynomial.eval₂ φ r f) = _
    rw [Polynomial.hom_eval₂]
    have eq : π.comp φ = eval (rowValues g z.val) := RingHom.ext fun _ => rfl
    rw [eq]
    rfl
  have hi : ∀ a : MvPolynomial I K, IsIntegral (MvPolynomial J K) (asFun a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      have eq : asFun (C c) = algebraMap (MvPolynomial J K) (S → K) (C c) := by
        funext z
        change eval z.val (C c) = eval (rowValues g z.val) (C c)
        rw [eval_C,eval_C]
      rw [eq]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      apply hp.mul
      obtain ⟨f,hf,root⟩ := coord i
      refine ⟨f,hf,?_⟩
      change Polynomial.eval₂ φ (asFun (X i)) f = 0
      funext z
      rw [ev]
      change Polynomial.eval₂ _ (eval z.val (X i)) _ = 0
      rw [eval_X]
      exact root z.val z.property
  obtain ⟨f,hf,root⟩ := hi p
  refine ⟨f,hf,?_⟩
  intro z hz
  have h : Polynomial.eval₂ φ (asFun p) f ⟨z,hz⟩ = 0 := congrFun root ⟨z,hz⟩
  rw [ev] at h
  exact h
end SupportDimension

-- ProjectiveFacts
namespace SupportDimension.Facts
open MvPolynomial OMA.S_wp_hodge_conjecture SupportLiftBase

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

lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      SupportLiftBase.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]
variable {I J F : Type} [Field F] [Algebra F ℂ]

lemma homogeneous_chart (p : MvPolynomial I F) (b : J) (e : I → J) :
    ∃ N : ℕ, ∃ q : MvPolynomial J F, q.IsHomogeneous N ∧
      ∀ z : J → ℂ, z b ≠ 0 → aeval z q = z b ^ N * aeval ((fun i => z i / z b) ∘ e) p := by
  have hx (n : ℕ) : (X b ^ n : MvPolynomial J F).IsHomogeneous n := by
    simpa only [one_mul] using (isHomogeneous_X F b).pow n
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isHomogeneous_C _ _,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,P,hm,ep⟩ := hp
    obtain ⟨n,Q,hn,eq⟩ := hq
    refine ⟨m+n,_,(hm.mul (hx n)).add ((hx m).mul hn),?_⟩
    intro z hz
    simp only [map_add,map_mul,map_pow,aeval_X,ep z hz,eq z hz,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,P,hm,ep⟩ := hp
    refine ⟨m+1,_,hm.mul (isHomogeneous_X F (e i)),?_⟩
    intro z hz
    simp only [map_mul,aeval_X,ep z hz,pow_succ,Function.comp_apply]
    field_simp
end SupportDimension.Facts

-- BilinearFibre
namespace SupportDimension
open MvPolynomial
variable {K I L M : Type} [Field K]

def fibreMatrix [DecidableEq M] {R : Type} [CommRing R] (e : L → I → M) (y : I → R)
    (a : (L × I × I) × M) : R :=
  (if a.2 = e a.1.1 a.1.2.1 then y a.1.2.2 else 0) -
  (if a.2 = e a.1.1 a.1.2.2 then y a.1.2.1 else 0)

def fibre (G : Set (M → K)) (e : L → I → M) (y : I → K) : Prop :=
  ∃ z ∈ G, ∀ l i j, y j * z (e l i) - y i * z (e l j) = 0

lemma fibre_smul {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (h : fibre G e y) (c : K) : fibre G e (c • y) := by
  obtain ⟨z,hz,eq⟩ := h
  refine ⟨z,hz,?_⟩
  intro l i j
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_assoc,mul_assoc,← mul_sub,eq,mul_zero]

lemma fibre_of_product {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (z : M → K) (hz : z ∈ G) (x : L → K) (eq : ∀ l i, z (e l i) = x l * y i) :
    fibre G e y := by
  refine ⟨z,hz,?_⟩
  intro l i j
  rw [eq,eq]
  ring

lemma factor_fibre {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (cover : ∀ z ∈ G, ∃ l i, z (e l i) ≠ 0)
    (hy : y ≠ 0) (h : fibre G e y) :
    ∃ z ∈ G, ∃ x : L → K, x ≠ 0 ∧ ∀ l i, z (e l i) = x l * y i := by
  obtain ⟨z,hz,eq⟩ := h
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  have nz : y b ≠ 0 := hb
  let x := fun l => z (e l b) / y b
  have rep (l i) : z (e l i) = x l * y i := by
    unfold x
    rw [div_mul_eq_mul_div,eq_div_iff nz, mul_comm _ (y b),mul_comm _ (y i)]
    exact sub_eq_zero.mp (eq l i b)
  refine ⟨z,hz,x,?_,rep⟩
  intro hx
  obtain ⟨l,i,hi⟩ := cover z hz
  exact hi (by rw [rep,hx,Pi.zero_apply,zero_mul])

lemma fibre_dot [Fintype M] [DecidableEq M] (e : L → I → M) (y : I → K) (z : M → K) (l : L) (i j : I) :
    (∑ a : M, fibreMatrix e y ((l,i,j),a) * z a) =
      y j * z (e l i) - y i * z (e l j) := by
  simp only [fibreMatrix,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma fibre_pull_eval [DecidableEq M] (e : L → I → M) (p : MvPolynomial ((L × I × I) × M) K)
    (y : I → K) :
    eval y (aeval (fibreMatrix e (X : I → MvPolynomial I K)) p) =
      eval (fibreMatrix e y) p := by
  rw [← aeval_eq_eval,comp_aeval_apply]
  have eq : (fun a => aeval y (fibreMatrix e (X : I → MvPolynomial I K) a)) =
      fibreMatrix e y := by
    funext a
    simp only [fibreMatrix,map_sub]
    split_ifs <;> simp
  rw [eq,aeval_eq_eval]

def RowOpens [Fintype M] (J : Type) (G : Set (M → K)) : Prop :=
  ∀ R : J × M → K, (∀ z ∈ G, ∃ j, (∑ i, R (j,i) * z i) ≠ 0) →
    ∃ p : MvPolynomial (J × M) K, eval R p = 1 ∧
      ∀ T : J × M → K, eval T p ≠ 0 → ∀ z ∈ G, ∃ j, (∑ i, T (j,i) * z i) ≠ 0

theorem separate_fibre [Fintype M] [DecidableEq M] (G : Set (M → K)) (e : L → I → M)
    (cert : RowOpens (L × I × I) G) (y : I → K) (hy : ¬ fibre G e y) :
    ∃ p : MvPolynomial I K, eval y p = 1 ∧ ∀ w, fibre G e w → eval w p = 0 := by
  have good : ∀ z ∈ G, ∃ j, (∑ i, fibreMatrix e y (j,i) * z i) ≠ 0 := by
    intro z hz
    by_contra h
    apply hy
    refine ⟨z,hz,?_⟩
    intro l i j
    rw [← fibre_dot e y z]
    exact not_ne_iff.mp (fun h' => h ⟨(l,i,j),h'⟩)
  obtain ⟨p,hp,ok⟩ := cert _ good
  refine ⟨aeval (fibreMatrix e (X : I → MvPolynomial I K)) p,?_,?_⟩
  · rw [fibre_pull_eval,hp]
  rintro w ⟨z,hz,h⟩
  rw [fibre_pull_eval]
  by_contra ne
  obtain ⟨⟨l,i,j⟩,hn⟩ := ok _ ne z hz
  exact hn ((fibre_dot e w z l i j).trans (h l i j))
end SupportDimension

-- ProjectiveCuts
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture SupportLiftBase
open SupportDimension.Facts
variable {L : Type} {m n k : ℕ}

def coneOf (G : Set (HSpace m)) : Set (Fin (m+1) → ℂ) :=
  {z | z ≠ 0 ∧ projPt z ∈ G}

def projectRows (G : Set (HSpace m)) (e : L → Fin (n+1) → Fin (m+1)) :
    Set (HSpace n) :=
  {x | ∃ y, y ≠ 0 ∧ projPt y = x ∧ fibre (coneOf G) e y}

lemma cone_row_opens {G : Set (HSpace m)} (alg : ProjAlg m G) (J : Type) :
    RowOpens J (coneOf G) := by
  obtain ⟨A,hom,eq⟩ := alg
  intro R hr
  obtain ⟨p,hp,hgood⟩ := cone_certificate A hom R
    (fun z hz hs => hr z ⟨hz,(eq _).mpr ⟨z,hz,rfl,hs⟩⟩)
  refine ⟨p,hp,?_⟩
  intro T hT z hz
  obtain ⟨w,hw,hwe,hA⟩ := (eq _).mp hz.2
  obtain ⟨i,hi⟩ := hgood T hT w hw hA
  exact ⟨i,fun h => hi (dot_eq_zero_of_projPt_eq hw hwe.symm (fun j => T (i,j)) h)⟩

lemma homogeneous_fibre_cut {G : Set (HSpace m)} (alg : ProjAlg m G)
    (e : L → Fin (n+1) → Fin (m+1)) (y : Fin (n+1) → ℂ)
    (hy : y ≠ 0) (miss : ¬ fibre (coneOf G) e y) :
    ∃ p : MvPolynomial (Fin (n+1)) ℂ, (∃ d, p.IsHomogeneous d) ∧
      eval y p ≠ 0 ∧ ∀ w, fibre (coneOf G) e w → eval w p = 0 := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  have nz : y b ≠ 0 := hb
  have hn : ¬ fibre (coneOf G) e ((y b)⁻¹ • y) := by
    intro h
    exact miss (by simpa only [smul_inv_smul₀ nz] using fibre_smul h (y b))
  obtain ⟨p,one,van⟩ := separate_fibre (coneOf G) e (cone_row_opens alg _) _ hn
  obtain ⟨d,q,hq,eq⟩ := homogeneous_chart p b id
  have formula (w : Fin (n+1) → ℂ) (h : w b ≠ 0) :
      eval w q = w b ^ d * eval ((w b)⁻¹ • w) p := by
    have ee : ((fun i => w i / w b) ∘ id) = (w b)⁻¹ • w := by
      funext i
      simp [div_eq_mul_inv,mul_comm]
    simpa only [aeval_eq_eval,ee] using eq w h
  refine ⟨X b * q, ⟨1+d,(isHomogeneous_X ℂ b).mul hq⟩,?_,?_⟩
  · rw [map_mul,eval_X,formula y nz,one,mul_one]
    exact mul_ne_zero nz (pow_ne_zero _ nz)
  intro w hw
  rw [map_mul,eval_X]
  by_cases h : w b = 0
  · rw [h,zero_mul]
  rw [formula w h,van _ (fibre_smul hw _),mul_zero,mul_zero]

theorem algebraic_projectRows {G : Set (HSpace m)} (alg : ProjAlg m G)
    (e : L → Fin (n+1) → Fin (m+1)) : ProjAlg n (projectRows G e) := by
  let A := {p : MvPolynomial (Fin (n+1)) ℂ | (∃ d, p.IsHomogeneous d) ∧
    ∀ w, fibre (coneOf G) e w → eval w p = 0}
  refine ⟨A,fun _ h => h.1,?_⟩
  intro x
  constructor
  · rintro ⟨y,hy,ept,hi⟩
    exact ⟨y,hy,ept,fun p hp => hp.2 y hi⟩
  rintro ⟨y,hy,ept,van⟩
  refine ⟨y,hy,ept,?_⟩
  by_contra miss
  obtain ⟨p,hp,ne,eq⟩ := homogeneous_fibre_cut alg e y hy miss
  exact ne (van p ⟨hp,eq⟩)

lemma intersection_alg {Y Z : Set (HSpace n)} (hY : ProjAlg n Y) (hZ : ProjAlg n Z) :
    ProjAlg n (Y ∩ Z) := by
  obtain ⟨A,hA,eA⟩ := hY
  obtain ⟨B,hB,eB⟩ := hZ
  refine ⟨A ∪ B,fun p h => h.elim (hA p) (hB p),?_⟩
  intro x
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨z,hz,ez,hzA⟩ := (eA x).mp a
    obtain ⟨w,hw,ew,hwB⟩ := (eB x).mp b
    obtain ⟨c,_,eq⟩ := exists_smul_of_projPt_eq hz hw (ez.trans ew.symm)
    refine ⟨z,hz,ez,?_⟩
    intro p hp
    rcases hp with hp|hp
    · exact hzA p hp
    obtain ⟨d,hd⟩ := hB p hp
    rw [eq,eval_smul hd,hwB p hp,mul_zero]
  rintro ⟨z,hz,ez,van⟩
  exact ⟨(eA x).mpr ⟨z,hz,ez,fun p hp => van p (.inl hp)⟩,
    (eB x).mpr ⟨z,hz,ez,fun p hp => van p (.inr hp)⟩⟩
end SupportDimension

-- AvoidDirection
namespace SupportDimension
variable {K I : Type} [Field K] [Fintype I]

def rows {J : Type} (L : J → I → K) (x : I → K) (j : J) := ∑ i, L j i * x i

theorem avoid_direction {r : ℕ} (S : Set (I → K))
    (stable : ∀ x ∈ S, ∀ t : K, t ≠ 0 → t • x ∈ S)
    (L : Fin (r+1) → I → K) (avoid : ∀ x ∈ S, ∃ j, rows L x j ≠ 0)
    (a : Fin (r+1) → K) (ha : a 0 ≠ 0) (miss : ∀ x ∈ S, rows L x ≠ a) :
    ∃ M : Fin r → I → K, ∀ x ∈ S, ∃ j, rows M x j ≠ 0 := by
  let M : Fin r → I → K := fun j i => L j.succ i - (a j.succ / a 0) * L 0 i
  refine ⟨M,?_⟩
  intro x hx
  by_contra bad
  let c := rows L x 0 / a 0
  have eq (j : Fin (r+1)) : rows L x j = c * a j := by
    cases j using Fin.cases with
    | zero => exact (div_mul_cancel₀ _ ha).symm
    | succ i =>
      have h : rows M x i = 0 := not_ne_iff.mp (fun ne => bad ⟨i,ne⟩)
      have em : rows L x i.succ - (a i.succ / a 0) * rows L x 0 = 0 := by
        simpa only [rows,M,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] using h
      rw [sub_eq_zero.mp em]
      unfold c
      ring
  have hc : c ≠ 0 := by
    intro zero
    obtain ⟨j,hj⟩ := avoid x hx
    exact hj (by rw [eq,zero,zero_mul])
  apply miss (c⁻¹ • x) (stable x hx _ (inv_ne_zero hc))
  funext j
  have e : rows L (c⁻¹ • x) j = c⁻¹ * rows L x j := by
    unfold rows
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  rw [e,eq,inv_mul_cancel_left₀ hc]
end SupportDimension

-- CutSupport
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture SupportLiftBase
open SupportDimension.Facts
variable {m r : ℕ} {S D : Set (HSpace m)}

lemma direction_ne (R : MvPolynomial (Fin (r+1)) ℂ) (h : R ≠ 0) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ eval a R ≠ 0 := by
  by_contra bad
  have ne : X 0 * R ≠ 0 := mul_ne_zero (X_ne_zero _) h
  apply ne
  apply MvPolynomial.funext
  intro a
  rw [map_mul,eval_X,map_zero]
  by_cases az : a 0 = 0
  · rw [az,zero_mul]
  have v : eval a R = 0 := not_ne_iff.mp (fun hv => bad ⟨a,az,hv⟩)
  rw [v,mul_zero]

def linearRow {I : Type} [Fintype I] (r : I → ℂ) : MvPolynomial I ℂ :=
  ∑ i, C (r i) * X i

lemma eval_linearRow {I : Type} [Fintype I] (r z : I → ℂ) :
    eval z (linearRow r) = ∑ i, r i * z i := by
  simp only [linearRow,map_sum,map_mul,eval_X,eval_C]

def cutSet (S : Set (HSpace m)) (p : MvPolynomial (Fin (m+1)) ℂ) : Set (HSpace m) :=
  {x ∈ S | ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z p = 0}

lemma cutSet_alg (alg : ProjAlg m S) {p : MvPolynomial (Fin (m+1)) ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) : ProjAlg m (cutSet S p) := by
  apply intersection_alg alg
  refine ⟨{p},?_,?_⟩
  · intro q hq
    obtain rfl := Set.mem_singleton_iff.mp hq
    exact ⟨_,hp⟩
  intro x
  simp
  exact Iff.rfl

lemma cutSet_zero {p : MvPolynomial (Fin (m+1)) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) :
    ∀ z ∈ coneOf (cutSet S p), eval z p = 0 := by
  rintro z ⟨hz,_,w,hw,hpt,zero⟩
  obtain ⟨c,_,rep⟩ := exists_smul_of_projPt_eq hz hw hpt.symm
  rw [rep,eval_smul hp,zero,mul_zero]
end SupportDimension

-- SmoothDrop
namespace SupportDimension
open Set Filter MvPolynomial OMA.S_wp_hodge_conjecture SupportLiftBase
open SupportDimension.Facts
open scoped Topology
variable {m d k : ℕ} {S D : Set (HSpace m)}

def everyLift (q : MvPolynomial (Fin (m+1)) ℂ) (x : HSpace m) : Prop :=
  ∀ z, z ≠ 0 → projPt z = x → eval z q = 0

lemma lift_continuous {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)} (h : HolLiftInto S U g) :
    ContinuousOn (fun u => projPt (g u)) U := by
  have c := h.2.1.continuousOn
  rw [continuousOn_pi]
  intro ij
  have ci (i : Fin (m+1)) : ContinuousOn (fun u => g u i) U :=
    (continuous_apply i).comp_continuousOn c
  refine ((ci ij.1).mul (ci ij.2).star).div ?_ (fun u hu => normSum_ne_zero' (h.2.2 u hu).1)
  exact continuousOn_finsetSum _ (fun i _ => (ci i).mul (ci i).star)

lemma lift_propagate (sm : SmoothProj m d S) (q : MvPolynomial (Fin (m+1)) ℂ)
    (seed : ∃ W, IsOpen W ∧ (S ∩ W).Nonempty ∧ ∀ x ∈ S ∩ W, everyLift q x) :
    ∀ z ∈ coneOf S, eval z q = 0 := by
  have step (x) (sx : x ∈ S) :
      ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ W, IsOpen W → (S ∩ (V ∩ W)).Nonempty →
        (∀ z ∈ S ∩ W, everyLift q z) → ∀ z ∈ S ∩ V, everyLift q z := by
    obtain ⟨U,V,g,h,hg,ov,vx,ran,hc,ret,_⟩ := sm.2.2 x sx
    obtain ⟨u,hu,eu⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [ran]; exact ⟨sx,vx⟩)
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hg.1 u hu
    let B := Metric.ball u r
    have op : IsOpen B := Metric.isOpen_ball
    obtain ⟨V',op',img⟩ := relative_open_image ov ran hc ret op sub
    have hx : x ∈ S ∩ V' := by rw [← img]; exact ⟨u,Metric.mem_ball_self hr,eu⟩
    refine ⟨V',op',hx.2,?_⟩
    rintro W ow ⟨y,sy,vy,wy⟩ van t ht z hz ez
    obtain ⟨v,hv,ev⟩ := (show y ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ⟨sy,vy⟩)
    obtain ⟨w,hw,ew⟩ := (show t ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ht)
    obtain ⟨a,ha,rep⟩ := exists_smul_of_projPt_eq hz (hg.2.2 w (sub hw)).1 (ez.trans ew.symm)
    let f (t : HChartSpace d) := eval (a • g t) q
    have df : DifferentiableOn ℂ f B :=
      differentiable_eval ((differentiableOn_const a).smul (hg.2.1.mono sub)) q
    have nh : B ∩ (fun t => projPt (g t)) ⁻¹' W ∈ 𝓝 v :=
      ((lift_continuous hg |>.mono sub).isOpen_inter_preimage op ow).mem_nhds
        ⟨hv,(congrArg (fun t => t ∈ W) ev).mpr wy⟩
    have locally : f =ᶠ[𝓝 v] 0 := by
      filter_upwards [nh] with t ht
      obtain ⟨nt,st⟩ := hg.2.2 t (sub ht.1)
      exact van _ ⟨st,ht.2⟩ (a • g t) (smul_ne_zero ha nt) (projPt_smul _ ha)
    rw [rep]
    exact line_identity op (convex_ball _ _) df hv locally hw
  intro z hz
  exact propagate S sm.2.1.isPreconnected (everyLift q) seed step _ hz.2 z hz.1 rfl
end SupportDimension

-- DivisorPieces
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SupportLiftBase
variable {m d k : ℕ} {S D C : Set (HSpace m)}

lemma small_mono_index (h : SmallSupport m d C) (le : d ≤ k) : SmallSupport m k C := by
  obtain ⟨alg,A,avoid⟩ := h
  have pos (j : Fin (k+1)) : j.val % (d+1) < d+1 := Nat.mod_lt _ (Nat.succ_pos _)
  let B (j : Fin (k+1)) := A ⟨j.val % (d+1),pos j⟩
  refine ⟨alg,B,?_⟩
  intro z hz mem
  obtain ⟨i,hi⟩ := avoid z hz mem
  let j := Fin.castLE (Nat.succ_le_succ le) i
  have eq : B j = A i := by
    apply congrArg A
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact ⟨j,by rw [eq]; exact hi⟩

lemma small_union (hc : SmallSupport m k C) (hd : SmallSupport m k D) :
    SmallSupport m k (C ∪ D) := by
  obtain ⟨p,L,hL,cp⟩ := row_certificate hc
  obtain ⟨q,M,hM,dq⟩ := row_certificate hd
  have hp : p ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hL; exact hL)
  have hq : q ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hM; exact hM)
  have ex : ∃ R, eval R (p*q) ≠ 0 := by
    by_contra hn
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro R
    rw [map_zero]
    exact not_ne_iff.mp (fun h => hn ⟨R,h⟩)
  obtain ⟨R,hr⟩ := ex
  rw [map_mul] at hr
  refine ⟨projAlg_union hc.1 hd.1,fun j i => R (j,i),?_⟩
  rintro z hz (c | d)
  · exact cp R (left_ne_zero_of_mul hr) z hz c
  · exact dq R (right_ne_zero_of_mul hr) z hz d
end SupportDimension

-- MetricDimension
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SupportLiftBase
open scoped ENNReal
variable {m d k : ℕ} {C : Set (HSpace m)}

lemma poly_count (I F : Type) [Countable I] [Field F] [Countable F] :
    Countable (MvPolynomial I F) :=
  Function.Surjective.countable
    (show Function.Surjective (AddMonoidAlgebra.ofCoeff : ((I →₀ ℕ) →₀ F) → MvPolynomial I F)
     from fun p => ⟨p.coeff,rfl⟩)

theorem dim_of_small (small : SmallSupport m k C) : dimH C ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  obtain ⟨F,ct,dep⟩ := coordinates_of_small small
  have : Countable F := ct
  refine projective_bound F (fun r => poly_count (Fin r) F) k m C ?_
  intro x hx
  obtain ⟨_,_,test⟩ := small.1
  obtain ⟨z,hz,rfl,_⟩ := (test x).mp hx
  exact normalized_lift hz (dep z hz hx)

theorem smooth_dim_lower (sm : SmoothProj m d C) : ((2*d : ℕ) : ℝ≥0∞) ≤ dimH C := by
  obtain ⟨x,hx⟩ := sm.2.1.nonempty
  obtain ⟨U,V,g,h,hg,_,vx,img,hc,ret,inj⟩ := sm.2.2 _ hx
  obtain ⟨u,hu,_⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [img]; exact ⟨hx,vx⟩)
  have diff (v) (hv : v ∈ U) : DifferentiableAt ℝ (fun t => projPt (g t)) v :=
    ((proj_smooth (hg.2.2 v hv).1).differentiableAt one_ne_zero).comp v
      ((hg.2.1.differentiableAt (hg.1.mem_nhds hv)).restrictScalars ℝ)
  have lower := (chart_dim_le _ h img hc ret diff inj).trans (dimH_mono inter_subset_left)
  rw [Real.dimH_of_mem_nhds (hg.1.mem_nhds hu),finrank_real_of_complex,
    Module.finrank_pi,Fintype.card_fin] at lower
  exact lower

theorem smooth_small_iff (sm : SmoothProj m d C) : SmallSupport m k C ↔ d ≤ k := by
  refine ⟨?_,fun h => small_mono_index (smoothProj_smallSupport sm) h⟩
  intro small
  have le : 2*d ≤ 2*k := Nat.cast_le.mp ((smooth_dim_lower sm).trans (dim_of_small small))
  omega
end SupportDimension

-- RootAdjoin
namespace SupportDimension
open MvPolynomial
variable {I J K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem specialize_monic (S : Set (I → K)) (g : J → MvPolynomial I K)
    (π : MvPolynomial I K →ₐ[K] A)
    (van : ∀ p, (∀ z ∈ S, eval z p = 0) → π p = 0)
    (p : MvPolynomial I K) (q : Polynomial (MvPolynomial J K)) (hq : q.Monic)
    (root : ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (eval z p) q = 0) :
    let B := Algebra.adjoin K (Set.range (fun j => π (g j)))
    ∃ b : Polynomial B, b.Monic ∧ Polynomial.eval₂ (algebraMap B A) (π p) b = 0 := by
  let B := Algebra.adjoin K (Set.range (fun j => π (g j)))
  let t : J → B := fun j => ⟨π (g j),Algebra.subset_adjoin ⟨j,rfl⟩⟩
  let ρ := aeval (R := K) t
  have eq : B.val.comp ρ = π.comp (bind₁ g) := by
    ext j
    simp [ρ,t]
  have e : (algebraMap B A).comp ρ.toRingHom = π.toRingHom.comp (bind₁ g).toRingHom :=
    congrArg AlgHom.toRingHom eq
  refine ⟨q.map ρ.toRingHom, hq.map _, ?_⟩
  change Polynomial.eval₂ (algebraMap B A) (π p) (q.map ρ.toRingHom) = 0
  rw [Polynomial.eval₂_map,e]
  have h := van (Polynomial.eval₂ (bind₁ g).toRingHom p q)
    (fun z hz => (eval_row_poly g z p q).trans (root z hz))
  change π.toRingHom (Polynomial.eval₂ (bind₁ g).toRingHom p q) = 0 at h
  rw [Polynomial.hom_eval₂] at h
  exact h
end SupportDimension

-- MetricAvoidance
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SupportLiftBase
open scoped Topology ENNReal

lemma diff_dim_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (h : DifferentiableOn ℝ f s) :
    dimH (f '' s) ≤ dimH s := by
  apply pointwise_dim
  intro x hx
  obtain ⟨C,b⟩ := (h x hx).isBigO_sub.bound
  refine ⟨C,?_⟩
  filter_upwards [b] with y hy
  simpa only [dist_eq_norm] using hy
variable {n r k : ℕ} {Y : Set (HSpace n)}

def onColumn (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (x : HSpace n) (j : Fin (r+1)) : ℂ := rows L (fun l => x (l,i)) j

lemma column_formula (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (z : Fin (n+1) → ℂ) (j : Fin (r+1)) :
    onColumn L i (projPt z) j =
      rows L z j * (star (z i) / (∑ l, z l * star (z l))) := by
  simp only [onColumn,projPt,rows,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by ring)

lemma miss_ratio (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞))
    (L : Fin (r+1) → Fin (n+1) → ℂ) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ ∀ z ∈ coneOf Y, rows L z ≠ a := by
  let U (i : Fin (n+1)) := {x ∈ Y | onColumn L i x 0 ≠ 0}
  let f (i : Fin (n+1)) (x : HSpace n) (j : Fin r) :=
    onColumn L i x j.succ / onColumn L i x 0
  have ub (i : Fin (n+1)) : dimH (f i '' U i) ≤ dimH Y := by
    refine le_trans (diff_dim_le ?_) (dimH_mono (show U i ⊆ Y from fun _ h => h.1))
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro j
    have diff (b : Fin (r+1)) :
        DifferentiableAt ℝ (fun u => onColumn L i u b) x := by
      unfold onColumn rows
      apply DifferentiableAt.fun_sum
      intro l _
      fun_prop
    change DifferentiableAt ℝ (fun u => onColumn L i u j.succ / onColumn L i u 0) x
    simp only [div_eq_mul_inv]
    exact (diff j.succ).fun_mul ((diff 0).inv hx.2)
  obtain ⟨b,hb⟩ : ∃ b, b ∉ ⋃ i, f i '' U i := by
    by_contra! bad
    have le := dimH_mono (show (univ : Set (Fin r → ℂ)) ⊆ ⋃ i, f i '' U i from
      fun x _ => bad x)
    rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,
      Fintype.card_fin,dimH_iUnion] at le
    exact hY.not_ge (le.trans (iSup_le ub))
  refine ⟨Fin.cons 1 b,by simp,?_⟩
  intro z hz eq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.1
  have den : onColumn L i (projPt z) 0 ≠ 0 := by
    rw [column_formula,eq,Fin.cons_zero,one_mul]
    exact div_ne_zero (star_ne_zero.mpr hi) (normSum_ne_zero' hz.1)
  apply hb
  refine mem_iUnion.mpr ⟨i,projPt z,⟨hz.2,den⟩,?_⟩
  funext j
  apply (div_eq_iff den).mpr
  rw [column_formula,column_formula,eq,Fin.cons_zero,Fin.cons_succ,one_mul]

theorem avoid_of_dim (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞)) :
    ∃ L : Fin r → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0 := by
  have stable (z) (hz : z ∈ coneOf Y) (a : ℂ) (ha : a ≠ 0) : a • z ∈ coneOf Y :=
    ⟨smul_ne_zero ha hz.1,by rw [projPt_smul z ha]; exact hz.2⟩
  let Good (m : ℕ) := ∃ L : Fin m → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0
  have start : Good (r+(n+1)) := by
    let A : Fin (r+(n+1)) → Fin (n+1) → ℂ := fun j i => if i.val = j.val then 1 else 0
    refine ⟨A,?_⟩
    intro z hz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz.1
    let b : Fin (r+(n+1)) := Fin.castLE (Nat.le_add_left _ _) j
    have e : rows A z b = z j := by
      unfold rows
      rw [Finset.sum_eq_single j]
      · simp [A,b]
      · intro i _ ne
        have h : i.val ≠ j.val := fun hi => ne (Fin.ext hi)
        simp [A,b,h]
      · simp
    exact ⟨b,by rw [e]; exact hj⟩
  have shrink (s : ℕ) : Good (r+s) → Good r := by
    induction s with
    | zero => exact fun h => h
    | succ s ih =>
      rintro ⟨L,avoid⟩
      have lt : dimH Y < ((2*(r+s) : ℕ) : ℝ≥0∞) :=
        hY.trans_le (Nat.cast_le.mpr (by omega))
      obtain ⟨a,ha,miss⟩ := miss_ratio lt L
      exact ih (avoid_direction _ stable L avoid a ha miss)
  exact shrink _ start

theorem small_of_dim_lt (alg : ProjAlg n Y) (hY : dimH Y < ((2*(k+1) : ℕ) : ℝ≥0∞)) :
    SmallSupport n k Y := by
  obtain ⟨L,avoid⟩ := avoid_of_dim hY
  exact ⟨alg,L,fun z hz hy => avoid z ⟨hz,hy⟩⟩

theorem small_iff_dim (alg : ProjAlg n Y) :
    SmallSupport n k Y ↔ dimH Y ≤ ((2*k : ℕ) : ℝ≥0∞) :=
  ⟨dim_of_small,fun h => small_of_dim_lt alg (h.trans_lt (Nat.cast_lt.mpr (by omega)))⟩
end SupportDimension

-- FibrePatch
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SupportLiftBase
open scoped Topology ENNReal
variable {m n k d l : ℕ} {Y : Set (HSpace n)} {C D : Set (HSpace m)}

theorem lift_c1 {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)}
    (lift : HolLiftInto C U g) {u} (hu : u ∈ U) :
    ContDiffAt ℝ 1 (fun v => projPt (g v)) u :=
  (proj_smooth (lift.2.2 u hu).1).comp u
    ((complex_c1 lift.1 lift.2.1 hu).restrict_scalars ℝ)

def FibrePatch (Y : Set (HSpace n)) (C : Set (HSpace m)) (b : ℝ≥0∞) : Prop :=
  ∃ (F : HSpace m → HSpace n) (W : Set (HSpace m)),
    IsOpen W ∧ (C ∩ W).Nonempty ∧ (∀ x ∈ C ∩ W, ContDiffAt ℝ 1 F x) ∧
    MapsTo F (C ∩ W) Y ∧ ∀ y ∈ Y, dimH {x ∈ C ∩ W | F x = y} ≤ b
variable {b : ℝ≥0∞}
end SupportDimension

-- LiftAtlas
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

theorem LiftChart.relative_open (A : LiftChart C d) {B : Set (HChartSpace d)}
    (op : IsOpen B) (sub : B ⊆ A.U) :
    ∃ W, IsOpen W ∧ (fun u => projPt (A.g u)) '' B = C ∩ W :=
  relative_open_image A.op A.image A.cont A.ret op sub

theorem HasCharts.dim_upper (atlas : HasCharts C d) :
    dimH C ≤ ((2*d : ℕ) : ENNReal) := by
  by_contra! lt
  obtain ⟨x,hx,large⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH lt
  obtain ⟨A,mem⟩ := atlas _ hx
  have high := large (C ∩ A.V)
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (A.op.mem_nhds mem)))
  rw [← A.image] at high
  have bound : DifferentiableOn ℝ (fun u => projPt (A.g u)) A.U :=
    fun _ hu => ((lift_c1 A.lift hu).differentiableAt one_ne_zero).differentiableWithinAt
  apply high.not_ge
  refine (diff_dim_le bound).trans ((dimH_mono (subset_univ A.U)).trans ?_)
  rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin]

theorem HasCharts.small (atlas : HasCharts C d) (alg : ProjAlg n C) :
    SmallSupport n d C :=
  (small_iff_dim alg).mpr atlas.dim_upper

theorem HasCharts.dim_lower (atlas : HasCharts C d) (ne : C.Nonempty) :
    ((2*d : ℕ) : ENNReal) ≤ dimH C := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨A,mem⟩ := atlas _ hx
  have diff (u) (hu : u ∈ A.U) := (lift_c1 A.lift hu).differentiableAt one_ne_zero
  have le := (chart_dim_le _ A.h A.image A.cont A.ret diff A.inj).trans (dimH_mono inter_subset_left)
  rw [Real.dimH_of_mem_nhds (A.lift.1.mem_nhds (A.coordinate ⟨hx,mem⟩).1),
    finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin] at le
  exact le
end SupportDimension

-- LocalSmooth
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SupportLiftBase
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

-- TubeAux
namespace SmallNerve
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
section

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

-- PointCharts
namespace SupportDimension
open Set OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}

structure ChartedProjective (C : Set (HSpace n)) (d : ℕ) : Prop where
  alg : ProjAlg n C
  ne : C.Nonempty
  charts : HasCharts C d

theorem ChartedProjective.cone (h : ChartedProjective C d) : (coneOf C).Nonempty := by
  obtain ⟨x,hx⟩ := h.ne
  obtain ⟨A,mem⟩ := h.charts _ hx
  exact ⟨_,A.lift.2.2 _ (A.coordinate ⟨hx,mem⟩).1⟩
end SupportDimension
namespace SmallHodge
open MvPolynomial OMA.S_wp_hodge_conjecture SupportDimension
abbrev HomVec (n : ℕ) := Fin (n+1) → ℂ
abbrev ConePoly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

namespace Padding
variable {n : ℕ} {Y : Set (HSpace n)}
lemma rep_of_mem (alg : ProjAlg n Y) {P} (h : P ∈ Y) :
    ∃ z : HomVec n, z ≠ 0 ∧ projPt z = P := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨z,hz,he,_⟩ := (eq _).mp h
  exact ⟨z,hz,he⟩
end Padding
end SmallHodge

namespace SupportDimension
variable {H F : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

def augmented (y : F) (A : H →L[ℂ] F) : ℂ × H →L[ℂ] F :=
  (ContinuousLinearMap.toSpanSingleton ℂ y).coprod A

theorem augmented_apply (y : F) (A : H →L[ℂ] F) (v : ℂ × H) :
    augmented y A v = v.1 • y + A v.2 := rfl
end SupportDimension

namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SupportLiftBase
open scoped Topology
variable {d n : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n+1) → ℂ)} {u : HChartSpace d}

theorem radial_derivative_zero {z : Fin (n+1) → ℂ} (nz : z ≠ 0) (a : ℂ) :
    fderiv ℝ projPt z (a • z) = 0 := by
  let f (t : ℝ) := z + t • (a • z)
  have der : HasDerivAt f (a • z) 0 := by
    simpa only [f,id_eq,one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const (a • z)).const_add z
  have zero : f 0 = z := by simp [f]
  have eq : (fun t => projPt (f t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => projPt z := by
    have near : ∀ᶠ t : ℝ in 𝓝 0, 1 + (t : ℂ) * a ≠ 0 :=
      (show ContinuousAt (fun t : ℝ => 1 + (t : ℂ) * a) 0 by fun_prop).eventually_ne
        (by simp)
    filter_upwards [near] with t ht
    have h : f t = (1 + (t : ℂ) * a) • z := by
      unfold f
      rw [add_smul,one_smul,mul_smul,Complex.coe_smul]
    rw [h,projPt_smul z ht]
  have d : HasFDerivAt projPt (fderiv ℝ projPt z) (f 0) := by
    rw [zero]
    exact ((proj_smooth nz).differentiableAt one_ne_zero).hasFDerivAt
  have chain : HasDerivAt (fun t => projPt (f t)) (fderiv ℝ projPt z (a • z)) 0 :=
    d.comp_hasDerivAt 0 der
  exact chain.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)

theorem augmented_injective (nz : g u ≠ 0) (diff : DifferentiableAt ℂ g u)
    (inj : Function.Injective (fderiv ℝ (fun v => projPt (g v)) u)) :
    Function.Injective (augmented (g u) (fderiv ℂ g u)) := by
  let A := fderiv ℂ g u
  let B := fderiv ℝ projPt (g u)
  have chain : fderiv ℝ (fun v => projPt (g v)) u = B.comp (A.restrictScalars ℝ) :=
    (((proj_smooth nz).differentiableAt one_ne_zero).hasFDerivAt.comp u
      (diff.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [chain] at inj
  apply (LinearMap.ker_eq_bot (f := (augmented (g u) A).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨a,v⟩ h
  change a • g u + A v = 0 at h
  have hv : v = 0 := by
    apply inj
    rw [map_zero]
    change B (A v) = 0
    rw [eq_neg_of_add_eq_zero_right h,map_neg]
    exact neg_eq_zero.mpr (radial_derivative_zero nz a)
  rw [hv,map_zero,add_zero] at h
  exact Prod.ext ((smul_eq_zero.mp h).resolve_right nz) hv
end SupportDimension

-- DescentObject
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}

structure Obj where
  n : ℕ
  S : Set (HSpace n)
  alg : ProjAlg n S

abbrev Obj.Space (A : Obj) := HSpace A.n

lemma Obj.compact (A : Obj) : IsCompact A.S := SmallNerve.isCompact_of_projAlg A.alg

lemma Obj.small (A : Obj) : SmallSupport A.n A.n A.S := by
  classical
  refine ⟨A.alg,fun j i => if i = j then 1 else 0,?_⟩
  intro z hz _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact ⟨i,by simpa using hi⟩
end SmallHodge.Descent

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SmallHodge.Descent
def ambient (n : ℕ) : Obj where
  n := n
  S := {p | ∃ z : HomVec n, z ≠ 0 ∧ projPt z = p}
  alg := by
    refine ⟨∅,fun f hf => by simp at hf,?_⟩
    intro x
    simp
end SmallHodge.Branch

end

noncomputable section
-- BranchMatrix
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open Matrix

abbrev RowChoice (n d : ℕ) := Fin (d+1) → Fin (n+1)
abbrev Frame (n d : ℕ) := Matrix (Fin (n+1)) (Fin (d+1)) ℂ
abbrev Sq (d : ℕ) := Frame d d

def restrict (F : Frame n d) (a : RowChoice n d) : Sq d := F.submatrix a id

lemma restrict_mul (F : Frame n d) (a : RowChoice n d) (C : Sq d) :
    restrict (F * C) a = restrict F a * C := by
  exact Matrix.submatrix_mul F C a id id Function.bijective_id

lemma has_minor (F : Frame n d) (inj : Function.Injective F.mulVec) :
    ∃ a : RowChoice n d, (restrict F a).det ≠ 0 := by
  classical
  have hcol := Matrix.mulVec_injective_iff.mp inj
  obtain ⟨ι,i,hi,span,lin⟩ := exists_linearIndependent' ℂ F.row
  let _ := Fintype.ofInjective i hi
  have e : Fintype.card ι = d+1 := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp lin,Set.finrank,span,
      ← F.rank_eq_finrank_span_row,F.rank_eq_finrank_span_cols,
      ← Set.finrank,← linearIndependent_iff_card_eq_finrank_span.mp hcol,Fintype.card_fin]
  let f := (Fintype.equivFinOfCardEq e).symm
  have l : LinearIndependent ℂ (restrict F (i ∘ f)).row := lin.comp f f.injective
  refine ⟨i ∘ f,?_⟩
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp l)).ne_zero

lemma row_formula (M : Sq d) (nz : M.det ≠ 0) (r x : HomVec d) :
    (∑ i, (M *ᵥ x) i * (M.updateRow i r).det) = (r ⬝ᵥ x) * M.det := by
  let c := r ᵥ* M⁻¹
  have eq : c ᵥ* M = r := by
    unfold c
    rw [vecMul_vecMul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nz),vecMul_one]
  have det (i) : (M.updateRow i r).det = c i * M.det := by
    have e := det_updateRow_sum M i c
    rw [← vecMul_eq_sum,eq] at e
    exact e
  simp_rw [det]
  calc
    _ = (c ⬝ᵥ (M *ᵥ x)) * M.det := by
      rw [dotProduct,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [dotProduct_mulVec,eq]

lemma det_diff {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (M : V → Sq d) {v : V} (h : ∀ i j, DifferentiableAt ℂ (fun u => M u i j) v) :
    DifferentiableAt ℂ (fun u => (M u).det) v := by
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply (differentiableAt_const _).mul
  suffices ∀ s : Finset (Fin (d+1)), DifferentiableAt ℂ (fun u => ∏ i ∈ s, M u (σ i) i) v
      from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h (σ i) i).mul ih
end SmallHodge.Branch

-- BranchFrame
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
open Matrix

def decompose (d : ℕ) : HomVec d →ₗ[ℂ] ℂ × HChartSpace d where
  toFun v := (v 0,fun j => v j.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma decompose_injective (d : ℕ) : Function.Injective (decompose d) := by
  intro u v e
  have a := congrArg Prod.fst e
  have c := congrArg Prod.snd e
  funext i
  cases i using Fin.cases with
  | zero => exact a
  | succ j => exact congrFun c j

def frame (b : HChartSpace d → HomVec n) (x : HChartSpace d) : Frame n d :=
  LinearMap.toMatrix' ((augmented (b x) (fderiv ℂ b x)).toLinearMap.comp (decompose d))

lemma frame_mul (b : HChartSpace d → HomVec n) (x : HChartSpace d) (v : HomVec d) :
    frame b x *ᵥ v = v 0 • b x + fderiv ℂ b x (fun j => v j.succ) := by
  rw [frame,LinearMap.toMatrix'_mulVec]
  rfl

lemma frame_inj (P : LiftChart Y d) (hx : x ∈ P.U) :
    Function.Injective (frame P.g x).mulVec := by
  have inj := augmented_injective (P.lift.2.2 x hx).1
    (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)) (P.inj x hx)
  intro u v e
  apply decompose_injective d
  apply inj
  rwa [frame_mul,frame_mul] at e
end SmallHodge.Branch

-- DescentNoether
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
open MvPolynomial
variable {X Y : Set (HSpace n)}

def vanish (Y : Set (HSpace n)) : Ideal (ConePoly n) :=
  ⨅ z : coneOf Y, RingHom.ker (eval z.val)

lemma vanish_iff {P : ConePoly n} :
    P ∈ vanish Y ↔ ∀ z ∈ coneOf Y, eval z P = 0 := by
  simp only [vanish,Ideal.mem_iInf,RingHom.mem_ker,Subtype.forall]

lemma vanish_le (sub : X ⊆ Y) : vanish Y ≤ vanish X := by
  intro P hp
  exact vanish_iff.mpr fun z hz => vanish_iff.mp hp z ⟨hz.1,sub hz.2⟩

lemma vanish_sub (ax : ProjAlg n X) (ay : ProjAlg n Y)
    (inc : vanish Y ≤ vanish X) : X ⊆ Y := by
  obtain ⟨F,hom,eq⟩ := ay
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep_of_mem ax hx
  refine (eq _).mpr ⟨z,hz,rfl,?_⟩
  intro p hp
  suffices p ∈ vanish Y from vanish_iff.mp (inc this) z ⟨hz,hx⟩
  apply vanish_iff.mpr
  intro w hw
  obtain ⟨v,hv,e,h⟩ := (eq _).mp hw.2
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 hv e.symm
  obtain ⟨d,hd⟩ := hom p hp
  rw [Facts.eval_smul hd,h p hp,mul_zero]

lemma vanish_lt (ax : ProjAlg n X) (ay : ProjAlg n Y)
    (sub : X ⊂ Y) : vanish Y < vanish X :=
  lt_of_le_not_ge (vanish_le sub.1) (fun h => sub.2 (vanish_sub ay ax h))

def Irred (Y : Set (HSpace n)) : Prop :=
  Y.Nonempty ∧ ¬ ∃ U V, ProjAlg n U ∧ ProjAlg n V ∧ U ⊂ Y ∧ V ⊂ Y ∧ U ∪ V = Y

theorem algebraic_induction {P : Set (HSpace n) → Prop}
    (step : ∀ S, ProjAlg n S → (∀ D, ProjAlg n D → D ⊂ S → P D) → P S)
    (Y : Set (HSpace n)) (ay : ProjAlg n Y) : P Y := by
  have wf : WellFounded (fun S T : Set (HSpace n) => vanish T < vanish S) :=
    InvImage.wf vanish wellFounded_gt
  induction Y using wf.induction with
  | h S ih =>
    exact step S ay (fun D hd sub => ih D (vanish_lt hd ay sub) hd)

theorem irreducible_induction {P : Set (HSpace n) → Prop}
    (empty : P ∅)
    (unit : ∀ S, ProjAlg n S → Irred S → P S)
    (join : ∀ U V, ProjAlg n U → ProjAlg n V → P U → P V → P (U ∪ V))
    (Y : Set (HSpace n)) (ay : ProjAlg n Y) : P Y := by
  refine algebraic_induction ?_ Y ay
  intro S h ih
  rcases eq_empty_or_nonempty S with e|ne
  · exact e.symm ▸ empty
  by_cases irr : Irred S
  · exact unit S h irr
  obtain ⟨U,V,au,av,us,vs,e⟩ := not_not.mp (fun no => irr ⟨ne,no⟩)
  rw [← e]
  exact join U V au av (ih U au us) (ih V av vs)
end SmallHodge.Descent

-- ProjectionLine
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {z : HomVec n} {p q : ConePoly n}

def line (z : HomVec n) (p : ConePoly n) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (p.totalDegree+1),
    Polynomial.monomial i (eval z (homogeneousComponent i p))

lemma line_eval (z : HomVec n) (p : ConePoly n) (c : ℂ) :
    (line z p).eval c = eval (c • z) p := by
  rw [line,Polynomial.eval_finsetSum]
  refine Eq.trans ?_ (congrArg (eval (c • z)) (sum_homogeneousComponent p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_monomial,Facts.eval_smul (homogeneousComponent_isHomogeneous _ _),mul_comm]

lemma line_coeff (z : HomVec n) (p : ConePoly n) (i : ℕ) :
    (line z p).coeff i = eval z (homogeneousComponent i p) := by
  rw [line,Polynomial.finsetSum_coeff]
  by_cases h : i < p.totalDegree+1
  · simp [Polynomial.coeff_monomial,h]
  have lt : p.totalDegree < i := by omega
  simp [Polynomial.coeff_monomial,h,homogeneousComponent_eq_zero i p lt]

lemma punctured_eq {u v : Polynomial ℂ}
    (e : ∀ c : ℂ, c ≠ 0 → u.eval c = v.eval c) : u = v := by
  apply mul_right_cancel₀ (Polynomial.X_ne_zero (R := ℂ))
  apply Polynomial.funext
  intro c
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X]
  by_cases ne : c = 0
  · rw [ne,mul_zero,mul_zero]
  rw [e c ne]

lemma line_zero (z : HomVec n) (p : ConePoly n) :
    line z p = 0 ↔ ∀ c : ℂ, c ≠ 0 → eval (c • z) p = 0 := by
  constructor
  · intro e c _
    rw [← line_eval,e,Polynomial.eval_zero]
  intro h
  exact punctured_eq (fun c hc => by rw [line_eval,h c hc,Polynomial.eval_zero])

lemma line_product (z : HomVec n) (p q : ConePoly n) :
    line z (p*q) = line z p * line z q := by
  apply Polynomial.funext
  intro c
  rw [Polynomial.eval_mul,line_eval,line_eval,line_eval,map_mul]

lemma line_ne {c : ℂ} (h : eval (c • z) p ≠ 0) :
    ∃ i, eval z (homogeneousComponent i p) ≠ 0 := by
  by_contra! no
  have eq : line z p = 0 := Polynomial.ext fun i => by
    rw [line_coeff,no i,Polynomial.coeff_zero]
  exact h (by rw [← line_eval,eq,Polynomial.eval_zero])

lemma zero_components (h : p ∈ vanish Y) (i : ℕ) : homogeneousComponent i p ∈ vanish Y := by
  apply vanish_iff.mpr
  intro z hz
  have eq := (line_zero z p).mpr (fun c hc => vanish_iff.mp h _ ⟨smul_ne_zero hc hz.1,
    by rw [projPt_smul _ hc]; exact hz.2⟩)
  rw [← line_coeff,eq,Polynomial.coeff_zero]
end SmallHodge.Descent.Projection

-- ProjectionPrime
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {z : HomVec n} {p q : ConePoly n} {U V : Set (HSpace n)}

lemma irred_union (alg : ProjAlg n Y) (irr : Irred Y)
    (au : ProjAlg n U) (av : ProjAlg n V) (cover : Y ⊆ U ∪ V) :
    Y ⊆ U ∨ Y ⊆ V := by
  by_contra! no
  apply irr.2
  refine ⟨Y ∩ U,Y ∩ V,intersection_alg alg au,intersection_alg alg av,
    ⟨inter_subset_left,fun h => no.1 (fun x hx => (h hx).2)⟩,
    ⟨inter_subset_left,fun h => no.2 (fun x hx => (h hx).2)⟩,?_⟩
  rw [← inter_union_distrib_left,inter_eq_left.mpr cover]

def lineLocus (p : ConePoly n) : Set (HSpace n) :=
  {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ line z p = 0}

lemma lineLocus_alg (p : ConePoly n) : ProjAlg n (lineLocus p) := by
  refine ⟨range (fun i => homogeneousComponent i p),?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,homogeneousComponent_isHomogeneous _ _⟩
  intro x
  constructor
  · rintro ⟨z,hz,e,h⟩
    refine ⟨z,hz,e,?_⟩
    rintro _ ⟨i,rfl⟩
    rw [← line_coeff,h,Polynomial.coeff_zero]
  rintro ⟨z,hz,e,h⟩
  refine ⟨z,hz,e,Polynomial.ext ?_⟩
  intro i
  rw [line_coeff,h _ ⟨i,rfl⟩,Polynomial.coeff_zero]

lemma vanish_of_line (sub : Y ⊆ lineLocus p) : p ∈ vanish Y := by
  apply vanish_iff.mpr
  intro z hz
  obtain ⟨w,hw,e,h⟩ := sub hz.2
  obtain ⟨c,hc,rfl⟩ := Facts.exists_smul_of_projPt_eq hz.1 hw e.symm
  exact (line_zero _ _).mp h c hc

lemma prime_vanish (alg : ProjAlg n Y) (irr : Irred Y) : (vanish Y).IsPrime := by
  constructor
  · obtain ⟨x,hx⟩ := irr.1
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    intro e
    have h : 1 ∈ vanish Y := e.symm ▸ Submodule.mem_top
    exact one_ne_zero ((map_one (eval z)).symm.trans (vanish_iff.mp h z ⟨hz,hx⟩))
  intro p q h
  apply Or.imp vanish_of_line vanish_of_line
  apply irred_union alg irr (lineLocus_alg p) (lineLocus_alg q)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
  have e := (line_zero z (p*q)).mpr (fun c hc => vanish_iff.mp h _ ⟨smul_ne_zero hc hz,
    by rw [projPt_smul _ hc]; exact hx⟩)
  rw [line_product,mul_eq_zero] at e
  exact e.imp (fun a => ⟨z,hz,rfl,a⟩) (fun a => ⟨z,hz,rfl,a⟩)
end SmallHodge.Descent.Projection

-- ProjectionFinite
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}

abbrev MatrixRows (n k : ℕ) := Fin (k+1) → HomVec n
variable {K : Type} [Field K] [Algebra ℂ K]

lemma coordinate_field (alg : ProjAlg n Y) (irr : Irred Y) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ E) (φ : ConePoly n →ₐ[ℂ] E),
      ∀ p, φ p = 0 ↔ p ∈ vanish Y := by
  let _ := prime_vanish alg irr
  let Q := (ConePoly n) ⧸ vanish Y
  let E := FractionRing Q
  let φ : ConePoly n →ₐ[ℂ] E :=
    (IsScalarTower.toAlgHom ℂ Q E).comp (Ideal.Quotient.mkₐ ℂ (vanish Y))
  refine ⟨E,inferInstance,inferInstance,φ,?_⟩
  intro p
  change algebraMap Q E (Ideal.Quotient.mk (vanish Y) p) = 0 ↔ _
  rw [← map_zero (algebraMap Q E),(IsFractionRing.injective Q E).eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

lemma over_field (S : Subalgebra ℂ K) (F : IntermediateField ℂ K)
    (le : S ≤ F.toSubalgebra) {x : K} (h : IsIntegral S x) :
    IsIntegral F x := by
  let ι : S →ₐ[ℂ] F := Subalgebra.inclusion le
  obtain ⟨p,hp,root⟩ := h
  refine ⟨p.map ι.toRingHom,hp.map _,?_⟩
  change Polynomial.eval₂ (algebraMap F K) x (p.map ι.toRingHom) = 0
  rw [Polynomial.eval₂_map]
  exact root

def rowField (φ : ConePoly n →ₐ[ℂ] K) (T : MatrixRows n k) : IntermediateField ℂ K :=
  IntermediateField.adjoin ℂ (range (fun j => φ (linearRow (T j))))

def Avoids (Y : Set (HSpace n)) (T : MatrixRows n k) : Prop :=
  ∀ z ∈ coneOf Y, rows T z ≠ 0

lemma eval_rows (T : MatrixRows n k) (z : HomVec n) :
    rowValues (fun j => linearRow (T j)) z = rows T z := by
  funext j
  exact eval_linearRow _ _

lemma finite_rows (small : SmallSupport n k Y) (φ : ConePoly n →ₐ[ℂ] K)
    (ker : ∀ p, φ p = 0 ↔ p ∈ vanish Y) :
    ∃ T : MatrixRows n k, Avoids Y T ∧ ∀ i, IsIntegral (rowField φ T) (φ (X i)) := by
  obtain ⟨L,P,one,eq⟩ := column_equations small
  let T : MatrixRows n k := fun j i => L (j,i)
  let g := fun j => linearRow (T j)
  have unit (i) : eval (0 : HomVec k) (P i) = 1 := by
    simpa only [aeval_eq_eval] using one i
  have rel (i) (z) (hz : z ∈ coneOf Y) (hi : z i ≠ 0) :
      eval (fun j => rows T z j / z i) (P i) = 0 := by
    have h := eq z hz.1 hz.2 i hi
    rw [aeval_eq_eval] at h
    exact h
  refine ⟨T,?_,?_⟩
  · intro z hz h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.1
    have bad := rel i z hz hi
    rw [h,show (fun j => (0 : HomVec k) j / z i) = 0 by ext; simp,unit] at bad
    exact one_ne_zero bad
  intro i
  let S := Algebra.adjoin ℂ (range (fun j => φ (g j)))
  have inc : S ≤ (rowField φ T).toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin ℂ _)
  apply over_field S _ inc
  apply specialize_monic (coneOf Y) g φ (fun p h => (ker p).mpr (vanish_iff.mpr h))
    (X i) (reciprocal (P i)) (reciprocal_monic _ (unit i))
  intro z hz
  rw [eval_X,show rowValues g z = rows T z from eval_rows _ _]
  exact reciprocal_root _ _ _ (rel i z hz)
end SmallHodge.Descent.Projection

-- ProjectionSimple
namespace SmallHodge.Descent.Projection
open IntermediateField
variable {F E I : Type} [Field F] [Field E] [Algebra ℂ F] [Algebra F E]
  [Finite (IntermediateField F E)]

lemma constant_pair (F : Type) [Field F] [Algebra ℂ F] [Algebra F E]
    [Finite (IntermediateField F E)] (a b : E) :
    ∃ c : ℂ, ∀ H : IntermediateField F E, a + algebraMap ℂ F c • b ∈ H →
      a ∈ H ∧ b ∈ H := by
  let f (c : ℂ) := IntermediateField.adjoin F {a + algebraMap ℂ F c • b}
  obtain ⟨c,d,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨c,?_⟩
  intro H one
  have le : f d ≤ H := eq ▸ adjoin_simple_le_iff.mpr one
  have two : a + algebraMap ℂ F d • b ∈ H := le (mem_adjoin_simple_self F _)
  let t := algebraMap ℂ F c - algebraMap ℂ F d
  have nz : t ≠ 0 := sub_ne_zero.mpr ((algebraMap ℂ F).injective.ne ne)
  have m : t • b ∈ H := by
    simpa only [t,sub_smul,add_sub_add_left_eq_sub] using H.sub_mem one two
  have hb : b ∈ H := by
    simpa only [inv_smul_smul₀ nz] using H.smul_mem (x := t⁻¹) m
  exact ⟨by simpa only [add_sub_cancel_right] using
    H.sub_mem one (H.smul_mem (x := algebraMap ℂ F c) hb),hb⟩

lemma constant_many (F : Type) [Field F] [Algebra ℂ F] [Algebra F E]
    [Finite (IntermediateField F E)] (x : I → E) (s : Finset I) :
    ∃ r : I → ℂ, ∀ H : IntermediateField F E,
      (∑ i ∈ s, algebraMap ℂ F (r i) • x i) ∈ H → ∀ i ∈ s, x i ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s out ih =>
    obtain ⟨r,gen⟩ := ih
    obtain ⟨c,h⟩ := constant_pair F (∑ j ∈ s, algebraMap ℂ F (r j) • x j) (x i)
    refine ⟨Function.update r i c,?_⟩
    intro H hsum
    rw [Finset.sum_insert out,Function.update_self,add_comm] at hsum
    have e : (∑ j ∈ s, algebraMap ℂ F (Function.update r i c j) • x j) =
        ∑ j ∈ s, algebraMap ℂ F (r j) • x j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun u => out (u ▸ hj))]
    rw [e] at hsum
    obtain ⟨a,b⟩ := h H hsum
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|old
    · exact b
    exact gen H a j old
end SmallHodge.Descent.Projection

-- ProjectionPrimitive
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {K I : Type} [Field K] [Algebra ℂ K]

lemma constant_projection [Fintype I] (F : IntermediateField ℂ K)
    (x : I → K) (int : ∀ i, IsIntegral F (x i)) :
    ∃ r : I → ℂ, ∀ H : IntermediateField ℂ K, F ≤ H →
      (∑ i, algebraMap ℂ K (r i) * x i) ∈ H → ∀ i, x i ∈ H := by
  let E := IntermediateField.adjoin F (range x)
  let y (i : I) : E := ⟨x i,IntermediateField.subset_adjoin F _ ⟨i,rfl⟩⟩
  have finite : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact int i)
  have small : Finite (IntermediateField F E) :=
    Field.finite_intermediateField_of_exists_primitive_element F E
      (Field.exists_primitive_element F E)
  obtain ⟨r,gen⟩ := constant_many F y Finset.univ
  refine ⟨r,?_⟩
  intro H le hr i
  let D : IntermediateField F E := IntermediateField.comap E.val
    (IntermediateField.extendScalars le)
  have h : (∑ j, algebraMap ℂ F (r j) • y j) ∈ D := by
    change E.val (∑ j, algebraMap ℂ F (r j) • y j) ∈ H
    rw [map_sum]
    have eq (j : I) : E.val (algebraMap ℂ F (r j) • y j) =
        algebraMap ℂ K (r j) * x j := by
      rw [map_smul,Algebra.smul_def,← IsScalarTower.algebraMap_apply ℂ F K]
      rfl
    simpa only [eq] using hr
  exact gen D h i (Finset.mem_univ _)

def prepend (T : MatrixRows n k) (u : HomVec n) : MatrixRows n (k+1) :=
  Fin.cons u T

lemma prepend_zero (T : MatrixRows n k) (u : HomVec n) :
    prepend T u 0 = u := by simp [prepend]

lemma prepend_succ (T : MatrixRows n k) (u : HomVec n) (j : Fin (k+1)) :
    prepend T u j.succ = T j := by simp [prepend]

lemma avoid_prepend {T : MatrixRows n k} (a : Avoids Y T) (u : HomVec n) :
    Avoids Y (prepend T u) := by
  intro z hz e
  apply a z hz
  funext j
  have h := congrFun e j.succ
  simpa only [SupportDimension.rows,prepend_succ,Pi.zero_apply] using h

def trunc (T : MatrixRows n (k+1)) : MatrixRows n k := fun j => T j.succ

lemma primitive_projection (small : SmallSupport n k Y) (φ : ConePoly n →ₐ[ℂ] K)
    (ker : ∀ p, φ p = 0 ↔ p ∈ vanish Y) :
    ∃ T : MatrixRows n (k+1), Avoids Y T ∧ Avoids Y (trunc T) ∧ ∀ i, φ (X i) ∈ rowField φ T := by
  obtain ⟨T,a,h⟩ := finite_rows small φ ker
  obtain ⟨r,gen⟩ := constant_projection (rowField φ T) (fun i => φ (X i)) h
  refine ⟨prepend T r,avoid_prepend a _,?_,gen _ ?_ ?_⟩
  · have hz : trunc (prepend T r) = T := funext (prepend_succ T r)
    rw [hz]
    exact a
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    exact IntermediateField.subset_adjoin ℂ _ ⟨j.succ,by simp only [prepend_succ]⟩
  have ev : (∑ i, algebraMap ℂ K (r i) * φ (X i)) = φ (linearRow r) := by
    rw [linearRow,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,← φ.commutes]
    rfl
  rw [ev]
  exact IntermediateField.subset_adjoin ℂ _ ⟨0,by simp only [prepend_zero]⟩
end SmallHodge.Descent.Projection

-- ProjectionFraction
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {K I : Type} [Field K] [Algebra ℂ K]

lemma fraction_one (a : Fin (m+1) → K) {x : K}
    (mem : x ∈ IntermediateField.adjoin ℂ (range a)) :
    ∃ p q : ConePoly m, aeval a q ≠ 0 ∧ x * aeval a q = aeval a p := by
  by_cases e : x = 0
  · exact ⟨0,1,by simp,by simp [e]⟩
  obtain ⟨p,q,eq⟩ := (IntermediateField.mem_adjoin_range_iff ℂ a x).mp mem
  have nz : aeval a q ≠ 0 := fun h => e (by rw [eq,h,div_zero])
  exact ⟨p,q,nz,(eq_div_iff nz).mp eq⟩

lemma fraction_many [Fintype I] (a : Fin (m+1) → K) (x : I → K)
    (mem : ∀ i, x i ∈ IntermediateField.adjoin ℂ (range a)) :
    ∃ (p : I → ConePoly m) (q : ConePoly m), aeval a q ≠ 0 ∧
      ∀ i, x i * aeval a q = aeval a (p i) := by
  classical
  choose p q ne eq using fun i => fraction_one a (mem i)
  refine ⟨fun i => p i * ∏ j ∈ Finset.univ.erase i, q j,∏ j, q j,?_,?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ne i
  intro i
  rw [← Finset.mul_prod_erase _ q (Finset.mem_univ i),map_mul,← mul_assoc,eq,map_mul]

def pull (T : MatrixRows n m) : ConePoly m →ₐ[ℂ] ConePoly n :=
  bind₁ (fun j => linearRow (T j))

lemma pull_eval (T : MatrixRows n m) (z : HomVec n) (p : ConePoly m) :
    eval z (pull T p) = eval (rows T z) p := by
  rw [← eval_rows T z]
  exact eval₂Hom_bind₁ (RingHom.id ℂ) z (fun j => linearRow (T j)) p

lemma pull_aeval (T : MatrixRows n m) (φ : ConePoly n →ₐ[ℂ] K) :
    φ.comp (pull T) = aeval (fun j => φ (linearRow (T j))) := by
  ext j
  simp [pull]

lemma polynomial_inverse (T : MatrixRows n m) (φ : ConePoly n →ₐ[ℂ] K)
    (ker : ∀ p, φ p = 0 ↔ p ∈ vanish Y)
    (gen : ∀ i, φ (X i) ∈ rowField φ T) :
    ∃ (p : Fin (n+1) → ConePoly m) (q : ConePoly m),
      (∃ z ∈ coneOf Y, eval (rows T z) q ≠ 0) ∧
      ∀ z ∈ coneOf Y, ∀ i, z i * eval (rows T z) q = eval (rows T z) (p i) := by
  obtain ⟨p,q,nz,e⟩ := fraction_many (fun j => φ (linearRow (T j))) (fun i => φ (X i)) gen
  rw [← pull_aeval T φ] at nz e
  refine ⟨p,q,?_,?_⟩
  · by_contra! no
    apply nz
    exact (ker (pull T q)).mpr (vanish_iff.mpr fun z hz => (pull_eval T z q).trans (no z hz))
  intro z hz i
  have h : X i * pull T q - pull T (p i) ∈ vanish Y := by
    apply (ker _).mp
    rw [map_sub,map_mul,sub_eq_zero]
    exact e i
  have v := vanish_iff.mp h z hz
  rw [map_sub,map_mul,eval_X,pull_eval,pull_eval,sub_eq_zero] at v
  exact v
end SmallHodge.Descent.Projection

-- ProjectionInverse
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {z : HomVec n}

lemma rows_smul (T : MatrixRows n m) (z : HomVec n) (c : ℂ) :
    rows T (c • z) = c • rows T z := by
  funext j
  simp only [SupportDimension.rows,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma cone_scale (h : z ∈ coneOf Y) {c : ℂ} (hc : c ≠ 0) : c • z ∈ coneOf Y :=
  ⟨smul_ne_zero hc h.1,by rw [projPt_smul _ hc]; exact h.2⟩

lemma extract_degree {p q : ConePoly m} {i : Fin (n+1)}
    (h : ∀ z ∈ coneOf Y, z i * eval (rows T z) q = eval (rows T z) p)
    (hz : z ∈ coneOf Y) (j : ℕ) :
    z i * eval (rows T z) (homogeneousComponent j q) =
      eval (rows T z) (homogeneousComponent (j+1) p) := by
  have e : Polynomial.X * (Polynomial.C (z i) * line (rows T z) q) =
      line (rows T z) p := by
    apply punctured_eq
    intro c hc
    have a := h _ (cone_scale hz hc)
    rw [rows_smul,Pi.smul_apply,smul_eq_mul,mul_assoc] at a
    rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
      line_eval,line_eval,a]
  rw [← line_coeff,← line_coeff,e.symm,Polynomial.coeff_X_mul,Polynomial.coeff_C_mul]

structure Inverse (Y : Set (HSpace n)) (T : MatrixRows n m) where
  avoids : Avoids Y T
  deg : ℕ
  p : Fin (n+1) → ConePoly m
  q : ConePoly m
  hp : ∀ i, (p i).IsHomogeneous (deg+1)
  hq : q.IsHomogeneous deg
  good : ∃ z ∈ coneOf Y, eval (rows T z) q ≠ 0
  eq : ∀ z ∈ coneOf Y, ∀ i, z i * eval (rows T z) q = eval (rows T z) (p i)

theorem birational (small : SmallSupport n k Y) (irr : Irred Y) :
    ∃ T : MatrixRows n (k+1), Avoids Y (trunc T) ∧ Nonempty (Inverse Y T) := by
  obtain ⟨K,_,_,φ,ker⟩ := coordinate_field small.1 irr
  obtain ⟨T,a,tailAvoid,gen⟩ := primitive_projection small φ ker
  obtain ⟨p,q,⟨w,hw,nz⟩,e⟩ := polynomial_inverse T φ ker gen
  obtain ⟨j,hj⟩ := line_ne (z := rows T w) (p := q) (c := 1) (by rw [one_smul]; exact nz)
  exact ⟨T,tailAvoid,⟨a,j,fun i => homogeneousComponent (j+1) (p i),homogeneousComponent j q,
    fun i => homogeneousComponent_isHomogeneous _ _,homogeneousComponent_isHomogeneous _ _,
    ⟨w,hw,hj⟩,fun _ hz i => extract_degree (fun z hz => e z hz i) hz j⟩⟩
end SmallHodge.Descent.Projection

-- DescentEqualizer
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
open MvPolynomial
variable {A B : Obj}

lemma diagonal {x y : HomVec n} (hx : x ≠ 0) (hy : y ≠ 0) :
    projPt x = projPt y ↔ ∀ i j, x i * y j = x j * y i := by
  constructor
  · intro eq
    obtain ⟨a,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hx hy eq
    intro i j
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  intro h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  have nj : y j ≠ 0 := hj
  have e : y j • x = x j • y := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_comm,h]
  have nx : x j ≠ 0 := fun z => smul_ne_zero nj hx (by rw [e,z,zero_smul])
  rw [← projPt_smul x nj,e,projPt_smul y nx]
end SmallHodge.Descent

-- ProjectionImage
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {z : HomVec n} {w : HomVec m}

def target (Y : Set (HSpace n)) (T : MatrixRows n m) : Set (HSpace m) :=
  (fun z => projPt (rows T z)) '' coneOf Y

lemma target_rep (a : Avoids Y T) (hz : z ∈ coneOf Y) :
    rows T z ∈ coneOf (target Y T) :=
  ⟨a z hz,z,hz,rfl⟩

lemma target_cone (a : Avoids Y T) (hw : w ∈ coneOf (target Y T)) :
    ∃ z ∈ coneOf Y, rows T z = w := by
  obtain ⟨z,hz,e⟩ := hw.2
  have nw := a z hz
  obtain ⟨c,hc,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 nw e.symm
  exact ⟨_,cone_scale hz hc,rows_smul _ _ _⟩

abbrev MatrixIndex (m : ℕ) := Fin (m+1) × Fin (m+1)

def minorRows (T : MatrixRows n m) (w : HomVec m)
    (a : MatrixIndex m × Fin (n+1)) : ℂ :=
  w a.1.1 * T a.1.2 a.2 - w a.1.2 * T a.1.1 a.2

def minors (T : MatrixRows n m)
    (a : MatrixIndex m × Fin (n+1)) : ConePoly m :=
  X a.1.1 * C (T a.1.2 a.2) - X a.1.2 * C (T a.1.1 a.2)

lemma minor_eq (T : MatrixRows n m) (w : HomVec m) (z : HomVec n)
    (i j : Fin (m+1)) :
    (∑ s, minorRows T w ((i,j),s) * z s) = w i * rows T z j - w j * rows T z i := by
  simp only [minorRows,SupportDimension.rows,sub_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.mul_sum]

lemma minor_eval (T : MatrixRows n m) (w : HomVec m)
    (p : MvPolynomial (MatrixIndex m × Fin (n+1)) ℂ) :
    eval w (aeval (minors T) p) = eval (minorRows T w) p := by
  rw [← aeval_eq_eval,comp_aeval_apply]
  have h : (fun i => aeval w (minors T i)) = minorRows T w := by
    funext i
    simp [minors,minorRows]
  rw [h,aeval_eq_eval]

lemma separate_target (alg : ProjAlg n Y) (a : Avoids Y T)
    (nz : w ≠ 0) (miss : projPt w ∉ target Y T) :
    ∃ p ∈ vanish (target Y T), eval w p = 1 := by
  have good : ∀ z ∈ coneOf Y, ∃ l, (∑ s, minorRows T w (l,s) * z s) ≠ 0 := by
    intro z hz
    by_contra! no
    apply miss
    refine ⟨z,hz,((diagonal nz (a z hz)).mpr ?_).symm⟩
    intro i j
    exact sub_eq_zero.mp ((minor_eq T w z i j).symm.trans (no (i,j)))
  obtain ⟨p,hp,exc⟩ := cone_row_opens alg _ (minorRows T w) good
  refine ⟨aeval (minors T) p,?_,by rw [minor_eval,hp]⟩
  apply vanish_iff.mpr
  intro v hv
  obtain ⟨z,hz,rfl⟩ := target_cone a hv
  rw [minor_eval]
  by_contra h
  obtain ⟨⟨i,j⟩,bad⟩ := exc _ h z hz
  exact bad (by rw [minor_eq,mul_comm,sub_self])

lemma target_alg (alg : ProjAlg n Y) (a : Avoids Y T) : ProjAlg m (target Y T) := by
  let P := {p : ConePoly m | (∃ j, p.IsHomogeneous j) ∧ p ∈ vanish (target Y T)}
  refine ⟨P,fun _ h => h.1,?_⟩
  intro x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,a z hz,rfl,fun _ h => vanish_iff.mp h.2 _ (target_rep a hz)⟩
  rintro ⟨w,nz,rfl,h⟩
  by_contra miss
  obtain ⟨p,hp,e⟩ := separate_target alg a nz miss
  obtain ⟨i,ne⟩ := line_ne (z := w) (p := p) (c := 1) (by rw [one_smul,e]; exact one_ne_zero)
  exact ne (h _ ⟨⟨i,homogeneousComponent_isHomogeneous _ _⟩,zero_components hp i⟩)
end SmallHodge.Descent.Projection

-- ProjectionIrred
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {Z : Set (HSpace n)}

lemma outside_ideal (alg : ProjAlg n Y) (az : ProjAlg n Z) (miss : ¬ Y ⊆ Z) :
    ∃ p ∈ vanish Z, p ∉ vanish Y := by
  by_contra! no
  exact miss (vanish_sub alg az (fun _ h => no _ h))

lemma irred_of_prime (alg : ProjAlg n Y) (ne : Y.Nonempty) (pr : (vanish Y).IsPrime) :
    Irred Y := by
  refine ⟨ne,?_⟩
  rintro ⟨U,V,au,av,us,vs,e⟩
  obtain ⟨p,hp,np⟩ := outside_ideal alg au us.2
  obtain ⟨q,hq,nq⟩ := outside_ideal alg av vs.2
  have h : p*q ∈ vanish Y := by
    apply vanish_iff.mpr
    intro z hz
    rw [map_mul]
    rcases show projPt z ∈ U ∪ V from e.symm ▸ hz.2 with hu|hv
    · rw [vanish_iff.mp hp z ⟨hz.1,hu⟩,zero_mul]
    · rw [vanish_iff.mp hq z ⟨hz.1,hv⟩,mul_zero]
  exact (pr.mem_or_mem h).elim np nq

lemma pull_vanish (a : Avoids Y T) (p : ConePoly m) :
    pull T p ∈ vanish Y ↔ p ∈ vanish (target Y T) := by
  rw [vanish_iff,vanish_iff]
  constructor
  · intro h w hw
    obtain ⟨z,hz,rfl⟩ := target_cone a hw
    rw [← pull_eval,h _ hz]
  intro h z hz
  rw [pull_eval,h _ (target_rep a hz)]

lemma target_irred (alg : ProjAlg n Y) (irr : Irred Y) (a : Avoids Y T) :
    Irred (target Y T) := by
  apply irred_of_prime (target_alg alg a)
  · obtain ⟨x,hx⟩ := irr.1
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    exact ⟨_,(target_rep a (z := z) ⟨hz,hx⟩).2⟩
  have e : vanish (target Y T) = Ideal.comap (pull T) (vanish Y) :=
    Ideal.ext fun p => (pull_vanish a p).symm
  rw [e]
  let _ := prime_vanish alg irr
  exact Ideal.IsPrime.comap _

def composeRows (D : MatrixRows m k) (T : MatrixRows n m) : MatrixRows n k :=
  fun j i => ∑ b, D j b * T b i

lemma rows_comp (D : MatrixRows m k) (T : MatrixRows n m) (z : HomVec n) :
    rows (composeRows D T) z = rows D (rows T z) := by
  funext j
  simp only [SupportDimension.rows,composeRows,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma small_back (alg : ProjAlg n Y) (a : Avoids Y T) (sm : SmallSupport m k (target Y T)) :
    SmallSupport n k Y := by
  obtain ⟨_,D,avoids⟩ := sm
  refine ⟨alg,composeRows D T,?_⟩
  intro z nz hz
  have h := target_rep a (z := z) ⟨nz,hz⟩
  change ∃ j, rows (composeRows D T) z j ≠ 0
  rw [rows_comp]
  exact avoids _ h.1 h.2
end SmallHodge.Descent.Projection

-- ProjectionMinimum
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {Z : Set (HSpace (k+1))} {T : MatrixRows n (k+1)}

def MinimumRows (Y : Set (HSpace n)) (k : ℕ) : Prop :=
  ∀ M : Fin k → HomVec n, ∃ z ∈ coneOf Y, rows M z = 0

lemma minimum_rows (alg : ProjAlg n Y) (ne : Y.Nonempty)
    (min : ∀ j < k, ¬ SmallSupport n j Y) : MinimumRows Y k := by
  intro M
  cases k with
  | zero =>
    obtain ⟨x,hx⟩ := ne
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    exact ⟨z,⟨hz,hx⟩,funext fun i => Fin.elim0 i⟩
  | succ k =>
    by_contra! no
    refine min k (Nat.lt_succ_self _) ⟨alg,M,?_⟩
    intro z hz hy
    exact Function.ne_iff.mp (no z ⟨hz,hy⟩)

def tails (k : ℕ) : MatrixRows (k+1) k :=
  fun j i => if i = j.succ then 1 else 0

lemma rows_tails (w : HomVec (k+1)) :
    rows (tails k) w = (fun j => w j.succ) := by
  funext j
  simp [SupportDimension.rows,tails]

lemma target_tails (a : Avoids Y T) (at' : Avoids Y (trunc T)) :
    Avoids (target Y T) (tails k) := by
  intro w hw
  obtain ⟨z,hz,rfl⟩ := target_cone a hw
  rw [rows_tails]
  exact at' z hz

lemma independent {D : MatrixRows n k} (a : Avoids Y D) (min : MinimumRows Y k)
    {p : ConePoly k} (v : ∀ z ∈ coneOf Y, eval (rows D z) p = 0) : p = 0 := by
  by_contra bad
  obtain ⟨x,hx,nz⟩ := direction_ne p bad
  obtain ⟨M,hm⟩ := avoid_direction (coneOf Y) (fun _ hz _ hc => cone_scale hz hc)
    D (fun z hz => Function.ne_iff.mp (a z hz)) x hx (fun z hz e => nz (e ▸ v z hz))
  obtain ⟨z,hz,zero⟩ := min M
  obtain ⟨j,nj⟩ := hm z hz
  exact nj (by rw [zero]; rfl)

lemma minimal_projection (alg : ProjAlg n Y) (irr : Irred Y) :
    ∃ (k : ℕ) (T : MatrixRows n (k+1)), Nonempty (Inverse Y T) ∧
      Irred (target Y T) ∧ ProjAlg (k+1) (target Y T) ∧
      MinimumRows (target Y T) k ∧ Avoids (target Y T) (tails k) := by
  classical
  have ex : ∃ j, SmallSupport n j Y := ⟨n,Obj.small ⟨n,Y,alg⟩⟩
  let k := Nat.find ex
  obtain ⟨T,ta,⟨I⟩⟩ := birational (Nat.find_spec ex) irr
  have it := target_irred alg irr I.avoids
  have ht := target_alg alg I.avoids
  refine ⟨k,T,⟨I⟩,it,ht,minimum_rows ht it.1 ?_,target_tails I.avoids ta⟩
  intro j hj sm
  exact Nat.find_min ex hj (small_back alg I.avoids sm)
end SmallHodge.Descent.Projection

-- ProjectionPolynomial
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {K : Type} [Field K]

lemma as_eval (f : Polynomial (ConePoly k) →+* K)
    (p : Polynomial (ConePoly k)) :
    f p = Polynomial.eval₂ (f.comp Polynomial.C) (f Polynomial.X) p := by
  have e : f = Polynomial.eval₂RingHom (f.comp Polynomial.C) (f Polynomial.X) := by
    ext a
    all_goals simp
  exact DFunLike.congr_fun e p

lemma principal_kernel (f : Polynomial (ConePoly k) →+* K)
    (inj : Function.Injective (f.comp Polynomial.C))
    (int : ∃ p, p.Monic ∧ f p = 0) :
    ∃ q : Polynomial (ConePoly k), q.Monic ∧ ∀ p, f p = 0 ↔ q ∣ p := by
  let _ : Algebra (ConePoly k) K := (f.comp Polynomial.C).toAlgebra
  have tf : Module.IsTorsionFree (ConePoly k) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  have h : IsIntegral (ConePoly k) (f Polynomial.X) := by
    obtain ⟨p,mp,hp⟩ := int
    refine ⟨p,mp,?_⟩
    exact (as_eval f p).symm.trans hp
  refine ⟨minpoly (ConePoly k) (f Polynomial.X),minpoly.monic h,?_⟩
  intro p
  rw [as_eval f p]
  exact minpoly.isIntegrallyClosed_dvd_iff h p

def splitVar (k : ℕ) : ConePoly (k+1) ≃ₐ[ℂ] Polynomial (ConePoly k) :=
  MvPolynomial.finSuccEquiv ℂ (k+1)

lemma split_eval (z : HomVec (k+1)) (p : ConePoly (k+1)) :
    Polynomial.eval₂ (eval (fun j => z j.succ)) (z 0) (splitVar k p) = eval z p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [splitVar,MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,map_mul,eval_X]
    cases i using Fin.cases with
    | zero => rw [splitVar,MvPolynomial.finSuccEquiv_X_zero,Polynomial.eval₂_X]
    | succ i => rw [splitVar,MvPolynomial.finSuccEquiv_X_succ,Polynomial.eval₂_C,eval_X]

lemma unsplit_eval (z : HomVec (k+1)) (p : Polynomial (ConePoly k)) :
    eval z ((splitVar k).symm p) =
      Polynomial.eval₂ (eval (fun j => z j.succ)) (z 0) p := by
  rw [← split_eval,AlgEquiv.apply_symm_apply]
end SmallHodge.Descent.Projection

-- ProjectionMonic
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {Z : Set (HSpace (k+1))} {T : MatrixRows n k}

theorem integral_given_rows (alg : ProjAlg n Y) (a : Avoids Y T) (b : Fin (n+1)) :
    ∃ q : Polynomial (ConePoly k), q.Monic ∧ ∀ z ∈ coneOf Y,
      Polynomial.eval₂ (eval (rows T z)) (z b) q = 0 := by
  let L (ij : Fin (k+1) × Fin (n+1)) := T ij.1 ij.2
  obtain ⟨p,one,good⟩ := cone_row_opens alg _ L
    (fun z hz => Function.ne_iff.mp (a z hz))
  let V (ij : Fin (k+1) × Fin (n+1)) : ConePoly k :=
    C (L ij) - if ij.2 = b then X ij.1 else 0
  let D (u : HomVec k) (ij : Fin (k+1) × Fin (n+1)) :=
    L ij - if ij.2 = b then u ij.1 else 0
  let P := aeval V p
  have e (u : HomVec k) : eval u P = eval (D u) p := by
    unfold P
    rw [← aeval_eq_eval,comp_aeval_apply,aeval_eq_eval]
    have eq : (fun ij => aeval u (V ij)) = D u := by
      funext ij
      by_cases h : ij.2 = b <;> simp [V,D,h,aeval_eq_eval]
    rw [eq]
  refine ⟨reciprocal P,reciprocal_monic _ ?_,?_⟩
  · rw [e,show D 0 = L by funext ij; simp [D]]
    exact one
  intro z hz
  apply reciprocal_root
  intro hb
  rw [e]
  by_contra nz
  obtain ⟨r,hr⟩ := good _ nz z hz
  apply hr
  simp only [D,L,SupportDimension.rows,sub_mul,Finset.sum_sub_distrib,ite_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,div_mul_cancel₀ _ hb,sub_self]

lemma integral_head (alg : ProjAlg (k+1) Z) (a : Avoids Z (tails k)) :
    ∃ q : Polynomial (ConePoly k), q.Monic ∧ (splitVar k).symm q ∈ vanish Z := by
  obtain ⟨q,hq,root⟩ := integral_given_rows alg a 0
  refine ⟨q,hq,vanish_iff.mpr ?_⟩
  intro z hz
  rw [unsplit_eval,← rows_tails,root z hz]

lemma principal_cone (alg : ProjAlg (k+1) Z) (irr : Irred Z) (a : Avoids Z (tails k))
    (min : MinimumRows Z k) :
    ∃ p : ConePoly (k+1), (splitVar k p).Monic ∧ ∀ g, g ∈ vanish Z ↔ p ∣ g := by
  obtain ⟨K,_,_,φ,ker⟩ := coordinate_field alg irr
  let e := splitVar k
  let f : Polynomial (ConePoly k) →+* K := φ.toRingHom.comp e.symm.toRingEquiv.toRingHom
  have exactF (q) : f q = 0 ↔ e.symm q ∈ vanish Z := ker _
  have inj : Function.Injective (f.comp Polynomial.C) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have h := (exactF (Polynomial.C p)).mp hp
    apply independent a min
    intro z hz
    have v := vanish_iff.mp h z hz
    rw [rows_tails]
    unfold e at v
    rwa [unsplit_eval,Polynomial.eval₂_C] at v
  obtain ⟨g,monic,root⟩ := integral_head alg a
  obtain ⟨q,hq,eq⟩ := principal_kernel f inj ⟨g,monic,(exactF g).mpr root⟩
  refine ⟨e.symm q,by change (e _).Monic; rw [AlgEquiv.apply_symm_apply]; exact hq,?_⟩
  intro p
  have r := (exactF (e p)).symm.trans (eq (e p))
  rw [AlgEquiv.symm_apply_apply] at r
  rw [r]
  constructor
  · intro h
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm h
  intro h
  simpa only [AlgEquiv.apply_symm_apply] using map_dvd e h
end SmallHodge.Descent.Projection

-- ProjectionHypersurface
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {p : ConePoly n}

lemma principal_homogeneous (gen : ∀ g, g ∈ vanish Y ↔ p ∣ g) :
    p.IsHomogeneous p.totalDegree := by
  have hp := (gen p).mpr dvd_rfl
  have eq : p = homogeneousComponent p.totalDegree p := by
    calc
      p = ∑ i ∈ Finset.range (p.totalDegree+1), homogeneousComponent i p :=
        (sum_homogeneousComponent p).symm
      _ = homogeneousComponent p.totalDegree p := by
        apply Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _))
        intro i hi ne
        by_contra nz
        have le := totalDegree_le_of_dvd_of_isDomain ((gen _).mp (zero_components hp i)) nz
        have bound := (homogeneousComponent_isHomogeneous i p).totalDegree_le
        rw [Finset.mem_range] at hi
        omega
  have h := homogeneousComponent_isHomogeneous p.totalDegree p
  rwa [← eq] at h

def locus (p : ConePoly n) : Set (HSpace n) :=
  {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z p = 0}

lemma principal_locus (alg : ProjAlg n Y) (gen : ∀ g, g ∈ vanish Y ↔ p ∣ g) :
    Y = locus p := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    exact ⟨z,hz,rfl,vanish_iff.mp ((gen _).mpr dvd_rfl) z ⟨hz,hx⟩⟩
  have al : ProjAlg n (locus p) := by
    refine ⟨{p},?_,?_⟩
    · rintro g (rfl : g = p)
      exact ⟨_,principal_homogeneous gen⟩
    intro x
    simp [locus]
  apply vanish_sub al alg
  intro q hq
  obtain ⟨u,rfl⟩ := (gen q).mp hq
  apply vanish_iff.mpr
  rintro z ⟨nz,w,nw,e,h⟩
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq nz nw e.symm
  rw [map_mul,Facts.eval_smul (principal_homogeneous gen),h,mul_zero,zero_mul]

lemma principal_prime (pr : (vanish Y).IsPrime) (gen : ∀ g, g ∈ vanish Y ↔ p ∣ g)
    (ne : p ≠ 0) : Prime p := by
  refine ⟨ne,fun h => pr.ne_top ((vanish Y).eq_top_of_isUnit_mem ((gen _).mpr dvd_rfl) h),?_⟩
  intro a b h
  exact (pr.mem_or_mem ((gen _).mpr h)).imp (gen a).mp (gen b).mp

def Standard (p : ConePoly (k+1)) : Prop :=
  Prime p ∧ p.IsHomogeneous p.totalDegree ∧ (splitVar k p).Monic
end SmallHodge.Descent.Projection

-- ProjectionBound
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {z : HomVec n} {w : HomVec m}

def affine (Y : Set (HSpace n)) : Set (HomVec n) :=
  ⋂ p ∈ vanish Y, {z | eval z p = 0}

lemma closed_affine (Y : Set (HSpace n)) : IsClosed (affine Y) :=
  isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

lemma affine_of_cone (hz : z ∈ coneOf Y) : z ∈ affine Y :=
  mem_iInter₂.mpr fun _ h => vanish_iff.mp h z hz

lemma cone_of_affine (alg : ProjAlg n Y) (nz : z ≠ 0) (hz : z ∈ affine Y) :
    z ∈ coneOf Y := by
  obtain ⟨F,hf,eq⟩ := alg
  refine ⟨nz,(eq _).mpr ⟨z,nz,rfl,?_⟩⟩
  intro p hp
  apply mem_iInter₂.mp hz p
  apply vanish_iff.mpr
  intro w hw
  obtain ⟨v,hv,e,zero⟩ := (eq _).mp hw.2
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 hv e.symm
  obtain ⟨d,hd⟩ := hf p hp
  rw [Facts.eval_smul hd,zero _ hp,mul_zero]

lemma rows_continuous (T : MatrixRows n m) :
    Continuous (fun z : HomVec n => rows T z) := by
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma projection_bound (alg : ProjAlg n Y) (a : Avoids Y T) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ coneOf Y, ‖z‖ ≤ M * ‖rows T z‖ := by
  let S := Metric.sphere (0 : HomVec n) 1 ∩ affine Y
  have cp : IsCompact S := (isCompact_sphere _ _).inter_right (closed_affine _)
  have nz (w) (hw : w ∈ S) : ‖rows T w‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply a w
    exact cone_of_affine alg (fun h => by simpa [h] using Metric.mem_sphere.mp hw.1) hw.2
  have co : ContinuousOn (fun w => ‖rows T w‖⁻¹) S :=
    (rows_continuous T).norm.continuousOn.inv₀ nz
  obtain ⟨K,hk⟩ := cp.exists_bound_of_continuousOn co
  refine ⟨max K 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  intro z hz
  let c : ℂ := (‖z‖ : ℂ)⁻¹
  have cn : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz.1))
  have hc : ‖c‖ = ‖z‖⁻¹ := by simp [c]
  have h : c • z ∈ S := by
    refine ⟨Metric.mem_sphere.mpr ?_,affine_of_cone (cone_scale hz cn)⟩
    rw [dist_zero_right,norm_smul,hc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
  have le := (hk _ h).trans (le_max_left K 1)
  rw [rows_smul,norm_smul,hc,mul_inv_rev,inv_inv,Real.norm_of_nonneg
    (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),mul_comm,← div_eq_mul_inv] at le
  exact (div_le_iff₀ (norm_pos_iff.mpr (a _ hz))).mp le

def Inverse.frac (I : Inverse Y T) (w : HomVec m) (i : Fin (n+1)) : ℂ :=
  eval w (I.p i) / eval w I.q

lemma Inverse.frac_eq (I : Inverse Y T) (hz : z ∈ coneOf Y)
    (ne : eval (rows T z) I.q ≠ 0) : I.frac (rows T z) = z := by
  funext i
  exact (div_eq_iff ne).mpr (I.eq z hz i).symm

lemma Inverse.frac_bound (I : Inverse Y T) (alg : ProjAlg n Y) :
    ∃ M : ℝ, 0 < M ∧ ∀ w ∈ coneOf (target Y T), ∀ i, ‖I.frac w i‖ ≤ M * ‖w‖ := by
  obtain ⟨M,hM,bd⟩ := projection_bound alg I.avoids
  refine ⟨M,hM,?_⟩
  intro w hw i
  by_cases ne : eval w I.q = 0
  · simp only [frac,ne,div_zero,norm_zero]
    exact mul_nonneg hM.le (norm_nonneg _)
  obtain ⟨z,hz,rfl⟩ := target_cone I.avoids hw
  rw [I.frac_eq hz ne]
  exact (norm_le_pi_norm z i).trans (bd z hz)
end SmallHodge.Descent.Projection

-- ProjectionReduction
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {p : ConePoly (k+1)}

theorem alg_locus (hom : p.IsHomogeneous p.totalDegree) : ProjAlg (k+1) (locus p) := by
  refine ⟨{p},?_,?_⟩
  · rintro q (rfl : q = p)
    exact ⟨_,hom⟩
  intro x
  simp [locus]

abbrev rootObj (p : ConePoly (k+1)) (hp : Standard p) : Obj :=
  ⟨k+1,locus p,alg_locus hp.2.1⟩
end SmallHodge.Descent.Projection

-- BranchRoot
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

def front (t : ℂ) (z : HomVec k) : HomVec (k+1) := Fin.cons t z

lemma front_tails (t : ℂ) (z : HomVec k) : rows (tails k) (front t z) = z := by
  rw [rows_tails]
  exact funext fun j => Fin.cons_succ _ _ j

lemma front_ne (t : ℂ) {z : HomVec k} (nz : z ≠ 0) : front t z ≠ 0 := by
  intro eq
  apply nz
  funext j
  simpa [front] using congrFun eq j.succ

lemma front_scale (t c : ℂ) (z : HomVec k) :
    front (c*t) (c • z) = c • front t z := by
  funext i
  cases i using Fin.cases <;> simp [front]

def specialized (p : ConePoly (k+1)) (z : HomVec k) :=
  (splitVar k p).map (eval z)

lemma front_eval (t : ℂ) (z : HomVec k) (p : ConePoly (k+1)) :
    eval (front t z) p = (specialized p z).eval t := by
  rw [← split_eval,specialized,Polynomial.eval_map]
  simp [front]

lemma degree_ne (hp : Standard p) : (splitVar k p).degree ≠ 0 := by
  intro e
  have h := Polynomial.eq_one_of_monic_natDegree_zero hp.2.2
    (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr e.le)
  have eq : p = 1 := (splitVar k).injective (h.trans (map_one _).symm)
  exact hp.1.not_isUnit (eq ▸ isUnit_one)

lemma front_root (hp : Standard p) (z : HomVec k) :
    ∃ t, eval (front t z) p = 0 := by
  have d : (specialized p z).degree ≠ 0 := by
    rw [specialized,hp.2.2.degree_map]
    exact degree_ne hp
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ d
  exact ⟨t,by rw [front_eval]; exact ht⟩

def rootsOver (p : ConePoly (k+1)) (y : HSpace k) : Set (HSpace (k+1)) :=
  {q | ∃ (z : HomVec k) (t : ℂ), z ≠ 0 ∧ projPt z = y ∧
    eval (front t z) p = 0 ∧ projPt (front t z) = q}

lemma root_subset (p : ConePoly (k+1)) (y : HSpace k) :
    rootsOver p y ⊆ locus p := by
  rintro q ⟨z,t,nz,_,eq,rfl⟩
  exact ⟨_,front_ne t nz,rfl,eq⟩

lemma roots_fixed (hp : Standard p) {z : HomVec k} (nz : z ≠ 0) {q} :
    q ∈ rootsOver p (projPt z) ↔ ∃ t, eval (front t z) p = 0 ∧ projPt (front t z) = q := by
  constructor
  · rintro ⟨w,t,nw,eq,root,rfl⟩
    obtain ⟨c,nc,h⟩ := Facts.exists_smul_of_projPt_eq nz nw eq.symm
    refine ⟨c*t,?_,?_⟩
    · rw [h,front_scale,Facts.eval_smul hp.2.1,root,mul_zero]
    rw [h,front_scale,projPt_smul _ nc]
  rintro ⟨t,ht,eq⟩
  exact ⟨z,t,nz,rfl,ht,eq⟩
end SmallHodge.Branch

-- NormalRows
namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
open Matrix

def action (T : MatrixRows n d) : HomVec n →L[ℂ] HomVec d :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin T)

lemma linear_small (F : MatrixRows d n) (inj : Function.Injective (action F)) :
    SmallSupport n d (target (Branch.ambient d).S F) := by
  have a : Avoids (Branch.ambient d).S F :=
    fun u hu eq => hu.1 (inj (eq.trans (map_zero _).symm))
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective (action F).toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨target_alg (Branch.ambient d).alg a,LinearMap.toMatrix' L,?_⟩
  intro z hz mem
  obtain ⟨u,hu,rfl⟩ := target_cone a (show z ∈ coneOf _ from ⟨hz,mem⟩)
  have eq : L (rows F u) = u := DFunLike.congr_fun hL u
  change ∃ i, (LinearMap.toMatrix' L *ᵥ rows F u) i ≠ 0
  rw [LinearMap.toMatrix'_mulVec,eq]
  exact Function.ne_iff.mp hu.1

def tangent (P : LiftChart Y d) (x : HChartSpace d) :=
  augmented (P.g x) (fderiv ℂ P.g x)

def transverseAt (T : MatrixRows n d) (P : LiftChart Y d) (x : HChartSpace d) :=
  Function.Injective ((action T).comp (tangent P x))

lemma choose_rows (sm : SmallSupport n d Y) (P : LiftChart Y d) (hx : x ∈ P.U) :
    ∃ T : MatrixRows n d, Avoids Y T ∧ transverseAt T P x := by
  let F : MatrixRows d n := frame P.g x
  have inj : Function.Injective (action F) := frame_inj P hx
  obtain ⟨_,T,hT⟩ := small_union sm (linear_small F inj)
  have a : Avoids (Y ∪ target (Branch.ambient d).S F) T :=
    fun z hz => Function.ne_iff.mpr (hT z hz.1 hz.2)
  refine ⟨T,fun _ h => a _ ⟨h.1,Or.inl h.2⟩,?_⟩
  apply (LinearMap.ker_eq_bot (f := ((action T).comp (tangent P x)).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u h
  by_contra ne
  have nt : tangent P x u ≠ 0 := by
    have it : Function.Injective (tangent P x) := augmented_injective (P.lift.2.2 _ hx).1
      (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)) (P.inj _ hx)
    exact fun e => ne (it (e.trans (map_zero _).symm))
  let y : HomVec d := Fin.cons u.1 u.2
  have ey : rows F y = tangent P x u := by
    change frame P.g x *ᵥ y = _
    rw [frame_mul]
    simp only [y,Fin.cons_zero,Fin.cons_succ,tangent,augmented_apply]
  have ny : y ≠ 0 := fun e => nt (ey.symm.trans
    ((congrArg (action F) e).trans (map_zero _)))
  exact a (tangent P x u) ⟨nt,Or.inr ⟨y,⟨ny,_,ny,rfl⟩,congrArg projPt ey⟩⟩ h

lemma transverseAt.surj {P : LiftChart Y d} (h : transverseAt T P x) :
    Function.Surjective ((action T).comp (tangent P x)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((action T).comp (tangent P x)).toLinearMap) ?_).mp h
  simp [Module.finrank_prod,Module.finrank_pi,HChartSpace,HomVec,add_comm]
end SmallHodge.Normal

-- NormalCone
namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)

def radial (w : ℂ × HChartSpace d) : HomVec n := w.1 • P.g w.2

lemma radial_base (x : HChartSpace d) : radial P (1,x) = P.g x := one_smul _ _

lemma radial_der (hx : x ∈ P.U) : HasFDerivAt (radial P) (tangent P x) (1,x) := by
  have df := (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)).hasFDerivAt
  have a := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace d)).hasFDerivAt (x := ((1 : ℂ),x))
  have b := (ContinuousLinearMap.snd ℂ ℂ (HChartSpace d)).hasFDerivAt (x := ((1 : ℂ),x))
  have h := a.smul (df.comp ((1 : ℂ),x) b)
  have e : tangent P x = (((1 : ℂ) • ((fderiv ℂ P.g x).comp (ContinuousLinearMap.snd ℂ ℂ _))) + (ContinuousLinearMap.fst ℂ ℂ (HChartSpace d)).smulRight (P.g x)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [tangent,augmented_apply,add_comm]
  rw [e]
  exact h

lemma radial_inverse (hx : x ∈ P.U) (tr : transverseAt T P x) :
    ∃ f : HomVec d → HomVec n, ∀ᶠ w in 𝓝 ((1 : ℂ),x),
      f (rows T (radial P w)) = radial P w := by
  let L := (action T).comp (tangent P x)
  let e := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr tr) (LinearMap.range_eq_top.mpr tr.surj)
  have sm : ContDiffAt ℂ 1 (radial P) ((1 : ℂ),x) :=
    contDiffAt_fst.smul ((complex_c1 P.lift.1 P.lift.2.1 hx).comp _ contDiffAt_snd)
  obtain ⟨f,_,_,_,h⟩ := inverse_patch (e := e) ((action T).contDiff.contDiffAt.comp _ sm)
    ((action T).hasFDerivAt.comp _ (radial_der P hx))
  exact ⟨radial P ∘ f,h.mono fun _ eq => congrArg (radial P) eq⟩

def parameters (i : Fin (n+1)) (w : HomVec n) : ℂ × HChartSpace d :=
  (w i / P.g (P.h (projPt w)) i,P.h (projPt w))

lemma param_at (hx : x ∈ P.U) {i} (hi : P.g x i ≠ 0) :
    Tendsto (parameters P i) (𝓝[coneOf Y] (P.g x)) (𝓝 ((1 : ℂ),x)) ∧
    ∀ᶠ w in 𝓝[coneOf Y] (P.g x), radial P (parameters P i w) = w := by
  let F := 𝓝[coneOf Y] (P.g x)
  have mem := P.image.subset (mem_image_of_mem _ hx)
  have lim : Tendsto projPt F (𝓝 (projPt (P.g x))) :=
    (proj_smooth (P.lift.2.2 _ hx).1).continuousAt.continuousWithinAt
  have ev : ∀ᶠ w in F, projPt w ∈ Y ∩ P.V := by
    filter_upwards [self_mem_nhdsWithin,lim.eventually (P.op.eventually_mem mem.2)] with w hw hv
    exact ⟨hw.2,hv⟩
  have cu : Tendsto (P.h ∘ projPt) F (𝓝 x) := by
    have h := (P.cont _ mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,ev⟩)
    rwa [P.ret _ hx] at h
  have cg := (P.lift.2.1.continuousOn.continuousAt (P.lift.1.mem_nhds hx)).tendsto.comp cu
  have ci := ((continuous_apply i).tendsto (P.g x)).comp cg
  constructor
  · have num : Tendsto (fun w : HomVec n => w i) F (𝓝 (P.g x i)) :=
      (continuous_apply i).continuousWithinAt
    have fr := num.div ci hi
    rw [div_self hi] at fr
    exact fr.prodMk_nhds cu
  filter_upwards [ev,self_mem_nhdsWithin,ci.eventually_ne hi] with w hw hy nw
  obtain ⟨hu,eq⟩ := P.coordinate hw
  obtain ⟨c,_,e⟩ := Facts.exists_smul_of_projPt_eq hy.1 (P.lift.2.2 _ hu).1 eq.symm
  have l : w i / P.g (P.h (projPt w)) i = c :=
    (div_eq_iff nw).mpr (congrFun e i)
  rw [radial,parameters]
  exact (congrArg (· • P.g (P.h (projPt w))) l).trans e.symm

lemma local_linear (hx : x ∈ P.U) (tr : transverseAt T P x) :
    ∃ f : HomVec d → HomVec n, ∀ᶠ z in 𝓝[coneOf Y] (P.g x), f (rows T z) = z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (P.lift.2.2 _ hx).1
  obtain ⟨lim,eq⟩ := param_at P hx (i := i) hi
  obtain ⟨f,hf⟩ := radial_inverse P hx tr
  refine ⟨f,?_⟩
  filter_upwards [lim.eventually hf,eq] with w hw ew
  rwa [ew] at hw
end SmallHodge.Normal

-- AJGeneric
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

def discriminant (p : ConePoly (k+1)) : ConePoly k :=
  (splitVar k p).resultant (splitVar k p).derivative

def Good (p : ConePoly (k+1)) : Prop :=
  p.IsHomogeneous p.totalDegree ∧ (splitVar k p).Monic ∧ discriminant p ≠ 0

lemma resultant_map {K : Type} [Field K] [CharZero K] (f : ConePoly k →+* K)
    (h : (splitVar k p).Monic) :
    f (discriminant p) = ((splitVar k p).map f).resultant ((splitVar k p).map f).derivative := by
  rw [discriminant,← Polynomial.resultant_map_map,
    Polynomial.natDegree_derivative,Polynomial.natDegree_derivative,h.natDegree_map,
    Polynomial.derivative_map]

lemma good (hp : Standard p) : Good p := by
  let K := FractionRing (ConePoly k)
  let f := algebraMap (ConePoly k) K
  have irr : Irreducible (splitVar k p) := hp.1.irreducible.map (splitVar k)
  have ir : Irreducible ((splitVar k p).map f) :=
    (hp.2.2.irreducible_iff_irreducible_map_fraction_map (K := K)).mp irr
  have u := (Polynomial.isUnit_resultant_iff_isCoprime (hp.2.2.map f)).mpr ir.separable
  refine ⟨hp.2.1,hp.2.2,?_⟩
  intro e
  exact u.ne_zero (by rw [← resultant_map f hp.2.2,e,map_zero])

lemma Good.separable (hp : Good p) (z : HomVec k) :
    (specialized p z).Separable ↔ eval z (discriminant p) ≠ 0 := by
  rw [resultant_map _ hp.2.1,← isUnit_iff_ne_zero,
    Polynomial.isUnit_resultant_iff_isCoprime (hp.2.1.map _)]
  rfl

lemma Good.monic (hp : Good p) (z : HomVec k) : (specialized p z).Monic := hp.2.1.map _

lemma Good.degree (hp : Good p) (z : HomVec k) :
    (specialized p z).natDegree = (splitVar k p).natDegree :=
  hp.2.1.natDegree_map _
end SmallHodge.Splitting

-- AJScale
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

lemma same_monic {f g : Polynomial ℂ} (mf : f.Monic) (mg : g.Monic) {a b : ℂ}
    (ne : a ≠ 0) (eq : Polynomial.C a * f = Polynomial.C b * g) : a = b ∧ f = g := by
  have h : a = b := by
    have e := congrArg Polynomial.leadingCoeff eq
    simpa only [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,
      mf.leadingCoeff,mg.leadingCoeff,mul_one] using e
  exact ⟨h,mul_left_cancel₀ (Polynomial.C_ne_zero.mpr ne) (h.symm ▸ eq)⟩

lemma Good.scale (hp : Good p) (z : HomVec k) {c : ℂ} (hc : c ≠ 0) :
    c ^ (splitVar k p).natDegree = c ^ p.totalDegree ∧
    specialized p (c • z) = (specialized p z).scaleRoots c := by
  have h : ((specialized p z).scaleRoots c).Monic := by
    rw [Polynomial.Monic,Polynomial.leadingCoeff_scaleRoots,(hp.monic z).leadingCoeff]
  apply same_monic (hp.monic _) h (pow_ne_zero _ hc)
  apply Polynomial.funext
  intro u
  obtain ⟨t,rfl⟩ : ∃ t : ℂ, u = c*t := ⟨u/c,(mul_div_cancel₀ u hc).symm⟩
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,
    Polynomial.scaleRoots_eval_mul,hp.degree,← front_eval,← front_eval,front_scale,
    Facts.eval_smul hp.1]
  ring

lemma Good.degree_eq (hp : Good p) : (splitVar k p).natDegree = p.totalDegree := by
  have e : (Polynomial.X : Polynomial ℂ) ^ (splitVar k p).natDegree =
      Polynomial.X ^ p.totalDegree := by
    apply punctured_eq
    intro c nc
    rw [Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_X]
    exact (hp.scale 0 nc).1
  simpa using congrArg Polynomial.natDegree e

lemma derivative_scaled (f : Polynomial ℂ) (c : ℂ) :
    (f.scaleRoots c).derivative = f.derivative.scaleRoots c := by
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_derivative,Polynomial.coeff_scaleRoots,Polynomial.coeff_scaleRoots,
    Polynomial.coeff_derivative,Polynomial.natDegree_derivative,
    show f.natDegree - (i+1) = f.natDegree - 1 - i by omega]
  ring
end SmallHodge.Splitting

-- AJDiscriminant
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

lemma homogeneous_eval {q : ConePoly k} {j : ℕ}
    (h : ∀ (z : HomVec k) (c : ℂ), c ≠ 0 → eval (c • z) q = c^j * eval z q) :
    q.IsHomogeneous j := by
  have eq : homogeneousComponent j q = q := by
    apply MvPolynomial.funext
    intro z
    have line_eq : SmallHodge.Descent.Projection.line z q = Polynomial.monomial j (eval z q) := by
      apply punctured_eq
      intro c nc
      rw [line_eval,h z c nc,Polynomial.eval_monomial,mul_comm]
    rw [← line_coeff,line_eq,Polynomial.coeff_monomial,if_pos rfl]
  exact eq ▸ homogeneousComponent_isHomogeneous j q

lemma Good.result (hp : Good p) (z : HomVec k) :
    eval z (discriminant p) =
    (specialized p z).resultant (specialized p z).derivative :=
  resultant_map _ hp.2.1

lemma Good.discriminant_hom (hp : Good p) :
    (discriminant p).IsHomogeneous (p.totalDegree * (p.totalDegree - 1)) := by
  apply homogeneous_eval
  intro z c nc
  rw [hp.result,hp.result,(hp.scale z nc).2,derivative_scaled,Polynomial.resultant_scaleRoots,
    Polynomial.natDegree_derivative,hp.degree,hp.degree_eq]

lemma Good.simple (hp : Good p) {z : HomVec k} (ne : eval z (discriminant p) ≠ 0)
    {t : ℂ} (root : eval (front t z) p = 0) :
    (specialized p z).derivative.eval t ≠ 0 := by
  rw [front_eval] at root
  exact ((hp.separable z).mpr ne).eval₂_derivative_ne_zero (RingHom.id ℂ) root
end SmallHodge.Splitting

-- AJCompact
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
open scoped NNReal

lemma Good.bound_cont (hp : Good p) :
    Continuous (fun z : HomVec k => (specialized p z).cauchyBound) := by
  simp only [Polynomial.cauchyBound,hp.degree,fun x => (hp.monic x).leadingCoeff,
    nnnorm_one,div_one]
  simp only [specialized,Polynomial.coeff_map]
  apply Continuous.add _ continuous_const
  exact Continuous.finset_sup_apply (f := fun i z => ‖eval z ((splitVar k p).coeff i)‖₊)
    (fun i _ => (MvPolynomial.continuous_eval _).nnnorm)

lemma Good.bound (hp : Good p) (cp : IsCompact K) :
    ∃ M : ℝ, ∀ z ∈ K, ∀ t, eval (front t z) p = 0 → ‖t‖ ≤ M := by
  obtain ⟨M,hM⟩ := cp.exists_bound_of_continuousOn
    (NNReal.continuous_coe.comp hp.bound_cont).continuousOn
  refine ⟨M,?_⟩
  intro z hz t ht
  rw [front_eval] at ht
  have h : ‖t‖₊ < (specialized p z).cauchyBound :=
    Polynomial.IsRoot.norm_lt_cauchyBound (hp.monic z).ne_zero ht
  exact (show ‖t‖ < ((specialized p z).cauchyBound : ℝ) from h).le.trans
    ((le_abs_self _).trans (hM z hz))

def equation (p : ConePoly (k+1)) (v : HomVec k × ℂ) : ℂ := eval (front v.2 v.1) p

lemma equation_smooth (p : ConePoly (k+1)) (v : HomVec k × ℂ) :
    ContDiffAt ℂ 1 (equation p) v := by
  unfold equation
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact contDiffAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    apply hp.mul
    cases i using Fin.cases <;> simp only [front,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

def variety (p : ConePoly (k+1)) (K : Set (HomVec k)) :=
  {w : HomVec k × ℂ | w.1 ∈ K ∧ equation p w = 0}

theorem Good.compact (hp : Good p) (cp : IsCompact K) : IsCompact (variety p K) := by
  obtain ⟨M,bd⟩ := hp.bound cp
  have co : Continuous (equation p) := continuous_iff_continuousAt.mpr
    (fun v => (equation_smooth p v).continuousAt)
  refine (cp.prod (isCompact_closedBall (0 : ℂ) M)).of_isClosed_subset
    ((cp.isClosed.preimage continuous_fst).inter (isClosed_eq co continuous_const)) ?_
  exact fun w hw => ⟨hw.1,mem_closedBall.mpr (by rw [dist_zero_right]; exact bd _ hw.1 _ hw.2)⟩
end SmallHodge.Splitting

-- AJImplicit
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}

lemma inv_scalar (L : ℂ →L[ℂ] ℂ) (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ h),ContinuousLinearMap.ext_ring ?_⟩
  exact mul_one _

lemma vertical (p : ConePoly (k+1)) (z : HomVec k) (t : ℂ) :
    fderiv ℂ (equation p) (z,t) (0,1) = (specialized p z).derivative.eval t := by
  have d := (equation_smooth p (z,t)).differentiableAt one_ne_zero
  have a := d.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))
  have b : HasDerivAt (equation p ∘ (fun u : ℂ => (z,u)))
      ((specialized p z).derivative.eval t) t := by
    simpa only [Function.comp_def,equation,front_eval] using (specialized p z).hasDerivAt t
  exact a.unique b

lemma Good.section_at (hp : Good p) (ne : eval z (discriminant p) ≠ 0)
    (root : equation p (z,t) = 0) :
    ∃ h : HomVec k → ℂ, h z = t ∧ DifferentiableAt ℂ h z ∧
      (∀ᶠ y in 𝓝 z, equation p (y,h y) = 0) ∧
      ∀ᶠ v in 𝓝 (z,t), equation p v = 0 → h v.1 = v.2 := by
  have df := (equation_smooth p (z,t)).hasStrictFDerivAt one_ne_zero
  have inv : (fderiv ℂ (equation p) (z,t) ∘L
      ContinuousLinearMap.inr ℂ (HomVec k) ℂ).IsInvertible := by
    apply inv_scalar
    change fderiv ℂ (equation p) (z,t) (0,1) ≠ 0
    rw [vertical]
    exact hp.simple ne root
  have e := df.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv
  exact ⟨df.implicitFunctionOfProdDomain inv,e.self_of_nhds.mp rfl,
    (df.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).differentiableAt,
    (df.eventually_apply_implicitFunctionOfProdDomain inv).mono (fun _ h => h.trans root),
    e.mono (fun _ h eq => h.mp (eq.trans root.symm))⟩
end SmallHodge.Splitting

-- AJCovering
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}

lemma local_of_nhds {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {V : Set X} (co : Continuous f) (op : IsOpen V)
    (near : ∀ x ∈ V, 𝓝 (f x) ≤ (𝓝 x).map f)
    (uniq : ∀ x ∈ V, ∃ W ∈ 𝓝 x, InjOn f W) : IsLocalHomeomorphOn f V := by
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro x hx
  obtain ⟨W,hw,inj⟩ := uniq x hx
  obtain ⟨U,sub,ou,xu⟩ := mem_nhds_iff.mp (inter_mem hw (op.mem_nhds hx))
  refine ⟨U,ou.mem_nhds xu,Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨co.comp continuous_subtype_val,fun x y h =>
      Subtype.ext (inj (sub x.property).1 (sub y.property).1 h),?_⟩⟩
  apply IsOpenMap.of_nhds_le
  intro y
  change 𝓝 (f y.val) ≤ (𝓝 y).map (f ∘ (Subtype.val : U → X))
  rw [← Filter.map_map,map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr (ou.mem_nhds y.property)]
  exact near _ (sub y.property).2

def regular (p : ConePoly (k+1)) (K : Set (HomVec k)) :=
  {z ∈ interior K | eval z (discriminant p) ≠ 0}

def project (p : ConePoly (k+1)) (K : Set (HomVec k)) (v : variety p K) : HomVec k := v.val.1

lemma project_cont (p : ConePoly (k+1)) (K : Set (HomVec k)) : Continuous (project p K) :=
  continuous_fst.comp continuous_subtype_val

theorem Good.covering (hp : Good p) (cp : IsCompact K) :
    IsCoveringMapOn (project p K) (regular p K) := by
  let _ : CompactSpace (variety p K) := isCompact_iff_compactSpace.mp (hp.compact cp)
  apply IsCoveringMapOn.of_isLocalHomeomorphOn (project_cont _ _)
  have op : IsOpen (regular p K) := isOpen_interior.inter
    (isOpen_ne_fun (MvPolynomial.continuous_eval (discriminant p)) continuous_const)
  apply local_of_nhds (project_cont _ _) (op.preimage (project_cont _ _))
  · intro x hx
    obtain ⟨h,base,d,root,_⟩ := hp.section_at (z := x.val.1) (t := x.val.2) hx.2 x.property.2
    have lim : Tendsto (fun z => (z,h z)) (𝓝 x.val.1) (𝓝 x.val) :=
      tendsto_id.prodMk_nhds (show Tendsto h (𝓝 x.val.1) (𝓝 x.val.2) by
        rw [← base]; exact d.continuousAt)
    apply Filter.le_map_iff.mpr
    intro S hs
    obtain ⟨W,hw,sub⟩ := (mem_nhds_subtype _ _ _).mp hs
    filter_upwards [lim hw,root,mem_interior_iff_mem_nhds.mp hx.1] with y hy ey yi
    exact ⟨⟨(y,h y),yi,ey⟩,sub hy,rfl⟩
  intro x hx
  obtain ⟨h,_,_,_,uniq⟩ := hp.section_at (z := x.val.1) (t := x.val.2) hx.2 x.property.2
  have ev : ∀ᶠ v : variety p K in 𝓝 x, h (project p K v) = v.val.2 :=
    (continuous_subtype_val.tendsto x).eventually uniq |>.mono fun v hv => hv v.property.2
  exact ⟨_,ev,fun u hu v hv e => Subtype.ext (Prod.ext e
    ((Eq.symm hu).trans ((congrArg h e).trans hv)))⟩
end SmallHodge.Splitting

-- AJLift
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {g : HChartSpace d → HomVec k} {f h : HChartSpace d → ℂ}

def Solution (p : ConePoly (k+1)) (U : Set (HChartSpace d))
    (g : HChartSpace d → HomVec k) (f : HChartSpace d → ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ ∀ y ∈ U, equation p (g y,f y) = 0

lemma Good.local_agree (hp : Good p) (op : IsOpen U) (dg : DifferentiableOn ℂ g U)
    (hx : x ∈ U) (ne : eval (g x) (discriminant p) ≠ 0) (cf : ContinuousOn f U)
    (rf : ∀ y ∈ U, equation p (g y,f y) = 0) :
    ∃ φ : HomVec k → ℂ, DifferentiableAt ℂ φ (g x) ∧ (φ ∘ g) =ᶠ[𝓝 x] f ∧
    ∀ h : HChartSpace d → ℂ, ContinuousOn h U → (∀ y ∈ U, equation p (g y,h y) = 0) →
      h x = f x → (φ ∘ g) =ᶠ[𝓝 x] h := by
  obtain ⟨φ,_,diff,_,e⟩ := hp.section_at ne (rf x hx)
  have same (h : HChartSpace d → ℂ) (co : ContinuousOn h U)
      (rh : ∀ y ∈ U, equation p (g y,h y) = 0) (eq : h x = f x) : (φ ∘ g) =ᶠ[𝓝 x] h := by
    have lim : Tendsto (fun y => (g y,h y)) (𝓝 x) (𝓝 (g x,f x)) := by
      rw [← eq]
      exact ((dg.continuousOn.continuousAt (op.mem_nhds hx)).prodMk_nhds
        (co.continuousAt (op.mem_nhds hx)))
    filter_upwards [lim.eventually e,op.eventually_mem hx] with y hy hu
    exact hy (rh y hu)
  exact ⟨φ,diff,same f cf rf rfl,same⟩

lemma Good.unique (hp : Good p) (op : IsOpen U) (cv : Convex ℝ U)
    (dg : DifferentiableOn ℂ g U) (hx : x ∈ U)
    (ne : eval (g x) (discriminant p) ≠ 0) (sf : Solution p U g f)
    (sh : Solution p U g h) (e : h x = f x) :
    EqOn h f U := by
  obtain ⟨_,_,ef,all⟩ := hp.local_agree op dg hx ne sf.1.continuousOn sf.2
  have eh := all h sh.1.continuousOn sh.2 e
  have zero : (h - f) =ᶠ[𝓝 x] 0 := (eh.symm.trans ef).mono fun _ eq => sub_eq_zero.mpr eq
  exact fun _ hy => sub_eq_zero.mp (line_identity op cv (sh.1.sub sf.1) hx zero hy)

lemma Good.continue_root (hp : Good p) (cp : IsCompact K) (op : IsOpen U) (cv : Convex ℝ U)
    (dg : DifferentiableOn ℂ g U) (into : MapsTo g U (regular p K))
    (hx : x ∈ U) (root : equation p (g x,t) = 0) :
    ∃ f, Solution p U g f ∧ f x = t := by
  classical
  let _ : LocallyPathConnectedSpace U := op.locallyPathConnectedSpace
  let _ : ContractibleSpace U := cv.contractibleSpace ⟨x,hx⟩
  let f : C(↥U,HomVec k) := ⟨fun y => g y.val,continuousOn_iff_continuous_domRestrict.mp dg.continuousOn⟩
  let v : variety p K := ⟨(g x,t),interior_subset (into hx).1,root⟩
  obtain ⟨F,⟨start,proj⟩,_⟩ := (hp.covering cp).existsUnique_continuousMap_lifts f
    (a₀ := ⟨x,hx⟩) (e₀ := v) rfl (fun y => into y.property)
  let h := fun y => if hy : y ∈ U then (F ⟨y,hy⟩).val.2 else 0
  have ch : ContinuousOn h U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have eq : U.domRestrict h = fun y : U => (F y).val.2 := by
      funext y
      exact dif_pos y.property
    rw [eq]
    exact (continuous_subtype_val.comp F.continuous).snd
  have rh : ∀ y ∈ U, equation p (g y,h y) = 0 := by
    intro y hy
    have e : (F ⟨y,hy⟩).val.1 = g y := congrFun proj ⟨y,hy⟩
    rw [← e,show h y = (F ⟨y,hy⟩).val.2 from dif_pos hy]
    exact (F ⟨y,hy⟩).property.2
  refine ⟨h,⟨?_,rh⟩,by rw [show h x = (F ⟨x,hx⟩).val.2 from dif_pos hx,start]⟩
  intro y hy
  obtain ⟨φ,df,e,_⟩ := hp.local_agree op dg hy (into hy).2 ch rh
  exact ((df.comp y (dg.differentiableAt (op.mem_nhds hy))).congr_of_eventuallyEq e.symm).differentiableWithinAt
end SmallHodge.Splitting

-- AJEnum
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}

lemma Good.card (hp : Good p) (ne : eval z (discriminant p) ≠ 0) :
    (specialized p z).roots.toFinset.card = p.totalDegree := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots ((hp.separable z).mpr ne)),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,hp.degree,hp.degree_eq]

lemma Good.enumerate (hp : Good p) (ne : eval z (discriminant p) ≠ 0) :
    ∃ u : Fin p.totalDegree → ℂ, Function.Injective u ∧
      ∀ i, equation p (z,u i) = 0 := by
  let e := (Finset.equivFinOfCardEq (hp.card ne)).symm
  refine ⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h),?_⟩
  intro i
  have q := (Polynomial.mem_roots (hp.monic z).ne_zero).mp
    (Multiset.mem_toFinset.mp (e i).property)
  rw [equation,front_eval]
  exact q

lemma Good.factor (hp : Good p) (ne : eval z (discriminant p) ≠ 0)
    {u : Fin p.totalDegree → ℂ} (inj : Function.Injective u)
    (roots : ∀ i, equation p (z,u i) = 0) (t : ℂ) :
    equation p (z,t) = ∏ i, (t - u i) := by
  let S := (specialized p z).roots.toFinset
  have hit (i) : u i ∈ S := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (hp.monic z).ne_zero).mpr
    simpa only [equation,front_eval,Polynomial.IsRoot] using roots i
  let e : Fin p.totalDegree ≃ ↥S := Equiv.ofBijective (fun i => ⟨u i,hit i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => inj (congrArg Subtype.val h),by rw [Fintype.card_fin,Fintype.card_coe]; exact (hp.card ne).symm⟩)
  have eq : S.val = (specialized p z).roots :=
    (Multiset.toFinset_val _).trans
      (Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots ((hp.separable z).mpr ne)))
  rw [equation,front_eval,(IsAlgClosed.splits _).eval_eq_prod_roots,
    (hp.monic z).leadingCoeff,one_mul,← eq,← Finset.prod_eq_multiset_prod,
    ← Finset.prod_attach]
  exact (Fintype.prod_equiv e _ (fun j => t - j.val) (fun i => rfl)).symm
variable {g : HChartSpace d → HomVec k}

structure Enumeration (p : ConePoly (k+1)) (U : Set (HChartSpace d))
    (g : HChartSpace d → HomVec k) where
  h : Fin p.totalDegree → HChartSpace d → ℂ
  solution : ∀ i, Solution p U g (h i)
  inj : ∀ x ∈ U, Function.Injective (fun i => h i x)
  factor : ∀ x ∈ U, ∀ t, equation p (g x,t) = ∏ i, (t - h i x)

theorem Good.enumeration (hp : Good p) (cp : IsCompact K) (op : IsOpen U) (cv : Convex ℝ U)
    (dg : DifferentiableOn ℂ g U) (into : MapsTo g U (regular p K)) (hx : x ∈ U) :
    Nonempty (Enumeration p U g) := by
  obtain ⟨u,iu,roots⟩ := hp.enumerate (into hx).2
  choose h sol init using fun i => hp.continue_root cp op cv dg into hx (roots i)
  have inj (y) (hy : y ∈ U) : Function.Injective (fun i => h i y) := by
    intro i j eq
    exact iu ((init i).symm.trans ((hp.unique op cv dg hy (into hy).2 (sol j)
      (sol i) eq hx).trans (init j)))
  exact ⟨h,sol,inj,fun y hy => hp.factor (into hy).2 (inj y hy) (fun i => (sol i).2 _ hy)⟩
end SmallHodge.Splitting

-- AJPermutation
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {g : HChartSpace d → HomVec k} {T : HChartSpace d → HChartSpace d}

lemma permutation {j : ℕ} {f h : Fin j → ℂ} (hf : Function.Injective f)
    (hit : ∀ i, ∃ l, h l = f i) : ∃ σ : Equiv.Perm (Fin j), ∀ i, f i = h (σ i) := by
  choose s hs using hit
  have inj : Function.Injective s :=
    fun i j e => hf ((hs i).symm.trans ((congrArg h e).trans (hs j)))
  exact ⟨Equiv.ofBijective s ⟨inj,Finite.surjective_of_injective inj⟩,fun i => (hs i).symm⟩

lemma roots_of_product {j : ℕ} {f : ℂ → ℂ} {h : Fin j → ℂ}
    (factor : ∀ t, f t = ∏ i, (t - h i)) (t : ℂ) :
    f t = 0 ↔ ∃ i, h i = t := by
  rw [factor,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,sub_eq_zero,eq_comm]
variable (E : Enumeration p U g)

lemma Enumeration.permutes (hp : Good p) (op : IsOpen U) (cv : Convex ℝ U)
    (dg : DifferentiableOn ℂ g U) (hx : x ∈ U) (ne : eval (g x) (discriminant p) ≠ 0)
    (dt : DifferentiableOn ℂ T U) (into : MapsTo T U U) (inv : ∀ y ∈ U, g (T y) = g y) :
    ∃ σ : Equiv.Perm (Fin p.totalDegree), ∀ i, ∀ y ∈ U, E.h i (T y) = E.h (σ i) y := by
  have root (i : Fin p.totalDegree) : Solution p U g (E.h i ∘ T) := by
    refine ⟨(E.solution i).1.comp dt into,?_⟩
    intro y hy
    rw [← inv y hy]
    exact (E.solution i).2 _ (into hy)
  have hit (i) : ∃ j, E.h j x = E.h i (T x) :=
    (roots_of_product (f := fun t => equation p (g x,t)) (h := fun j => E.h j x)
      (E.factor x hx) _).mp ((root i).2 _ hx)
  obtain ⟨σ,hs⟩ := permutation (E.inj _ (into hx)) hit
  exact ⟨σ,fun i _ hy => hp.unique op cv dg hx ne (E.solution (σ i)) (root i) (hs i) hy⟩

theorem Enumeration.period (hp : Good p) (op : IsOpen U) (cv : Convex ℝ U)
    (dg : DifferentiableOn ℂ g U) (hx : x ∈ U) (ne : eval (g x) (discriminant p) ≠ 0)
    (dt : DifferentiableOn ℂ T U) (into : MapsTo T U U) (inv : ∀ y ∈ U, g (T y) = g y)
    (i) : E.h i (T^[p.totalDegree.factorial] x) = E.h i x := by
  obtain ⟨σ,hs⟩ := E.permutes hp op cv dg hx ne dt into inv
  have it (j : ℕ) (l) : E.h l (T^[j] x) = E.h ((σ^j) l) x := by
    induction j generalizing l with
    | zero => rw [pow_zero]; rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',hs l _ (into.iterate j hx),ih,pow_succ]
      rfl
  have e : σ ^ p.totalDegree.factorial = 1 := by
    simpa only [Fintype.card_perm,Fintype.card_fin] using pow_card_eq_one (x := σ)
  rw [it,e]
  rfl
end SmallHodge.Splitting

-- NormalRoots
namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Splitting SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}

lemma one_factor (f : Polynomial ℂ) {w : Fin d → ℂ}
    (fac : ∀ t, f.eval t = ∏ i, (t - w i))
    (root : f.eval t = 0) (single : ∀ i j, w i = t → w j = t → i = j) :
    f.derivative.eval t ≠ 0 := by
  obtain ⟨i,hi⟩ := (roots_of_product (f := fun t => f.eval t) fac _).mp root
  let P := fun i => Polynomial.X - Polynomial.C (w i)
  have e : f = ∏ i, P i := by
    apply Polynomial.funext
    intro u
    simp only [Polynomial.eval_prod,P,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,fac]
  rw [e,← Finset.mul_prod_erase _ P (Finset.mem_univ i),Polynomial.derivative_mul]
  simp only [P,Polynomial.derivative_X_sub_C,one_mul,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,hi,sub_self,zero_mul,add_zero,
    Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun e =>
    (Finset.mem_erase.mp hj).1 (single j i e.symm hi)

lemma dense_regular (hp : Good p) (z : HomVec k) :
    z ∈ closure {w | eval w (discriminant p) ≠ 0} := by
  by_contra no
  have ev : (fun x => eval x (discriminant p)) =ᶠ[𝓝 z] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds no] with x hx
    exact not_ne_iff.mp (fun ne => hx (subset_closure ne))
  have h := line_identity isOpen_univ convex_univ
    (differentiable_eval (g := id) differentiableOn_id (discriminant p)) (mem_univ z) ev
  exact hp.2.2 (MvPolynomial.funext fun w => (h (mem_univ w)).trans (map_zero _).symm)

lemma simple_limit (hp : Good p) (root : equation p (z,t) = 0)
    {W : Set ℂ} (tw : W ∈ 𝓝 t)
    (unique : ∀ᶠ y in 𝓝 z, ∀ a ∈ W, ∀ b ∈ W, equation p (y,a) = 0 →
      equation p (y,b) = 0 → a = b) :
    (specialized p z).derivative.eval t ≠ 0 := by
  obtain ⟨y,ne,lim⟩ := mem_closure_iff_seq_limit.mp (dense_regular hp z)
  choose w inj roots using fun j => hp.enumerate (ne j)
  obtain ⟨M,hM⟩ := hp.bound (isCompact_closedBall z 1)
  let B := {v : Fin p.totalDegree → ℂ | ∀ i, v i ∈ closedBall (0 : ℂ) M}
  have cp : IsCompact B := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have ev : ∀ᶠ j in atTop, w j ∈ B := by
    filter_upwards [lim.eventually (closedBall_mem_nhds z one_pos)] with j hj i
    rw [mem_closedBall,dist_zero_right]
    exact hM _ hj _ (roots j i)
  obtain ⟨l,_,φ,hφ,cv⟩ := cp.tendsto_subseq' ev.frequently
  have ly := lim.comp hφ.tendsto_atTop
  refine one_factor _ (w := l) ?_ (by simpa only [SmallHodge.Splitting.equation,front_eval] using root) ?_
  · intro u
    have hg : Tendsto (fun j => (y (φ j),u)) atTop (𝓝 (z,u)) := ly.prodMk_nhds tendsto_const_nhds
    have eq := (equation_smooth p (z,u)).continuousAt.tendsto.comp hg
    rw [← front_eval]
    apply tendsto_nhds_unique eq
    have c : Continuous (fun v : Fin p.totalDegree → ℂ => ∏ i, (u - v i)) :=
      continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply _)
    apply (c.continuousAt.tendsto.comp cv).congr'
    exact Eventually.of_forall fun j => (hp.factor (ne (φ j)) (inj _) (roots _) u).symm
  intro i j hi hj
  have mi := (tendsto_pi_nhds.mp cv i) (hi.symm ▸ tw)
  have mj := (tendsto_pi_nhds.mp cv j) (hj.symm ▸ tw)
  obtain ⟨a,ha,ai,aj⟩ := ((ly.eventually unique).and (Eventually.and mi mj)).exists
  exact inj (φ a) (ha _ ai _ aj (roots _ i) (roots _ j))
end SmallHodge.Normal

-- NormalImage
namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Splitting SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}

lemma irred (sm : SmoothProj n d Y) : Irred Y := by
  refine ⟨sm.2.1.nonempty,?_⟩
  rintro ⟨E,F,ae,af,se,sf,eq⟩
  obtain ⟨p,hp,np⟩ := outside_ideal sm.1 af sf.2
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp se.2
  have op := (SmallNerve.isCompact_of_projAlg ae).isClosed.isOpen_compl
  apply np
  apply vanish_iff.mpr
  apply lift_propagate sm p
  refine ⟨Eᶜ,op,⟨y,hy,ny⟩,?_⟩
  intro w hw z hz ez
  have f := (show w ∈ E ∪ F from eq.symm ▸ hw.1).resolve_left hw.2
  exact vanish_iff.mp hp z ⟨hz,ez.symm ▸ f⟩

lemma image_prime (sm : SmoothProj n d Y) (a : Avoids Y T) (L : HomVec n) :
    ∃ p : ConePoly (d+1), Standard p ∧ target Y (prepend T L) = locus p ∧
      p ∈ vanish (target Y (prepend T L)) := by
  have at' := avoid_prepend a L
  have it := target_irred sm.1 (irred sm) at'
  have al := target_alg sm.1 at'
  have mn : MinimumRows (target Y (prepend T L)) d := by
    apply minimum_rows al it.1
    intro j hj sub
    have le : 2*d ≤ 2*j := Nat.cast_le.mp (((smooth_charts sm).dim_lower sm.2.1.nonempty).trans
      (dim_of_small (small_back sm.1 at' sub)))
    omega
  have ag : Avoids Y (trunc (prepend T L)) := by
    rw [show trunc (prepend T L) = T from funext (prepend_succ T L)]
    exact a
  obtain ⟨p,m,gen⟩ := principal_cone al it (target_tails at' ag) mn
  have np : p ≠ 0 := fun h => m.ne_zero (by rw [h,map_zero])
  exact ⟨p,⟨principal_prime (prime_vanish al it) gen np,principal_homogeneous gen,m⟩,
    principal_locus al gen,(gen p).mpr dvd_rfl⟩
end SmallHodge.Normal

-- NormalFinite
namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}

lemma finite_fiber (alg : ProjAlg n Y) (a : Avoids Y T) (w : HomVec d) :
    {u ∈ coneOf Y | rows T u = w}.Finite := by
  classical
  choose p mon root using integral_given_rows alg a
  let S (i) := ((p i).map (eval w)).roots.toFinset
  apply Set.Finite.subset (Set.Finite.pi (t := fun i => (S i : Set ℂ)) (fun i => (S i).finite_toSet))
  intro u h i _
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots ((mon i).map (eval w)).ne_zero).mpr
  rw [Polynomial.IsRoot,Polynomial.eval_map,← h.2]
  exact root i u h.1

def scalar (v : HomVec n) : HomVec n →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj 0).comp (action (d := 0) (fun _ => v))

lemma scalar_swap (v z : HomVec n) : scalar v z = eval v (linearRow z) := by
  rw [eval_linearRow]
  change ∑ i, v i * z i = ∑ i, z i * v i
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

lemma scalar_separate {S : Set (HomVec n)} (fin : S.Finite) (nz : ∀ z ∈ S, z ≠ 0) :
    ∃ L : HomVec n, ∀ z ∈ S, scalar L z ≠ 0 := by
  classical
  have non (z) (hz : z ∈ S) : linearRow z ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (nz z hz)
    intro eq
    have e := congrArg (eval (Pi.single i 1)) eq
    exact hi (by simpa [eval_linearRow,Pi.single_apply] using e)
  let F : ConePoly n := ∏ z ∈ fin.toFinset, linearRow z
  have nF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => non _ (fin.mem_toFinset.mp h)
  obtain ⟨v,_,ne⟩ := direction_ne F nF
  refine ⟨v,?_⟩
  intro z hz
  rw [scalar_swap]
  unfold F at ne
  rw [map_prod] at ne
  exact Finset.prod_ne_zero_iff.mp ne _ (fin.mem_toFinset.mpr hz)

lemma extra_row (alg : ProjAlg n Y) (a : Avoids Y T) (z : HomVec n) (nv : v ≠ 0) :
    ∃ L : HomVec n, scalar L v ≠ 0 ∧
      ∀ u ∈ coneOf Y, rows T u = rows T z → scalar L u = scalar L z → u = z := by
  let S := {u ∈ coneOf Y | rows T u = rows T z} \ {z}
  have fin : S.Finite := (finite_fiber alg a _).sdiff
  obtain ⟨L,hL⟩ := scalar_separate ((fin.image (fun u => u - z)).insert v)
    (by rintro w (rfl|⟨u,h,rfl⟩); exact nv; exact sub_ne_zero.mpr h.2)
  refine ⟨L,hL _ (mem_insert _ _),?_⟩
  intro u hu eu e
  by_contra ne
  exact hL (u-z) (Or.inr ⟨u,⟨⟨hu,eu⟩,ne⟩,rfl⟩) (by rw [map_sub,e,sub_self])

lemma prepend_apply (T : MatrixRows n d) (L z : HomVec n) :
    rows (prepend T L) z = front (scalar L z) (rows T z) := by
  funext j
  cases j using Fin.cases with
  | zero => simp only [SupportDimension.rows,prepend_zero,front,Fin.cons_zero]; rfl
  | succ i => simp only [SupportDimension.rows,prepend_succ,front,Fin.cons_succ]
end SmallHodge.Normal

-- NormalProper
namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)
open Metric

lemma proper_rows (alg : ProjAlg n Y) (a : Avoids Y T) (hz : z ∈ coneOf Y)
    (unique : ∀ u ∈ coneOf Y, rows T u = rows T z → u = z)
    {W : Set (HomVec n)} (hW : W ∈ 𝓝[coneOf Y] z) :
    ∀ᶠ y in 𝓝 (rows T z), ∀ u ∈ coneOf Y, rows T u = y → u ∈ W := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hW
  obtain ⟨M,hM,bd⟩ := projection_bound alg a
  let R := ‖rows T z‖ + 1
  let K := (closedBall (0 : HomVec n) (M * R) ∩ affine Y) ∩ (ball z ε)ᶜ
  have cp : IsCompact K := ((isCompact_closedBall _ _).inter_right
    (closed_affine _)).inter_right isOpen_ball.isClosed_compl
  have miss : rows T z ∉ rows T '' K := by
    rintro ⟨u,hu,eq⟩
    have ne : u ≠ 0 := fun h => a _ hz (eq.symm.trans (by rw [h]; exact map_zero (action T)))
    have e := unique _ (cone_of_affine alg ne hu.1.2) eq
    exact hu.2 (e.symm ▸ mem_ball_self hε)
  have ev : ∀ᶠ y in 𝓝 (rows T z), ‖y‖ < R :=
    (isOpen_lt continuous_norm continuous_const).eventually_mem
      (show rows T z ∈ {y | ‖y‖ < R} from lt_add_one ‖rows T z‖)
  have nc : ∀ᶠ y in 𝓝 (rows T z), y ∉ rows T '' K :=
    (cp.image (rows_continuous T)).isClosed.isOpen_compl.eventually_mem miss
  filter_upwards [ev,nc] with y hy ny u hu eq
  apply hsub
  refine ⟨?_,hu⟩
  by_contra bad
  refine ny ⟨u,⟨⟨?_,affine_of_cone hu⟩,bad⟩,eq⟩
  rw [mem_closedBall,dist_zero_right]
  exact (bd u hu).trans (mul_le_mul_of_nonneg_left (eq.symm ▸ hy.le) hM.le)
end SmallHodge.Normal

-- NormalSimple
namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)
open SmallHodge.Splitting
variable {L : HomVec n} {p : ConePoly (d+1)} {y : HomVec d} {t : ℂ}

lemma front_inj {u v : ℂ} {s b : HomVec d} (e : front u s = front v b) :
    u = v ∧ s = b := by
  constructor
  · simpa [front] using congrFun e 0
  · simpa only [front_tails] using congrArg (rows (tails d)) e

lemma row_lift (a : Avoids Y T) (h : target Y (prepend T L) = locus p)
    (ne : y ≠ 0) (e : equation p (y,t) = 0) :
    ∃ u ∈ coneOf Y, rows T u = y ∧ scalar L u = t := by
  have c : front t y ∈ coneOf (target Y (prepend T L)) := by
    rw [h]
    exact ⟨front_ne _ ne,_,front_ne _ ne,rfl,e⟩
  obtain ⟨u,hu,q⟩ := target_cone (avoid_prepend a L) c
  rw [prepend_apply] at q
  exact ⟨u,hu,(front_inj q).2,(front_inj q).1⟩

lemma row_unique (sep : ∀ u ∈ coneOf Y, rows T u = rows T z →
    scalar L u = scalar L z → u = z) :
    ∀ u ∈ coneOf Y, rows (prepend T L) u = rows (prepend T L) z → u = z := by
  intro u hu eq
  rw [prepend_apply,prepend_apply] at eq
  exact sep u hu (front_inj eq).2 (front_inj eq).1

lemma front_cont : Continuous (fun u : HomVec d × ℂ => front u.2 u.1) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa [front] using (continuous_snd : Continuous (fun u : HomVec d × ℂ => u.2))
  | succ i => simpa [front,Function.comp_def] using! ((continuous_apply i).comp
      (continuous_fst : Continuous (fun u : HomVec d × ℂ => u.1)))

lemma simple_from_point (sm : SmoothProj n d Y) (a : Avoids Y T)
    (hx : x ∈ P.U) (tr : transverseAt T P x)
    (sep : ∀ u ∈ coneOf Y, rows T u = rows T (P.g x) →
      scalar L u = scalar L (P.g x) → u = P.g x)
    (hp : Standard p) (h : target Y (prepend T L) = locus p)
    (vp : p ∈ vanish (target Y (prepend T L))) :
    (specialized p (rows T (P.g x))).derivative.eval (scalar L (P.g x)) ≠ 0 := by
  have hz : P.g x ∈ coneOf Y := P.lift.2.2 _ hx
  have av := avoid_prepend a L
  have root := vanish_iff.mp vp _ (target_rep av hz)
  rw [prepend_apply] at root
  obtain ⟨f,ef⟩ := local_linear P hx tr
  let W := {u | f (rows T u) = u}
  have proper := proper_rows sm.1 av hz (row_unique sep) (W := W) ef
  rw [prepend_apply] at proper
  let B := {b : HomVec d × ℂ | ∀ u ∈ coneOf Y, rows (prepend T L) u = front b.2 b.1 → u ∈ W}
  have lim : Tendsto (fun u : HomVec d × ℂ => front u.2 u.1)
      (𝓝 (rows T (P.g x),scalar L (P.g x))) (𝓝 (front (scalar L (P.g x)) (rows T (P.g x)))) :=
    (front_cont (d := d)).continuousAt
  have nb : B ∈ 𝓝 (rows T (P.g x),scalar L (P.g x)) := lim.eventually proper
  obtain ⟨U,hu,V,hv,uv⟩ := mem_nhds_prod_iff.mp nb
  apply simple_limit (good hp) (show equation p (rows T (P.g x), scalar L (P.g x)) = 0 from root) hv
  filter_upwards [hu,eventually_ne_nhds (a _ hz)] with y hy ne
  have eq (t : ℂ) (ht : t ∈ V) (e : equation p (y,t) = 0) : scalar L (f y) = t := by
    obtain ⟨u,wu,eu,tu⟩ := row_lift a h ne e
    have k : f (rows T u) = u :=
      uv (show (y,t) ∈ U ×ˢ V from ⟨hy,ht⟩) u wu (by rw [prepend_apply,eu,tu])
    rw [eu] at k
    rw [k,tu]
  intro r hr s hs er es
  exact (eq r hr er).symm.trans (eq s hs es)
end SmallHodge.Normal

-- NormalDerivative
namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)
open SmallHodge.Splitting
variable {L : HomVec n} {p : ConePoly (d+1)} {q : ConePoly n}

def value (p : ConePoly n) (u : HomVec n) := eval u p

lemma pull_hom (T : MatrixRows n d) {q : ConePoly d} (hom : q.IsHomogeneous k) :
    (pull T q).IsHomogeneous k := by
  apply homogeneous_eval
  intro z c _
  rw [pull_eval,pull_eval,rows_smul,Facts.eval_smul hom]

lemma pull_der (p : ConePoly (d+1)) (T : MatrixRows n d) (L z : HomVec n) :
    HasFDerivAt (value (pull (prepend T L) p))
      ((fderiv ℂ (equation p) (rows T z, scalar L z)).comp ((action T).prod (scalar L))) z := by
  let D := (action T).prod (scalar L)
  have eq : value (pull (prepend T L) p) = equation p ∘ D := by
    funext u
    rw [value,pull_eval,prepend_apply]
    rfl
  rw [eq]
  exact ((equation_smooth p (D z)).differentiableAt one_ne_zero).hasFDerivAt.comp _ D.hasFDerivAt

lemma radial_vanish (hx : x ∈ P.U) (h : q ∈ vanish Y)
    {D : HomVec n →L[ℂ] ℂ} (der : HasFDerivAt (value q) D (P.g x))
    (u : ℂ × HChartSpace d) : D (tangent P x u) = 0 := by
  have eq : (fun _ : ℂ × HChartSpace d => (0 : ℂ)) =ᶠ[𝓝 (1,x)] (value q ∘ radial P) := by
    have ev : ∀ᶠ v in 𝓝 ((1:ℂ),x), v.1 ≠ 0 :=
      continuous_fst.continuousAt.eventually (eventually_ne_nhds one_ne_zero)
    filter_upwards [ev,continuous_snd.continuousAt.preimage_mem_nhds (P.lift.1.mem_nhds hx)] with v hv hu
    exact (vanish_iff.mp h _ (cone_scale (P.lift.2.2 _ hu) hv)).symm
  have d : HasFDerivAt (value q) D (radial P (1,x)) := by rwa [radial_base]
  have zero := ((d.comp _ (radial_der P hx)).congr_of_eventuallyEq eq).unique
    (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) ((1 : ℂ),x))
  exact DFunLike.congr_fun zero u

theorem detects (sm : SmoothProj n d Y) (sx : SmallSupport n d Y)
    (hx : x ∈ P.U) (non : ∀ u, tangent P x u ≠ v) :
    ∃ (j : ℕ) (q : ConePoly n), q.IsHomogeneous j ∧ q ∈ vanish Y ∧
      fderiv ℂ (value q) (P.g x) v ≠ 0 := by
  obtain ⟨T,a,tr⟩ := choose_rows sx P hx
  obtain ⟨u,hu⟩ := tr.surj (action T v)
  let w := v - tangent P x u
  have nw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm (non u))
  have ew : action T w = 0 := by
    change action T (tangent P x u) = action T v at hu
    rw [show w = v - tangent P x u from rfl,map_sub,hu,sub_self]
  obtain ⟨L,ne,sep⟩ := extra_row sm.1 a (P.g x) nw
  obtain ⟨p,hp,im,pv⟩ := image_prime sm a L
  have simple := simple_from_point P sm a hx tr sep hp im pv
  have mem := (pull_vanish (avoid_prepend a L) p).mpr pv
  have der := pull_der p T L (P.g x)
  refine ⟨p.totalDegree,_,pull_hom _ hp.2.1,mem,?_⟩
  let D := (fderiv ℂ (equation p) (rows T (P.g x),scalar L (P.g x))).comp
    ((action T).prod (scalar L))
  have dz : D (tangent P x u) = 0 := radial_vanish P hx mem der u
  have diff : D v = D w := by change _ = D (v - tangent P x u); rw [map_sub,dz,sub_zero]
  rw [der.fderiv]
  change D v ≠ 0
  rw [diff]
  have pair : ((action T).prod (scalar L)) w = (scalar L w) • ((0 : HomVec d),(1 : ℂ)) := by
    change (action T w,scalar L w) = _
    simp [ew]
  unfold D
  rw [ContinuousLinearMap.comp_apply,pair,map_smul,vertical]
  exact mul_ne_zero ne simple
end SmallHodge.Normal

-- NormalIdeal
namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
open SmallHodge.Splitting
variable {n d j : ℕ} {Y : Set (HSpace n)} {z v : HomVec n} {p q : ConePoly n}

lemma diff_value (p : ConePoly n) (z : HomVec n) : DifferentiableAt ℂ (value p) z :=
  (differentiable_eval (g := id) (U := Set.univ) differentiableOn_id p).differentiableAt
    (Filter.univ_mem)

lemma der_prod (p q : ConePoly n) (z v : HomVec n) :
    fderiv ℂ (value (p*q)) z v = value p z * fderiv ℂ (value q) z v +
      value q z * fderiv ℂ (value p) z v := by
  rw [show value (p*q) = fun y => value p y * value q y from funext fun y => map_mul (eval y) p q,
    fderiv_fun_mul (diff_value p z) (diff_value q z)]
  simp

lemma der_sum (p q : ConePoly n) (z v : HomVec n) :
    fderiv ℂ (value (p+q)) z v = fderiv ℂ (value p) z v + fderiv ℂ (value q) z v := by
  rw [show value (p+q) = fun y => value p y + value q y from funext fun y => map_add (eval y) p q,
    fderiv_fun_add (diff_value p z) (diff_value q z)]
  rfl

def zeroJet (z v : HomVec n) : Ideal (ConePoly n) where
  carrier := {p | value p z = 0 ∧ fderiv ℂ (value p) z v = 0}
  zero_mem' := by
    change value (0 : ConePoly n) z = 0 ∧ fderiv ℂ (value (0 : ConePoly n)) z v = 0
    rw [show value (0 : ConePoly n) = fun _ => 0 from funext fun y => map_zero (eval y)]
    simp
  add_mem' := by
    rintro a b ⟨h,e⟩ ⟨k,w⟩
    change value (a+b) z = 0 ∧ fderiv ℂ (value (a+b)) z v = 0
    exact ⟨(map_add (eval z) a b).trans (by rw [show eval z a = 0 from h,show eval z b = 0 from k,zero_add]),
      (der_sum a b z v).trans (by rw [e,w,zero_add])⟩
  smul_mem' := by
    rintro a b ⟨h,e⟩
    change value (a*b) z = 0 ∧ fderiv ℂ (value (a*b)) z v = 0
    exact ⟨(map_mul (eval z) a b).trans (by rw [show eval z b = 0 from h,mul_zero]),
      (der_prod a b z v).trans (by rw [h,e,mul_zero,zero_mul,zero_add])⟩

def homogeneousEq (Y : Set (HSpace n)) : Set (ConePoly n) :=
  {q | q ∈ vanish Y ∧ ∃ j, q.IsHomogeneous j}

lemma cuts (al : ProjAlg n Y) (nz : z ≠ 0)
    (h : ∀ q ∈ homogeneousEq Y, value q z = 0) : projPt z ∈ Y := by
  obtain ⟨F,hom,eq⟩ := al
  refine (eq _).mpr ⟨z,nz,rfl,?_⟩
  intro q hq
  apply h q
  refine ⟨vanish_iff.mpr ?_, hom _ hq⟩
  intro u hu
  obtain ⟨a,ha,e,m⟩ := (eq _).mp hu.2
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hu.1 ha e.symm
  obtain ⟨j,w⟩ := hom q hq
  rw [Facts.eval_smul w,m q hq,mul_zero]

def FullEquations (Y : Set (HSpace n)) (F : Set (ConePoly n)) : Prop :=
  F ⊆ homogeneousEq Y ∧
  (∀ z : HomVec n, z ≠ 0 → (∀ q ∈ F, value q z = 0) → projPt z ∈ Y) ∧
  (∀ z ∈ coneOf Y, ∀ v, (∃ q ∈ homogeneousEq Y, fderiv ℂ (value q) z v ≠ 0) →
    ∃ q ∈ F, fderiv ℂ (value q) z v ≠ 0)

theorem finite_equations (al : ProjAlg n Y) :
    ∃ F : Finset (ConePoly n), FullEquations Y F := by
  have fg : (Ideal.span (homogeneousEq Y)).FG := IsNoetherian.noetherian _
  obtain ⟨F,sub,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (homogeneousEq Y)).mp fg
  have inc (J : Ideal (ConePoly n)) (h : (F : Set (ConePoly n)) ⊆ J) :
      homogeneousEq Y ⊆ J := by
    have le : Ideal.span (homogeneousEq Y) ≤ J := by
      rw [show Ideal.span (homogeneousEq Y) = Ideal.span (F : Set (ConePoly n)) from e]
      exact Ideal.span_le.mpr h
    exact fun _ a => le (Ideal.subset_span a)
  refine ⟨F,sub,?_,?_⟩
  · intro a na h
    have t := inc (RingHom.ker (eval a)) (fun p hp => RingHom.mem_ker.mpr (h p hp))
    exact cuts al na fun p hp => RingHom.mem_ker.mp (t hp)
  rintro a ha b ⟨p,hp,ne⟩
  by_contra! h
  have vanish_at : (F : Set (ConePoly n)) ⊆ zeroJet a b := fun q hq =>
    ⟨vanish_iff.mp (sub hq).1 a ha,h q hq⟩
  have both : value p a = 0 ∧ fderiv ℂ (value p) a b = 0 := inc _ vanish_at hp
  exact ne both.2
end SmallHodge.Normal

-- NormalDegrees
namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
open SmallHodge.Splitting
variable {n t r M e : ℕ} {Y : Set (HSpace n)} {p q : ConePoly n} {z v : HomVec n}

def enlarge (p : ConePoly n) (i : Fin (n+1)) (r : ℕ) : ConePoly n := X i ^ r * p

lemma enlarge_eval (p : ConePoly n) (i : Fin (n+1)) (r : ℕ) (z : HomVec n) :
    value (enlarge p i r) z = z i ^ r * value p z := by
  simp only [enlarge,value,map_pow,map_mul,eval_X]

lemma enlarge_hom (h : p.IsHomogeneous t) (i : Fin (n+1)) (r : ℕ) :
    (enlarge p i r).IsHomogeneous (r+t) := by
  simpa only [enlarge,one_mul] using ((isHomogeneous_X ℂ i).pow r).mul h

lemma enlarge_detect (i : Fin (n+1)) (r : ℕ) (h : p ∈ vanish Y) (hz : z ∈ coneOf Y)
    (hi : z i ≠ 0) (ne : fderiv ℂ (value p) z v ≠ 0) :
    fderiv ℂ (value (enlarge p i r)) z v ≠ 0 := by
  rw [enlarge,der_prod,show value p z = 0 from vanish_iff.mp h z hz,zero_mul,add_zero]
  exact mul_ne_zero (by simpa only [value,map_pow,eval_X] using pow_ne_zero r hi) ne

theorem degree_equations (al : ProjAlg n Y) (he : 0 < e) :
    ∃ (m c : ℕ) (F : Fin c → ConePoly n), 0 < m ∧ (∀ i, (F i).IsHomogeneous (e*m)) ∧
      FullEquations Y (Set.range F) := by
  classical
  obtain ⟨S,hs⟩ := finite_equations al
  choose j hj using fun i : S => (hs.1 i.property).2
  let m := Finset.univ.sup j + 1
  have hm : 0 < m := Nat.succ_pos _
  have bound (i : S) : j i ≤ e*m :=
    le_trans (le_trans (Finset.le_sup (f := j) (Finset.mem_univ i)) (Nat.le_succ _))
      (Nat.le_mul_of_pos_left _ he)
  let r (i : S) := e*m - j i
  let I := (↥S) × Fin (n+1)
  let h := (Fintype.equivFin I).symm
  let f (i : I) := enlarge i.1.val i.2 (r i.1)
  have hom (i : I) : (f i).IsHomogeneous (e*m) := by
    have a := enlarge_hom (hj i.1) i.2 (r i.1)
    rwa [show r i.1 + j i.1 = e*m from Nat.sub_add_cancel (bound _)] at a
  refine ⟨m,_,f ∘ h,hm,fun i => hom (h i),?_⟩
  have present (a : S) (b : Fin (n+1)) : enlarge a.val b (r a) ∈ range (f ∘ h) :=
    ⟨h.symm (a,b),by rw [Function.comp_apply,h.apply_symm_apply]⟩
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨vanish_iff.mpr ?_,_,hom (h i)⟩
    intro u hu
    have w := vanish_iff.mp (hs.1 (h i).1.property).1 u hu
    change value (f (h i)) u = 0
    rw [show f (h i) = enlarge (h i).1.val (h i).2 (r (h i).1) from rfl,
      enlarge_eval,show value (h i).1.val u = 0 from w,mul_zero]
  · intro a na test
    obtain ⟨b,hb⟩ := Function.ne_iff.mp na
    apply hs.2.1 a na
    intro p hp
    let i : S := ⟨p,hp⟩
    have eq := test _ (present i b)
    rw [enlarge_eval] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hb)
  intro a ha w test
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ha.1
  obtain ⟨p,hp,ne⟩ := hs.2.2 a ha w test
  let i : S := ⟨p,hp⟩
  exact ⟨_,present i b,enlarge_detect b (r i) (hs.1 hp).1 ha hb ne⟩
end SmallHodge.Normal

-- NormalRegular
namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {n d e : ℕ} {Y : Set (HSpace n)}

theorem regular_equations (sm : SmoothProj n d Y) (he : 0 < e) :
    ∃ (m c : ℕ) (F : Fin c → ConePoly n), 0 < m ∧
      (∀ i, (F i).IsHomogeneous (e*m)) ∧
      (∀ z : HomVec n, z ≠ 0 → (projPt z ∈ Y ↔ ∀ i, value (F i) z = 0)) ∧
      (∀ (P : LiftChart Y d) (x), x ∈ P.U → ∀ v : HomVec n,
        (∀ i, fderiv ℂ (value (F i)) (P.g x) v = 0) ↔
          ∃ w : ℂ × HChartSpace d, tangent P x w = v) := by
  obtain ⟨m,c,F,pos,hom,h⟩ := degree_equations sm.1 he
  have van (i : Fin c) : F i ∈ vanish Y := (h.1 (mem_range_self i)).1
  refine ⟨m,c,F,pos,hom,?_,?_⟩
  · intro z hz
    constructor
    · intro hy i
      exact vanish_iff.mp (van i) z ⟨hz,hy⟩
    · intro test
      apply h.2.1 z hz
      rintro _ ⟨i,rfl⟩
      exact test i
  intro P x hx v
  constructor
  · intro allzero
    by_contra! non
    obtain ⟨j,q,hq,mem,ne⟩ :=
      detects P sm ((smooth_charts sm).small sm.1) hx non
    obtain ⟨_,⟨i,rfl⟩,bad⟩ := h.2.2 (P.g x) (P.lift.2.2 _ hx) v
      ⟨q,⟨mem,j,hq⟩,ne⟩
    exact bad (allzero i)
  · rintro ⟨w,rfl⟩ i
    exact radial_vanish P hx (van i) (diff_value (F i) _).hasFDerivAt w
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n d r e c : ℕ} {Y B : Set (HSpace n)} {z : HomVec n}

lemma pointed (sm : SmoothProj n d Y) (hz : z ∈ coneOf Y) :
    ∃ (Q : LiftChart Y d) (w : HChartSpace d), w ∈ Q.U ∧ Q.g w = z := by
  obtain ⟨P,m⟩ := smooth_charts sm _ hz.2
  obtain ⟨hw,eq⟩ := P.coordinate ⟨hz.2,m⟩
  obtain ⟨a,na,ea⟩ := Facts.exists_smul_of_projPt_eq hz.1 (P.lift.2.2 _ hw).1 eq.symm
  let g := fun y => a • P.g y
  have ep : (fun t => projPt (g t)) = fun t => projPt (P.g t) :=
    funext fun t => projPt_smul _ na
  have lift : HolLiftInto Y P.U g := by
    refine ⟨P.lift.1,(differentiableOn_const a).smul P.lift.2.1,?_⟩
    intro y hy
    exact ⟨smul_ne_zero na (P.lift.2.2 _ hy).1,
      (congrFun ep y).symm ▸ (P.lift.2.2 _ hy).2⟩
  let Q : LiftChart Y d :=
    ⟨P.U,P.V,g,P.h,lift,P.op,by rw [ep]; exact P.image,P.cont,
      fun y hy => (congrArg P.h (congrFun ep y)).trans (P.ret y hy),
      fun y hy => by rw [ep]; exact P.inj y hy⟩
  exact ⟨Q,_,hw,ea.symm⟩

lemma tangent_rank {P : LiftChart Y d} {x : HChartSpace d} (hx : x ∈ P.U) :
    Module.finrank ℂ (tangent P x).toLinearMap.range = d + 1 := by
  have inj : Function.Injective (tangent P x) := augmented_injective (P.lift.2.2 _ hx).1
    (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)) (P.inj _ hx)
  rw [LinearMap.finrank_range_of_inj (f := (tangent P x).toLinearMap) inj]
  simp [Module.finrank_prod,HChartSpace,add_comm]

def RegularOn (Y : Set (HSpace n)) (d : ℕ) (F : Fin c → ConePoly n) : Prop :=
  ∀ (P : LiftChart Y d) (x), x ∈ P.U → ∀ v : HomVec n,
    (∀ i, fderiv ℂ (value (F i)) (P.g x) v = 0) ↔
      ∃ w : ℂ × HChartSpace d, tangent P x w = v

lemma restricted_detect (sm : SmoothProj n d Y) {F : Fin c → ConePoly n}
    (reg : RegularOn Y d F) (lt : d < r) (P : LiftChart B r)
    {x : HChartSpace r} (hx : x ∈ P.U) (mem : projPt (P.g x) ∈ Y) :
    ∃ i, fderiv ℂ (value (F i) ∘ P.g) x ≠ 0 := by
  obtain ⟨Q,w,hw,eq⟩ := pointed sm (z := P.g x) ⟨(P.lift.2.2 _ hx).1,mem⟩
  have test := reg Q w hw
  rw [eq] at test
  have rad : ∀ i, fderiv ℂ (value (F i)) (P.g x) (P.g x) = 0 := by
    apply (test _).mpr
    exact ⟨(1,0),by simp [tangent,augmented_apply,eq]⟩
  by_contra! zero
  have sub : (tangent P x).toLinearMap.range ≤ (tangent Q w).toLinearMap.range := by
    rintro _ ⟨v,rfl⟩
    apply (test _).mp
    intro i
    have dg := P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)
    have de := ((diff_value (F i) _).hasFDerivAt.comp x dg.hasFDerivAt).fderiv
    have h : fderiv ℂ (value (F i)) (P.g x) (fderiv ℂ P.g x v.2) = 0 := by
      have q := zero i
      rw [de] at q
      exact DFunLike.congr_fun q v.2
    change fderiv ℂ (value (F i)) (P.g x) (tangent P x v) = 0
    rw [tangent,augmented_apply,map_add,map_smul,rad,h,smul_zero,add_zero]
  have le := Submodule.finrank_mono sub
  rw [tangent_rank hx,tangent_rank hw] at le
  omega
end SmallHodge.Normal

-- LevelCoordinates
namespace SupportDimension
open Set Filter Module
open scoped Topology
variable {d : ℕ}

theorem level_equiv (A : (Fin (d+1) → ℂ) →L[ℂ] ℂ) (nz : A ≠ 0) :
    ∃ (P : (Fin (d+1) → ℂ) →L[ℂ] (Fin d → ℂ))
      (e : (Fin (d+1) → ℂ) ≃L[ℂ] (Fin d → ℂ) × ℂ),
      (e : _ →L[ℂ] _) = P.prod A := by
  let K := LinearMap.ker A.toLinearMap
  have onto : Function.Surjective A.toLinearMap := by
    apply surjective_of_nonzero_of_finrank_eq_one (finrank_self ℂ)
    intro zero
    apply nz
    apply ContinuousLinearMap.ext
    exact fun x => DFunLike.congr_fun zero x
  have dim : finrank ℂ K = finrank ℂ (Fin d → ℂ) := by
    have e := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at e
    rw [finrank_pi,Fintype.card_fin]
    unfold K
    omega
  let R : K ≃L[ℂ] (Fin d → ℂ) := ContinuousLinearEquiv.ofFinrankEq dim
  let P := R.toContinuousLinearMap.comp (splitProjection K)
  let T := P.prod A
  have inj : Function.Injective T.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change (R (splitProjection K x), A x) = (0,0) at hx
    exact splitProjection_zero K x (congrArg Prod.snd hx)
      (R.injective ((congrArg Prod.fst hx).trans (map_zero R).symm))
  have dims : finrank ℂ (Fin (d+1) → ℂ) = finrank ℂ ((Fin d → ℂ) × ℂ) := by
    rw [finrank_prod,finrank_self,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]
  exact ⟨P,(LinearMap.linearEquivOfInjective T.toLinearMap inj dims).toContinuousLinearEquiv,rfl⟩

theorem level_inverse {F : (Fin (d+1) → ℂ) → ℂ} {u : Fin (d+1) → ℂ}
    (smooth : ContDiffAt ℂ 1 F u) (nz : fderiv ℂ F u ≠ 0) :
    ∃ (P : (Fin (d+1) → ℂ) →L[ℂ] (Fin d → ℂ))
      (G : (Fin d → ℂ) × ℂ → (Fin (d+1) → ℂ)),
      G (P u,F u) = u ∧ ContDiffAt ℂ 1 G (P u,F u) ∧
      (∀ᶠ z in 𝓝 (P u,F u), (P (G z),F (G z)) = z) ∧
      (∀ᶠ x in 𝓝 u, G (P x,F x) = x) := by
  obtain ⟨P,e,eq⟩ := level_equiv _ nz
  have der : HasFDerivAt (fun v => (P v,F v)) (e : _ →L[ℂ] _) u := by
    rw [eq]
    exact P.hasFDerivAt.prodMk (smooth.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨P,inverse_patch (P.contDiff.contDiffAt.prodMk smooth) der⟩
end SupportDimension

-- LevelDisc
namespace SmallHodge
open Set Filter Metric SupportDimension
open scoped Topology
variable {d : ℕ}
    {σ : (Fin (d+1) → ℂ) → ℂ} {U : Set (Fin (d+1) → ℂ)} {x : Fin (d+1) → ℂ}

structure LevelDisc (σ : (Fin (d+1) → ℂ) → ℂ)
    (U : Set (Fin (d+1) → ℂ)) (x : Fin (d+1) → ℂ) where
  B : Set (Fin (d+1) → ℂ)
  op : IsOpen B
  mem : x ∈ B
  sub : B ⊆ U
  r : ℝ
  pos : 0 < r
  inside : ∀ y ∈ B, σ y ∈ ball (0 : ℂ) r
  P : (Fin (d+1) → ℂ) →L[ℂ] (Fin d → ℂ)
  G : (Fin d → ℂ) × ℂ → (Fin (d+1) → ℂ)
  base : ∀ y ∈ B, G (P y,σ y) = y
  trace : ∀ y ∈ B, ∀ w ∈ closedBall (0 : ℂ) r, σ (G (P y,w)) = w
  into : ∀ y ∈ B, ∀ w ∈ closedBall (0 : ℂ) r, G (P y,w) ∈ U
  hol : ∀ y ∈ B, ∀ w ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ G (P y,w)

theorem level_disc (op : IsOpen U) (hx : x ∈ U) (zero : σ x = 0)
    (sm : ContDiffAt ℂ 1 σ x) (nz : fderiv ℂ σ x ≠ 0) : Nonempty (LevelDisc σ U x) := by
  obtain ⟨P,G,base,dG,rG,lG⟩ := level_inverse sm nz
  have ok : ∀ᶠ a in 𝓝 (P x,σ x), (P (G a),σ (G a)) = a ∧ G a ∈ U ∧ ContDiffAt ℂ 1 G a :=
    rG.and ((dG.continuousAt.eventually (op.eventually_mem (by rwa [base]))).and
      (dG.eventually (by simp)))
  rw [zero] at ok
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ok
  have closeP : ∀ᶠ y in 𝓝 x, P y ∈ ball (P x) r :=
    P.continuous.continuousAt.eventually (ball_mem_nhds _ pos)
  have closeS : ∀ᶠ y in 𝓝 x, σ y ∈ ball (0 : ℂ) r :=
    sm.continuousAt.eventually (by rw [← zero]; exact ball_mem_nhds _ pos)
  obtain ⟨B,h,o,m⟩ := _root_.eventually_nhds_iff.mp
    ((op.eventually_mem hx).and (lG.and (closeS.and closeP)))
  have good (y) (hy : y ∈ B) (w) (hw : w ∈ closedBall (0 : ℂ) r) :=
    sub (show (P y,w) ∈ closedBall (P x,(0 : ℂ)) r from
      mem_closedBall.mpr (by rw [Prod.dist_eq]; exact max_le (mem_ball.mp (h y hy).2.2.2).le hw))
  exact ⟨⟨B,o,m,fun y hy => (h y hy).1,r,pos,fun y hy => (h y hy).2.2.1,P,G,
    fun y hy => (h y hy).2.1,fun y hy w hw => congrArg Prod.snd (good y hy w hw).1,
    fun y hy w hw => (good y hy w hw).2.1,fun y hy w hw =>
      (good y hy w hw).2.2.differentiableAt one_ne_zero⟩⟩
end SmallHodge

-- TransverseDivision
namespace SmallHodge
open Set Filter Metric
open scoped Topology
variable {d : ℕ} {σ f : (Fin (d+1) → ℂ) → ℂ}
    {U : Set (Fin (d+1) → ℂ)} {x : Fin (d+1) → ℂ}

def LevelDisc.pull (T : LevelDisc σ U x) (f : (Fin (d+1) → ℂ) → ℂ)
    (w : ℂ) (y : Fin (d+1) → ℂ) := f (T.G (T.P y,w))

theorem LevelDisc.joint (T : LevelDisc σ U x)
    (hf : ∀ y ∈ U, DifferentiableAt ℂ f y) (y) (hy : y ∈ T.B)
    (w) (hw : w ∈ closedBall (0 : ℂ) T.r) :
    DifferentiableAt ℂ (Function.uncurry (T.pull f)) (w,y) := by
  let k : ℂ × (Fin (d+1) → ℂ) → (Fin d → ℂ) × ℂ := fun p => (T.P p.2,p.1)
  have hk : DifferentiableAt ℂ k (w,y) :=
    (T.P.differentiableAt.comp _ differentiableAt_snd).prodMk differentiableAt_fst
  exact (hf _ (T.into y hy w hw)).comp (w,y) ((T.hol y hy w hw).comp (w,y) hk)

theorem LevelDisc.divides (T : LevelDisc σ U x) (hs : ∀ y ∈ U, DifferentiableAt ℂ σ y)
    (hf : ∀ y ∈ U, DifferentiableAt ℂ f y) (vanish : ∀ y ∈ U, σ y = 0 → f y = 0) :
    ∃ g : (Fin (d+1) → ℂ) → ℂ, ∀ y ∈ T.B, DifferentiableAt ℂ g y ∧ σ y * g y = f y := by
  let F := T.pull f
  let g (y) := dslope (fun z => F z y) 0 (σ y)
  have param (w) (hw : w ∈ closedBall (0 : ℂ) T.r) (y) (hy : y ∈ T.B) :
      DifferentiableAt ℂ (F w) y :=
    (T.joint hf y hy w hw).comp y ((differentiableAt_const w).prodMk differentiableAt_id)
  have line (y) (hy : y ∈ T.B) : DifferentiableOn ℂ (fun w => F w y) (closedBall (0 : ℂ) T.r) := by
    intro w hw
    exact ((T.joint hf y hy w hw).comp w (f := fun z => (z,y))
      (differentiableAt_id.prodMk (differentiableAt_const y))).differentiableWithinAt
  have inside := mem_closedBall_self (x := (0 : ℂ)) T.pos.le
  refine ⟨g,fun y hy => ⟨?_,?_⟩⟩
  · exact analytic_dslope F σ T.op hy T.pos T.inside (fun z hz => hs z (T.sub hz))
      (fun w hw z hz => (T.joint hf z hz w (sphere_subset_closedBall hw)).continuousAt)
      (fun w hw => param w (sphere_subset_closedBall hw)) (param 0 inside) line
  have z : F 0 y = 0 := vanish _ (T.into _ hy 0 inside) (T.trace _ hy 0 inside)
  have b : F (σ y) y = f y := congrArg f (T.base y hy)
  simpa only [sub_zero,smul_eq_mul,b,z,g] using sub_smul_dslope (fun w => F w y) 0 (σ y)

theorem transverse_division (op : IsOpen U) (hx : x ∈ U)
    (hs : ∀ y ∈ U, DifferentiableAt ℂ σ y)
    (smooth : σ x = 0 → ContDiffAt ℂ 1 σ x ∧ fderiv ℂ σ x ≠ 0)
    (hf : ∀ y ∈ U, DifferentiableAt ℂ f y) (vanish : ∀ y ∈ U, σ y = 0 → f y = 0) :
    ∃ g : (Fin (d+1) → ℂ) → ℂ, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y ∧ σ y * g y = f y := by
  by_cases h : σ x = 0
  · obtain ⟨T⟩ := level_disc op hx h (smooth h).1 (smooth h).2
    obtain ⟨g,hg⟩ := T.divides hs hf vanish
    exact ⟨g,eventually_of_mem (T.op.mem_nhds T.mem) hg⟩
  refine ⟨fun y => f y / σ y,?_⟩
  filter_upwards [op.mem_nhds hx,(hs x hx).continuousAt.eventually_ne h] with y hy nz
  refine ⟨?_,mul_div_cancel₀ _ nz⟩
  simp only [div_eq_mul_inv]
  exact (hf y hy).mul ((hs y hy).inv nz)
end SmallHodge

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n d c : ℕ} {Y B : Set (HSpace n)}
  {P : LiftChart B (d+1)} {V : Set (HChartSpace (d+1))} {x : HChartSpace (d+1)}
  {F : Fin c → ConePoly n} {σ : HChartSpace (d+1) → ℂ}

def CutBy (Y : Set (HSpace n)) (F : Fin c → ConePoly n) : Prop :=
  ∀ z : HomVec n, z ≠ 0 → (projPt z ∈ Y ↔ ∀ i, value (F i) z = 0)

def LocallyDivides (F : Fin c → ConePoly n) (P : LiftChart B (d+1))
    (x : HChartSpace (d+1)) (σ : HChartSpace (d+1) → ℂ)
    (h : HChartSpace (d+1) → Fin c → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ h y ∧ h y ≠ 0 ∧
    ∀ i, σ y * h y i = value (F i) (P.g y)

theorem local_divide (sm : SmoothProj n d Y) (cut : CutBy Y F) (reg : RegularOn Y d F)
    (op : IsOpen V) (sub : V ⊆ P.U) (mem : x ∈ V)
    (ds : ∀ y ∈ V, DifferentiableAt ℂ σ y)
    (eq : ∀ y ∈ V, σ y = 0 ↔ projPt (P.g y) ∈ Y)
    (hs : σ x = 0 → ContDiffAt ℂ 1 σ x ∧ fderiv ℂ σ x ≠ 0) :
    ∃ h, LocallyDivides F P x σ h := by
  have at_y (y) (hy : y ∈ V) : σ y = 0 ↔ ∀ i, value (F i) (P.g y) = 0 :=
    (eq y hy).trans (cut _ (P.lift.2.2 _ (sub hy)).1)
  have factors (i : Fin c) : ∃ g : HChartSpace (d+1) → ℂ, ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ g y ∧ σ y * g y = (value (F i) ∘ P.g) y := by
    apply transverse_division op mem ds hs
    · intro y hy
      exact (diff_value (F i) _).comp y
        (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds (sub hy)))
    · exact fun y hy hy0 => (at_y y hy).mp hy0 i
  choose g hg using factors
  have good := (eventually_all.mpr hg)
  let h (y : HChartSpace (d+1)) := fun i => g i y
  have nh : h x ≠ 0 := by
    intro z
    have allzero (i) : g i x = 0 := congrFun z i
    have sx := (at_y x mem).mpr fun i => ((hg i).self_of_nhds.2.symm.trans
      (by rw [allzero,mul_zero]))
    obtain ⟨i,ne⟩ := restricted_detect sm reg (Nat.lt_succ_self _) P (sub mem)
      ((eq x mem).mp sx)
    have agree : value (F i) ∘ P.g =ᶠ[𝓝 x] fun y => σ y * g i y :=
      (hg i).mono fun _ k => k.2.symm
    apply ne
    rw [agree.fderiv_eq,fderiv_fun_mul (ds x mem) (hg i).self_of_nhds.1,sx,allzero]
    ext v
    simp
  have dh (y) (hy : ∀ i, DifferentiableAt ℂ (g i) y) : DifferentiableAt ℂ h y :=
    differentiableAt_pi.mpr hy
  have nz := (dh x (fun i => (hg i).self_of_nhds.1)).continuousAt.eventually_ne nh
  refine ⟨h,?_⟩
  filter_upwards [good,nz] with y hy ny
  exact ⟨dh y (fun i => (hy i).1),ny,fun i => (hy i).2⟩
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n d m t : ℕ} {Y B : Set (HSpace n)}
  {P Q : LiftChart B (d+1)} {x : HChartSpace (d+1)}
  {F : Fin (m+1) → ConePoly n} {σ τ : HChartSpace (d+1) → ℂ}
  {h g : HChartSpace (d+1) → HomVec m}

def projectTuple (F : Fin (m+1) → ConePoly n) (z : HomVec n) : HomVec m :=
  fun i => value (F i) z

lemma projectTuple_eq (hom : ∀ i, (F i).IsHomogeneous t) {a b : HomVec n}
    (na : a ≠ 0) (nb : b ≠ 0) (eq : projPt a = projPt b) :
    projPt (projectTuple F a) = projPt (projectTuple F b) := by
  obtain ⟨r,nr,rfl⟩ := Facts.exists_smul_of_projPt_eq na nb eq
  have h : projectTuple F (r • b) = r^t • projectTuple F b :=
    funext fun i => Facts.eval_smul (hom i) r b
  rw [h,projPt_smul _ (pow_ne_zero _ nr)]

lemma dense_off (dσ : σ x = 0 → fderiv ℂ σ x ≠ 0) :
    ∃ᶠ y in 𝓝 x, σ y ≠ 0 := by
  by_contra bad
  have ev : σ =ᶠ[𝓝 x] fun _ => 0 := by
    change ∀ᶠ y in 𝓝 x, σ y = 0
    simpa only [not_frequently,not_not] using bad
  apply dσ ev.self_of_nhds
  rw [ev.fderiv_eq]
  exact (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) x).fderiv

lemma quotient_read (cut : CutBy Y F) (mem : x ∈ P.U) (away : projPt (P.g x) ∉ Y)
    (eq : ∀ i, σ x * h x i = value (F i) (P.g x)) :
    projPt (h x) = projPt (projectTuple F (P.g x)) := by
  have ns : σ x ≠ 0 := by
    intro z
    apply away
    apply (cut _ (P.lift.2.2 _ mem).1).mpr
    intro i
    rw [← eq,z,zero_mul]
  have e : σ x • h x = projectTuple F (P.g x) := funext eq
  rw [← e,projPt_smul _ ns]

theorem residual_unique (hom : ∀ i, (F i).IsHomogeneous t) (cut : CutBy Y F)
    (hx : x ∈ P.U) (mem : projPt (P.g x) ∈ Q.V)
    (dσ : σ x = 0 → fderiv ℂ σ x ≠ 0)
    (zero : ∀ᶠ y in 𝓝 x, σ y = 0 ↔ projPt (P.g y) ∈ Y)
    (H : LocallyDivides F P x σ h)
    (G : LocallyDivides F Q (Q.h (projPt (P.g x))) τ g) :
    projPt (h x) = projPt (g (Q.h (projPt (P.g x)))) := by
  unfold LocallyDivides at H G
  let b := fun y => projPt (P.g y)
  have cb : ContinuousAt b x :=
    (proj_smooth (P.lift.2.2 _ hx).1).continuousAt.comp
      (P.lift.2.1.continuousOn.continuousAt (P.lift.1.mem_nhds hx))
  have ev : ∀ᶠ y in 𝓝 x, b y ∈ B ∩ Q.V := by
    filter_upwards [P.lift.1.mem_nhds hx,cb.eventually (Q.op.eventually_mem mem)] with y hy mQ
    exact ⟨(P.lift.2.2 _ hy).2,mQ⟩
  let w := Q.h ∘ b
  have cw : Tendsto w (𝓝 x) (𝓝 (w x)) :=
    (Q.cont _ ev.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨cb,ev⟩)
  have c₁ := (proj_smooth H.self_of_nhds.2.1).continuousAt.comp H.self_of_nhds.1.continuousAt
  have c₂ := (proj_smooth G.self_of_nhds.2.1).continuousAt.comp G.self_of_nhds.1.continuousAt
  apply tendsto_nhds_unique_of_frequently_eq c₁.tendsto (c₂.tendsto.comp cw)
  have freq := (dense_off dσ).and_eventually
    (zero.and (ev.and ((P.lift.1.eventually_mem hx).and (H.and (cw.eventually G)))))
  refine freq.mono ?_
  rintro y ⟨ne,z,byQ,hy,hyh,hyg⟩
  obtain ⟨q,e⟩ := Q.coordinate byQ
  have ny : projPt (P.g y) ∉ Y := fun a => ne (z.mpr a)
  have nq : projPt (Q.g (w y)) ∉ Y := by
    rw [show projPt (Q.g (w y)) = projPt (P.g y) from e]
    exact ny
  exact (quotient_read cut hy ny hyh.2.2).trans
    ((projectTuple_eq hom (P.lift.2.2 _ hy).1 (Q.lift.2.2 _ q).1 e.symm).trans
      (quotient_read cut q nq hyg.2.2).symm)
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n d m t e : ℕ} {Y B : Set (HSpace n)} {F : Fin (m+1) → ConePoly n}

structure DivisorPatch (B Y : Set (HSpace n)) (d : ℕ) (b : HSpace n) where
  P : LiftChart B (d+1)
  hit : b ∈ P.V
  s : HChartSpace (d+1) → ℂ
  diff : ∀ y ∈ P.U, DifferentiableAt ℂ s y
  cut : ∀ y ∈ P.U, s y = 0 ↔ projPt (P.g y) ∈ Y
  reg : ∀ y ∈ P.U, s y = 0 → ContDiffAt ℂ 1 s y ∧ fderiv ℂ s y ≠ 0

def Marked (B Y : Set (HSpace n)) (d : ℕ) : Prop :=
  Y ⊆ B ∧ ∀ b ∈ B, Nonempty (DivisorPatch B Y d b)

def Residual (B Y : Set (HSpace n)) (d : ℕ) (F : Fin (m+1) → ConePoly n)
    (f : HSpace n → HSpace m) : Prop :=
  ∀ b ∈ B, ∃ (D : DivisorPatch B Y d b) (h : HChartSpace (d+1) → HomVec m),
    LocallyDivides F D.P (D.P.h b) D.s h ∧
    ∀ᶠ y in 𝓝 (D.P.h b), projPt (h y) = f (projPt (D.P.g y))

theorem global_residual (sm : SmoothProj n d Y) (mark : Marked B Y d)
    (hom : ∀ i, (F i).IsHomogeneous t) (cut : CutBy Y F) (reg : RegularOn Y d F) :
    ∃ f, Residual B Y d F f := by
  classical
  let D (b : B) := Classical.choice (mark.2 b b.property)
  have mem (b : B) : (D b).P.h b ∈ (D b).P.U :=
    ((D b).P.coordinate ⟨b.property,(D b).hit⟩).1
  have localData (b : B) : ∃ h, LocallyDivides F (D b).P ((D b).P.h b) (D b).s h :=
    local_divide sm cut reg (D b).P.lift.1 Subset.rfl (mem b)
      (D b).diff (D b).cut ((D b).reg _ (mem b))
  choose h dh using localData
  let f (p : HSpace n) := if hp : p ∈ B then projPt (h ⟨p,hp⟩ ((D ⟨p,hp⟩).P.h p)) else 0
  refine ⟨f,?_⟩
  intro p hp
  let b : B := ⟨p,hp⟩
  refine ⟨D b,h b,dh b,?_⟩
  have ev : ∀ᶠ y in 𝓝 ((D b).P.h b), LocallyDivides F (D b).P y (D b).s (h b) :=
    Filter.Eventually.eventually_nhds (dh b)
  filter_upwards [ev,(D b).P.lift.1.mem_nhds (mem b)] with x hx hit
  let q : B := ⟨projPt ((D b).P.g x),((D b).P.lift.2.2 _ hit).2⟩
  have hlocal : ∀ᶠ y in 𝓝 x, (D b).s y = 0 ↔ projPt ((D b).P.g y) ∈ Y :=
    eventually_of_mem ((D b).P.lift.1.mem_nhds hit) (D b).cut
  rw [show f (projPt ((D b).P.g x)) = projPt (h q ((D q).P.h q)) from dif_pos q.property]
  exact residual_unique hom cut hit (D q).hit (fun z => ((D b).reg _ hit z).2)
    hlocal hx (dh q)
end SmallHodge.Normal

-- AffinePart
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SupportLiftBase
open scoped Topology
variable {n d : ℕ} {C : Set (HSpace n)} {u : HChartSpace d}
    {z w : Fin (n+1) → ℂ} {i : Fin (n+1)}

def affinePart (i : Fin (n+1)) (z : Fin (n+1) → ℂ) := (z i)⁻¹ • z

theorem affinePart_eq (hz : z ≠ 0) (hw : w ≠ 0) (eq : projPt z = projPt w)
    (nw : w i ≠ 0) : z i ≠ 0 ∧ affinePart i z = affinePart i w := by
  obtain ⟨a,na,rfl⟩ := Facts.exists_smul_of_projPt_eq hz hw eq
  simp only [affinePart,Pi.smul_apply,smul_eq_mul,mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ na,mul_one]
  exact ⟨mul_ne_zero na nw,trivial⟩

theorem affinePart_c1 {g : HChartSpace d → (Fin (n+1) → ℂ)}
    (h : ContDiffAt ℂ 1 g u) (ne : g u i ≠ 0) :
    ContDiffAt ℂ 1 (affinePart i ∘ g) u :=
  ((contDiffAt_pi.mp h i).inv ne).smul h

theorem LiftChart.affine_injective (e : LiftChart C d) (hu : u ∈ e.U) (ne : e.g u i ≠ 0) :
    Function.Injective (fderiv ℂ (affinePart i ∘ e.g) u) := by
  let F := affinePart i ∘ e.g
  have reg := complex_c1 e.lift.1 e.lift.2.1 hu
  have diff : DifferentiableAt ℂ F u := (affinePart_c1 reg ne).differentiableAt one_ne_zero
  have nz : F u ≠ 0 := smul_ne_zero (inv_ne_zero ne) (e.lift.2.2 _ hu).1
  have eq : projPt ∘ F =ᶠ[𝓝 u] (fun x => projPt (e.g x)) := by
    filter_upwards [(contDiffAt_pi.mp reg i).continuousAt.eventually_ne ne] with x hx
    exact projPt_smul (e.g x) (inv_ne_zero hx)
  have der := (((proj_smooth nz).differentiableAt one_ne_zero).hasFDerivAt.comp u
    (diff.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [eq.fderiv_eq] at der
  have inj := e.inj u hu
  rw [der] at inj
  intro v w h
  exact inj (congrArg (fderiv ℝ projPt (F u)) h)
end SupportDimension

-- LiftTransitions
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
open scoped Topology
variable {n d k : ℕ} {C : Set (HSpace n)} {v : HChartSpace k}
    {U : Set (HChartSpace k)} {g : HChartSpace k → (Fin (n+1) → ℂ)}

theorem LiftChart.transition (A : LiftChart C d) (lift : HolLiftInto C U g)
    (hv : v ∈ U) (hx : projPt (g v) ∈ A.V) :
    DifferentiableAt ℂ (fun t => A.h (projPt (g t))) v := by
  let F (t) := projPt (g t)
  let a (t) := A.h (F t)
  have lim : Tendsto F (𝓝 v) (𝓝 (F v)) := (lift_c1 lift hv).continuousAt
  have near : ∀ᶠ t in 𝓝 v, F t ∈ C ∩ A.V := by
    filter_upwards [lift.1.mem_nhds hv,lim.eventually (A.op.eventually_mem hx)] with t ht h
    exact ⟨(lift.2.2 _ ht).2,h⟩
  have al : Tendsto a (𝓝 v) (𝓝 (a v)) :=
    (A.cont _ near.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,near⟩)
  obtain ⟨hu,eq⟩ := A.coordinate near.self_of_nhds
  have nz : A.g (a v) ≠ 0 := (A.lift.2.2 _ hu).1
  obtain ⟨i,hi⟩ : ∃ i, A.g (a v) i ≠ 0 := by
    by_contra! zero
    exact nz (funext zero)
  obtain ⟨ng,same⟩ := affinePart_eq (lift.2.2 _ hv).1 nz eq.symm hi
  have reg := complex_c1 A.lift.1 A.lift.2.1 hu
  obtain ⟨G,dG,ret⟩ := immersion_inverse (affinePart_c1 reg hi) (A.affine_injective hu hi)
  have d : DifferentiableAt ℂ G ((affinePart i ∘ g) v) := by
    rw [Function.comp_apply,same]
    exact dG
  have dg := (affinePart_c1 (complex_c1 lift.1 lift.2.1 hv) ng).differentiableAt one_ne_zero
  apply (d.comp v dg).congr_of_eventuallyEq
  have good : ∀ᶠ u in 𝓝 (a v), A.g u i ≠ 0 := (contDiffAt_pi.mp reg i).continuousAt.eventually_ne hi
  filter_upwards [near,lift.1.mem_nhds hv,al.eventually ret,al.eventually good] with t ht hu rt nt
  obtain ⟨atU,s⟩ := A.coordinate ht
  have eq' := (affinePart_eq (lift.2.2 _ hu).1 (A.lift.2.2 _ atU).1 s.symm nt).2
  exact rt.symm.trans (congrArg G eq'.symm)
end SupportDimension

-- JetLinear
namespace SupportDimension
open Module
variable {H F : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

abbrev HyperRow (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] := F →L[ℂ] ℂ

theorem hyper_finrank (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] : finrank ℂ (HyperRow F) = finrank ℂ F := by
  have e : (F →ₗ[ℂ] ℂ) ≃ₗ[ℂ] HyperRow F := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq,Module.finrank_linearMap_self]

def jetTest (y : F) (A : H →L[ℂ] F) : HyperRow F →L[ℂ] HyperRow (ℂ × H) :=
  (augmented y A).precomp ℂ

theorem jetTest_apply (y : F) (A : H →L[ℂ] F) (L : HyperRow F) (v : ℂ × H) :
    jetTest y A L v = L (v.1 • y + A v.2) := rfl
set_option maxHeartbeats 800000 in
def jetOperator : (F × (H →L[ℂ] F)) →L[ℂ] HyperRow F →L[ℂ] HyperRow (ℂ × H) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => jetTest p.1 p.2
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro L
      apply ContinuousLinearMap.ext
      intro v
      simp only [jetTest_apply,Prod.fst_add,Prod.snd_add,ContinuousLinearMap.add_apply,
        smul_add,map_add]
      abel
    map_smul' := by
      intro c x
      apply ContinuousLinearMap.ext
      intro L
      apply ContinuousLinearMap.ext
      intro v
      simp only [jetTest_apply,Prod.smul_fst,Prod.smul_snd,ContinuousLinearMap.smul_apply,
        RingHom.id_apply]
      rw [smul_comm v.1 c,← smul_add,map_smul] }

theorem jetTest_surjective (y : F) (A : H →L[ℂ] F)
    (inj : Function.Injective (augmented y A)) : Function.Surjective (jetTest y A) := by
  let B := (augmented y A).toLinearMap
  let R := B.leftInverse.toContinuousLinearMap
  have fix (x : ℂ × H) : R (augmented y A x) = x :=
    LinearMap.leftInverse_apply_of_inj (f := B) (LinearMap.ker_eq_bot.mpr inj) x
  intro L
  refine ⟨L.comp R,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change L (R (augmented y A x)) = L x
  rw [fix]

theorem jet_kernel (y : F) (A : H →L[ℂ] F) (inj : Function.Injective (augmented y A)) :
    1 + finrank ℂ H + finrank ℂ (LinearMap.ker (jetTest y A).toLinearMap) = finrank ℂ F := by
  have eq := (jetTest y A).toLinearMap.finrank_range_add_finrank_ker
  have top : LinearMap.range (jetTest y A).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (jetTest_surjective y A inj)
  rw [top,finrank_top,hyper_finrank,finrank_prod,finrank_self,hyper_finrank] at eq
  exact eq

theorem jet_zero (y : F) (A : H →L[ℂ] F) (L : HyperRow F) :
    jetTest y A L = 0 ↔ L y = 0 ∧ L.comp A = 0 := by
  constructor
  · intro h
    constructor
    · have e := DFunLike.congr_fun h (1,0)
      simpa only [jetTest_apply,one_smul,map_zero,add_zero,ContinuousLinearMap.zero_apply] using e
    apply ContinuousLinearMap.ext
    intro v
    have e := DFunLike.congr_fun h (0,v)
    simpa only [jetTest_apply,zero_smul,zero_add,ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.comp_apply] using e
  rintro ⟨zero,van⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [jetTest_apply,map_add,map_smul,zero,smul_zero,zero_add]
  exact DFunLike.congr_fun van v.2
end SupportDimension

-- LocalLipschitz
namespace SupportDimension
open Set Filter
open scoped Topology ENNReal

def LipschitzAt {E F : Type} [MetricSpace E] [MetricSpace F] (f : E → F) (x : E) : Prop :=
  ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t
section
variable {E F G : Type} [MetricSpace E] [MetricSpace F] [MetricSpace G]
    {f : E → F} {g : F → G} {h : E → G} {x : E}

theorem LipschitzAt.continuous (l : LipschitzAt f x) : ContinuousAt f x := by
  obtain ⟨_,_,u,lip⟩ := l
  exact lip.continuousOn.continuousAt u

theorem LipschitzAt.comp (lg : LipschitzAt g (f x)) (lf : LipschitzAt f x) :
    LipschitzAt (fun u => g (f u)) x := by
  obtain ⟨A,U,hU,lU⟩ := lg
  obtain ⟨B,V,hV,lV⟩ := lf
  exact ⟨A*B,V ∩ f ⁻¹' U,inter_mem hV (lV.continuousOn.continuousAt hV hU),
    lU.comp (lV.mono inter_subset_left) ((mapsTo_preimage _ _).mono_left inter_subset_right)⟩

theorem LipschitzAt.pair (lf : LipschitzAt f x) (lh : LipschitzAt h x) :
    LipschitzAt (fun u => (f u,h u)) x := by
  obtain ⟨A,U,hU,lU⟩ := lf
  obtain ⟨B,V,hV,lV⟩ := lh
  exact ⟨max A B,U ∩ V,inter_mem hU hV,
    (lU.mono inter_subset_left).prodMk (lV.mono inter_subset_right)⟩

theorem LipschitzAt.image [SecondCountableTopology E] {S : Set E}
    (lf : ∀ x ∈ S, LipschitzAt f x) : dimH (f '' S) ≤ dimH S := by
  apply dimH_image_le_of_locally_lipschitzOn
  intro x hx
  obtain ⟨K,t,ht,l⟩ := lf x hx
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,l⟩
end
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {x : E}

theorem complex_lip (h : ContDiffAt ℂ 1 f x) : LipschitzAt f x :=
  h.exists_lipschitzOnWith
omit [NormedSpace ℂ E] in
theorem lip_c1_comp {g : F → G} (lg : ContDiffAt ℂ 1 g (f x)) (lf : LipschitzAt f x) :
    LipschitzAt (fun u => g (f u)) x :=
  (complex_lip lg).comp lf
omit [NormedSpace ℂ E] in
theorem invertible_open [CompleteSpace F] {T : E → F →L[ℂ] G}
    (cont : ContinuousAt T x) (unit : (T x).IsInvertible) :
    ∀ᶠ u in 𝓝 x, (T u).IsInvertible :=
  cont (ContinuousLinearEquiv.isOpen.mem_nhds unit)
omit [NormedSpace ℂ E] in
theorem lipschitz_inverse [CompleteSpace F] {T : E → F →L[ℂ] G}
    (lip : LipschitzAt T x) (unit : (T x).IsInvertible) :
    LipschitzAt (fun u => (T u).inverse) x :=
  lip_c1_comp unit.contDiffAt_map_inverse lip
omit [NormedSpace ℂ E] in
theorem lip_apply {T : E → F →L[ℂ] G}
    (lip : LipschitzAt T x) (v : LipschitzAt f x) :
    LipschitzAt (fun u => T u (f u)) x := by
  let A (p : (F →L[ℂ] G) × F) := p.1 p.2
  have d : ContDiffAt ℂ 1 A (T x,f x) := contDiffAt_fst.clm_apply contDiffAt_snd
  exact lip_c1_comp (f := fun u => (T u,f u)) (x := x) d (lip.pair v)
end SupportDimension

-- KernelIncidence
namespace SupportDimension
open Set Filter Module
open scoped Topology ENNReal
variable {H F W K R : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup R] [NormedSpace ℂ R] [FiniteDimensional ℂ R]
omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] [FiniteDimensional ℂ W]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ R] in
lemma lip_coordinates (P : F →L[ℂ] K) (Q : W →L[ℂ] R) {D : H → F →L[ℂ] W}
    {x : H} (lip : LipschitzAt D x) :
    LipschitzAt (fun t => P.prod (Q.comp (D t))) x := by
  let A : ((F →L[ℂ] K) × (F →L[ℂ] R)) ≃L[ℂ] (F →L[ℂ] K × R) :=
    ContinuousLinearMap.prodL ℂ
  let f (B : F →L[ℂ] W) := A (P,Q.comp B)
  have h : ContDiffAt ℂ 1 f (D x) :=
    A.contDiff.contDiffAt.comp (D x)
      (contDiffAt_const.prodMk (contDiffAt_const.clm_comp contDiffAt_id))
  exact lip_c1_comp (g := f) (f := D) (x := x) h lip
omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ R] in
lemma lip_kernel_map {T : H → F →L[ℂ] K × R} {p : H × K}
    (lip : LipschitzAt T p.1) (unit : (T p.1).IsInvertible) :
    LipschitzAt (fun s : H × K => (s.1,(T s.1).inverse (s.2,0))) p := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  have l : LipschitzAt Prod.fst p := complex_lip contDiffAt_fst
  refine l.pair (lip_apply (T := fun s : H × K => (T s.1).inverse)
    (f := fun s => (s.2,0)) ?_ ?_)
  · exact (lipschitz_inverse lip unit).comp l
  exact complex_lip (contDiffAt_snd.prodMk contDiffAt_const)

theorem kernel_incidence {U : Set H} {D : H → F →L[ℂ] W} {b : ℕ}
    (lip : ∀ x ∈ U, LipschitzAt D x)
    (bound : ∀ x ∈ U, finrank ℂ H + finrank ℂ (LinearMap.ker (D x).toLinearMap) ≤ b) :
    dimH {p : H × F | p.1 ∈ U ∧ D p.1 p.2 = 0} ≤ ((2*b : ℕ) : ℝ≥0∞) := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  let S := {p : H × F | p.1 ∈ U ∧ D p.1 p.2 = 0}
  by_contra! lt
  obtain ⟨p,hp,large⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH lt
  let K := LinearMap.ker (D p.1).toLinearMap
  let R := LinearMap.range (D p.1).toLinearMap
  let P := splitProjection K
  let Q := splitProjection R
  let T (x : H) := P.prod (Q.comp (D x))
  have unit : (T p.1).IsInvertible := adapted_equiv (D p.1)
  have near := invertible_open (T := T) (lip_coordinates P Q (lip _ hp.1)).continuous unit
  let A := {x ∈ U | (T x).IsInvertible}
  let B := {s : H × K | s.1 ∈ A}
  let f (s : H × K) := (s.1,(T s.1).inverse (s.2,0))
  have low : dimH (f '' B) ≤ ((2*b : ℕ) : ℝ≥0∞) := by
    have hl (s : H × K) (hs : s ∈ B) : LipschitzAt f s :=
      lip_kernel_map (T := T) (lip_coordinates P Q (lip _ hs.1)) hs.2
    apply (LipschitzAt.image hl).trans
    apply (dimH_mono (subset_univ B)).trans
    rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,finrank_prod]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (bound _ hp.1))
  apply (large (f '' B) ?_).not_ge low
  have pre : ∀ᶠ s in 𝓝 p, (T s.1).IsInvertible :=
    (continuousAt_fst (p := p)).eventually near
  filter_upwards [mem_nhdsWithin_of_mem_nhds pre,self_mem_nhdsWithin] with s inv hs
  refine ⟨(s.1,P s.2),⟨hs.1,inv⟩,Prod.ext rfl ?_⟩
  apply inv.inverse_apply_eq.mpr
  exact Prod.ext rfl (by change (0 : R) = Q (D s.1 s.2); rw [hs.2,map_zero])

theorem bad_parameters {U : Set H} {D : H → F →L[ℂ] W} {b : ℕ}
    (lip : ∀ x ∈ U, LipschitzAt D x)
    (bound : ∀ x ∈ U, finrank ℂ H + finrank ℂ (LinearMap.ker (D x).toLinearMap) ≤ b) :
    dimH {L : F | ∃ x ∈ U, D x L = 0} ≤ ((2*b : ℕ) : ℝ≥0∞) := by
  let S := {p : H × F | p.1 ∈ U ∧ D p.1 p.2 = 0}
  have sub : {L : F | ∃ x ∈ U, D x L = 0} ⊆ Prod.snd '' S := by
    rintro L ⟨x,hx,h⟩
    exact ⟨(x,L),⟨hx,h⟩,rfl⟩
  exact (dimH_mono sub).trans
    (((ContinuousLinearMap.snd ℂ H F).lipschitz.dimH_image_le S).trans (kernel_incidence lip bound))
end SupportDimension

-- JetTransfer
namespace SupportDimension
open Set Filter
open scoped Topology

theorem linear_lip {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] Y) (x : X) :
    LipschitzAt T x := T.lipschitz.locallyLipschitz x
variable {H F : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem jet_lip {g : H → F} {u : H}
    (hl : LipschitzAt g u) (hd : LipschitzAt (fderiv ℂ g) u) :
    LipschitzAt (fun t => jetTest (g t) (fderiv ℂ g t)) u := by
  let J := jetOperator (F := F) (H := H)
  have lip := linear_lip (X := F × (H →L[ℂ] F))
    (Y := HyperRow F →L[ℂ] HyperRow (ℂ × H)) J (g u, fderiv ℂ g u)
  exact LipschitzAt.comp (f := fun t => (g t,fderiv ℂ g t)) (x := u)
    (g := J) lip (hl.pair hd)
end SupportDimension

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Module
open scoped ENNReal Topology
variable {n m d e : ℕ} {B C : Set (HSpace n)}
  {f : HSpace n → HSpace m} {P : LiftChart C d} {x : HChartSpace d}

abbrev Row (m : ℕ) := HyperRow (HomVec m)

def LiftGerm (P : LiftChart C d) (f : HSpace n → HSpace m) (x : HChartSpace d)
    (h : HChartSpace d → HomVec m) : Prop :=
  ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ h y ∧ h y ≠ 0 ∧ projPt (h y) = f (projPt (P.g y))

def Immersed (B : Set (HSpace n)) (f : HSpace n → HSpace m) : Prop :=
  ∀ {C : Set (HSpace n)} {d : ℕ}, C ⊆ B → ∀ P : LiftChart C d, ∀ x ∈ P.U,
    ∃ h, LiftGerm P f x h ∧ ∀ᶠ y in 𝓝 x, Function.Injective (augmented (h y) (fderiv ℂ h y))

def GoodRow (C : Set (HSpace n)) (d : ℕ) (f : HSpace n → HSpace m) (L : Row m) : Prop :=
  ∀ p ∈ C, ∃ (P : LiftChart C d) (h : HChartSpace d → HomVec m),
    p ∈ P.V ∧ LiftGerm P f (P.h p) h ∧
    (L (h (P.h p)) = 0 → L.comp (fderiv ℂ h (P.h p)) ≠ 0)

theorem row_bad {U : Set (HChartSpace d)} {h : HChartSpace d → HomVec m}
    (op : IsOpen U) (diff : DifferentiableOn ℂ h U)
    (inj : ∀ y ∈ U, Function.Injective (augmented (h y) (fderiv ℂ h y))) :
    dimH {L : Row m | ∃ y ∈ U, jetTest (h y) (fderiv ℂ h y) L = 0} ≤
      ((2*m : ℕ) : ℝ≥0∞) := by
  let D (y : HChartSpace d) := jetTest (h y) (fderiv ℂ h y)
  refine bad_parameters (D := D) (U := U) ?_ ?_
  · intro y hy
    have l := complex_lip (complex_c1 op diff hy)
    obtain ⟨r,hr,_,K,lip⟩ := complex_derivative_lipschitz op diff hy
    have l' : LipschitzAt (fderiv ℂ h) y := ⟨K,_,Metric.closedBall_mem_nhds y hr,lip⟩
    exact jet_lip l l'
  intro y hy
  have e := jet_kernel _ _ (inj _ hy)
  rw [show finrank ℂ (HomVec m) = m+1 by rw [Module.finrank_pi,Fintype.card_fin]] at e
  unfold D
  omega

theorem Immersed.bad_dim (imm : Immersed B f) (sub : C ⊆ B) (ch : HasCharts C d) :
    dimH {L : Row m | ¬ GoodRow C d f L} ≤ ((2*m : ℕ) : ℝ≥0∞) := by
  classical
  have local_data (p) (hp : p ∈ C) :
      ∃ (V : Set (HSpace n)) (K : Set (Row m)), V ∈ 𝓝[C] p ∧
        dimH K ≤ ((2*m : ℕ) : ℝ≥0∞) ∧ ∀ L ∉ K, ∀ q ∈ V,
          ∃ (P : LiftChart C d) (h : HChartSpace d → HomVec m),
            q ∈ P.V ∧ LiftGerm P f (P.h q) h ∧
            (L (h (P.h q)) = 0 → L.comp (fderiv ℂ h (P.h q)) ≠ 0) := by
    obtain ⟨P,mem⟩ := ch p hp
    obtain ⟨hx,_⟩ := P.coordinate ⟨hp,mem⟩
    obtain ⟨h,hg,hj⟩ := imm sub P _ hx
    unfold LiftGerm at hg
    obtain ⟨U,good,op,near⟩ := _root_.mem_nhds_iff.mp (Filter.Eventually.and hg hj)
    have diff : DifferentiableOn ℂ h U := fun y hy => (good hy).1.1.differentiableWithinAt
    have bad := row_bad op diff (fun _ hy => (good hy).2)
    have w : C ∩ P.V ∈ 𝓝[C] p := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (P.op.mem_nhds mem))
    have ev : ∀ᶠ q in 𝓝[C] p, q ∈ C ∩ P.V ∧ P.h q ∈ U := by
      have t : Tendsto (fun q : HSpace n => q) (𝓝[C] p) (𝓝[C ∩ P.V] p) :=
        tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,w⟩
      exact inter_mem w (((P.cont p ⟨hp,mem⟩).tendsto.comp t) (op.mem_nhds near))
    refine ⟨{q | q ∈ C ∩ P.V ∧ P.h q ∈ U},_,ev,bad,?_⟩
    intro L ok q hq
    refine ⟨P,h,hq.1.2,?_,?_⟩
    · exact eventually_of_mem (op.mem_nhds hq.2) fun y hy => (good hy).1
    intro zero van
    exact ok ⟨_,hq.2,(jet_zero _ _ _).mpr ⟨zero,van⟩⟩
  choose! V K near low good using local_data
  obtain ⟨I,inc,ct,cov⟩ := TopologicalSpace.countable_cover_nhdsWithin near
  have s : {L : Row m | ¬ GoodRow C d f L} ⊆ ⋃ i ∈ I, K i := by
    intro L bad
    by_contra out
    apply bad
    intro p hp
    obtain ⟨i,hi,hp'⟩ := mem_iUnion₂.mp (cov hp)
    exact good i (inc hi) L (fun a => out (mem_iUnion₂.mpr ⟨i,hi,a⟩)) p hp'
  apply (dimH_mono s).trans
  rw [dimH_bUnion ct]
  exact iSup₂_le fun i hi => low _ (inc hi)

theorem Immersed.simultaneous (imm : Immersed B f) {ι : Type} [Countable ι]
    (Z : ι → Set (HSpace n)) (D : ι → ℕ)
    (sub : ∀ i, Z i ⊆ B) (ch : ∀ i, HasCharts (Z i) (D i)) :
    ∃ L : Row m, ∀ i, GoodRow (Z i) (D i) f L := by
  classical
  by_contra bad
  have s : univ ⊆ ⋃ i, {L : Row m | ¬ GoodRow (Z i) (D i) f L} := by
    intro L _
    by_contra t
    exact bad ⟨L,fun i => Classical.byContradiction fun a => t (mem_iUnion.mpr ⟨i,a⟩)⟩
  have le : dimH (univ : Set (Row m)) ≤ ((2*m : ℕ) : ℝ≥0∞) := by
    apply (dimH_mono s).trans
    rw [dimH_iUnion]
    exact iSup_le fun i => imm.bad_dim (sub i) (ch i)
  rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,hyper_finrank,
    Module.finrank_pi,Fintype.card_fin] at le
  have : 2*(m+1) ≤ 2*m := Nat.cast_le.mp le
  omega
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Module
open scoped Topology
variable {n m d c e : ℕ} {B C Y : Set (HSpace n)}
  {f : HSpace n → HSpace m} {P : LiftChart C d} {x : HChartSpace d}
  {F : Fin (m+1) → ConePoly n}

theorem Residual.germ (h : Residual B Y c F f) (sub : C ⊆ B) (mem : x ∈ P.U) :
    ∃ g, LiftGerm P f x g := by
  let a (y) := projPt (P.g y)
  have lift : HolLiftInto B P.U P.g :=
    ⟨P.lift.1,P.lift.2.1,fun y hy => ⟨(P.lift.2.2 y hy).1, sub (P.lift.2.2 y hy).2⟩⟩
  obtain ⟨D,g,hg,eq⟩ := h _ (lift.2.2 _ mem).2
  unfold LocallyDivides at hg
  let u (y) := D.P.h (a y)
  have du : DifferentiableAt ℂ u x := D.P.transition lift mem D.hit
  have cont : ContinuousAt a x := (lift_c1 lift mem).continuousAt
  refine ⟨g ∘ u,?_⟩
  have hit : ∀ᶠ y in 𝓝 x, a y ∈ D.P.V := cont.eventually (D.P.op.eventually_mem D.hit)
  filter_upwards [hit,P.lift.1.mem_nhds mem,du.continuousAt.eventually (hg.and eq)] with y hy my gy
  obtain ⟨_,r⟩ := D.P.coordinate ⟨(lift.2.2 _ my).2,hy⟩
  exact ⟨gy.1.1.comp y (D.P.transition lift my hy),gy.1.2.1,gy.2.trans (congrArg f r)⟩

def frameSize (n m : ℕ) := (m+1)*((n+1)*(n+1))-1

def frameIdx (n m : ℕ) : Fin (frameSize n m+1) ≃ Fin (m+1) × Fin (n+1) × Fin (n+1) :=
  Fintype.equivOfCardEq (by
    refine (Fintype.card_fin _).trans ?_
    simp only [Fintype.card_prod,Fintype.card_fin,frameSize]
    have pos : 1 ≤ (m+1)*((n+1)*(n+1)) := Nat.succ_le_of_lt (by positivity)
    exact Nat.sub_add_cancel pos)

def twist (e : ℕ) (z : HomVec n) (a : HomVec m) : HomVec (frameSize n m) :=
  fun i => a (frameIdx n m i).1 * (z (frameIdx n m i).2.1)^(e-1) * z (frameIdx n m i).2.2

def slice (i : Fin (m+1)) (j : Fin (n+1)) : HomVec (frameSize n m) →L[ℂ] HomVec n :=
  ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj ((frameIdx n m).symm (i,j,l))

lemma slice_twist (z : HomVec n) (a : HomVec m) (i : Fin (m+1)) (j : Fin (n+1)) :
    slice i j (twist e z a) = (a i * (z j)^(e-1)) • z := by
  funext l
  change twist e z a ((frameIdx n m).symm (i,j,l)) = _
  simp [twist]

lemma twist_ne {z : HomVec n} {a : HomVec m} (nz : z ≠ 0) (na : a ≠ 0) :
    twist e z a ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp na
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  intro h
  have t := slice_twist (e := e) z a i j
  rw [h,map_zero] at t
  exact smul_ne_zero (mul_ne_zero hi (pow_ne_zero _ hj)) nz t.symm

theorem twist_diff {u : HChartSpace d → HomVec n} {v : HChartSpace d → HomVec m}
    (du : DifferentiableAt ℂ u x) (dv : DifferentiableAt ℂ v x) :
    DifferentiableAt ℂ (fun t => twist e (u t) (v t)) x := by
  apply differentiableAt_pi.mpr
  intro l
  let w := frameIdx n m l
  exact ((differentiableAt_pi.mp dv w.1).mul
    ((differentiableAt_pi.mp du w.2.1).pow _)).mul (differentiableAt_pi.mp du w.2.2)

def rep (p : HSpace n) : HomVec n := by
  classical
  exact if h : ∃ z : HomVec n, z ≠ 0 ∧ projPt z = p then h.choose else 0

lemma rep_proj {z : HomVec n} (nz : z ≠ 0) :
    rep (projPt z) ≠ 0 ∧ projPt (rep (projPt z)) = projPt z := by
  have h : ∃ a : HomVec n, a ≠ 0 ∧ projPt a = projPt z := ⟨z,nz,rfl⟩
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

def amplify (e : ℕ) (f : HSpace n → HSpace m) (p : HSpace n) : HSpace (frameSize n m) :=
  projPt (twist e (rep p) (rep (f p)))

lemma amplify_eq {z : HomVec n} {a : HomVec m} (nz : z ≠ 0) (na : a ≠ 0)
    (eq : projPt a = f (projPt z)) :
    projPt (twist e z a) = amplify e f (projPt z) := by
  unfold amplify
  rw [← eq]
  obtain ⟨s,ns,e1⟩ := Facts.exists_smul_of_projPt_eq (rep_proj nz).1 nz (rep_proj nz).2
  obtain ⟨t,nt,e2⟩ := Facts.exists_smul_of_projPt_eq (rep_proj na).1 na (rep_proj na).2
  have scale : twist e (s • z) (t • a) = (t*s^(e-1)*s) • twist e z a := by
    funext i
    simp only [twist,Pi.smul_apply,smul_eq_mul,mul_pow]
    ring
  rw [e1,e2,scale,projPt_smul _ (mul_ne_zero (mul_ne_zero nt (pow_ne_zero _ ns)) ns)]
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Module
open scoped Topology
variable {n m d c e : ℕ} {B C Y : Set (HSpace n)}
  {f : HSpace n → HSpace m} {P : LiftChart C d} {x : HChartSpace d}
  {F : Fin (m+1) → ConePoly n}

theorem aug_comp {W : HChartSpace d → HomVec m} (T : HomVec m →L[ℂ] HomVec n)
    (dw : DifferentiableAt ℂ W x)
    (inj : Function.Injective (augmented (T (W x)) (fderiv ℂ (T ∘ W) x))) :
    Function.Injective (augmented (W x) (fderiv ℂ W x)) := by
  rw [fderiv_comp x T.differentiableAt dw,T.fderiv] at inj
  intro a b eq
  apply inj
  have e := congrArg T eq
  simpa only [augmented_apply,map_add,map_smul,ContinuousLinearMap.comp_apply] using e

theorem twist_inj {a : HChartSpace d → HomVec m} (mem : x ∈ P.U)
    (da : DifferentiableAt ℂ a x) (na : a x ≠ 0) :
    Function.Injective (augmented (twist e (P.g x) (a x))
      (fderiv ℂ (fun y => twist e (P.g y) (a y)) x)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp na
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (P.lift.2.2 _ mem).1
  let W (y) := twist e (P.g y) (a y)
  let r (y) := a y i * P.g y j ^ (e-1)
  have nr : r x ≠ 0 := mul_ne_zero hi (pow_ne_zero _ hj)
  have dg := P.lift.2.1.differentiableAt (P.lift.1.mem_nhds mem)
  have dr : DifferentiableAt ℂ r x := (differentiableAt_pi.mp da i).mul
    ((differentiableAt_pi.mp dg j).pow _)
  have dw : DifferentiableAt ℂ W x := twist_diff dg da
  apply aug_comp (W := W) (slice i j) dw
  have e1 : (slice i j ∘ W) x ≠ 0 := by
    change slice i j (twist e (P.g x) (a x)) ≠ 0
    rw [slice_twist]
    exact smul_ne_zero nr (P.lift.2.2 _ mem).1
  have e2 : (fun y => projPt ((slice i j ∘ W) y)) =ᶠ[𝓝 x] fun y => projPt (P.g y) := by
    filter_upwards [dr.continuousAt.eventually_ne nr] with y hy
    change projPt (slice i j (twist e (P.g y) (a y))) = _
    rw [slice_twist]
    exact projPt_smul _ hy
  apply augmented_injective (g := slice i j ∘ W) e1
    ((slice i j).differentiableAt.comp x dw)
  rw [e2.fderiv_eq]
  exact P.inj _ mem

theorem Residual.immersed (h : Residual B Y c F f) (e : ℕ) :
    Immersed B (amplify e f) := by
  intro C d sub P x mem
  obtain ⟨g,hg⟩ := h.germ sub (P := P) mem
  unfold LiftGerm at hg
  refine ⟨fun y => twist e (P.g y) (g y),?_,?_⟩
  · unfold LiftGerm
    filter_upwards [hg,P.lift.1.mem_nhds mem] with y hy my
    have dg := P.lift.2.1.differentiableAt (P.lift.1.mem_nhds my)
    exact ⟨twist_diff dg hy.1,twist_ne (P.lift.2.2 _ my).1 hy.2.1,
      amplify_eq (P.lift.2.2 _ my).1 hy.2.1 hy.2.2⟩
  filter_upwards [hg,P.lift.1.mem_nhds mem] with y hy my
  exact twist_inj my hy.1 hy.2.1
end SmallHodge.Normal

namespace SupportDimension
open Set Filter
open scoped Topology

lemma injective_of_local_section {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {P : F → E} {x : E} (dg : DifferentiableAt ℝ g x)
    (dP : DifferentiableAt ℝ P (g x)) (ret : ∀ᶠ u in 𝓝 x, P (g u) = u) :
    Function.Injective (fderiv ℝ g x) := by
  have h : HasFDerivAt (fun v => P (g v)) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq ret
  have eq := (dP.hasFDerivAt.comp x dg.hasFDerivAt).unique h
  exact Function.LeftInverse.injective
    (show Function.LeftInverse (fderiv ℝ P (g x)) (fderiv ℝ g x) from
      fun v => DFunLike.congr_fun eq v)
variable {d : ℕ}

structure LevelPatch (F : (Fin (d+1) → ℂ) → ℂ)
    (U : Set (Fin (d+1) → ℂ)) (u : Fin (d+1) → ℂ) where
  B : Set (Fin (d+1) → ℂ)
  I : Set (Fin d → ℂ)
  p : (Fin d → ℂ) → (Fin (d+1) → ℂ)
  P : (Fin (d+1) → ℂ) →L[ℂ] (Fin d → ℂ)
  op : IsOpen B
  sub : B ⊆ U
  mem : u ∈ B
  oi : IsOpen I
  diff : DifferentiableOn ℂ p I
  hit : ∀ t ∈ I, p t ∈ B ∧ F (p t) = 0
  left : ∀ t ∈ I, P (p t) = t
  right : ∀ v ∈ B, F v = 0 → P v ∈ I ∧ p (P v) = v

theorem LevelPatch.inj {F : (Fin (d+1) → ℂ) → ℂ}
    {U : Set (Fin (d+1) → ℂ)} {u : Fin (d+1) → ℂ}
    (A : LevelPatch F U u) {t} (ht : t ∈ A.I) : Function.Injective (fderiv ℝ A.p t) := by
  apply injective_of_local_section (P := A.P)
    ((A.diff.differentiableAt (A.oi.mem_nhds ht)).restrictScalars ℝ)
    (A.P.differentiableAt.restrictScalars ℝ)
  filter_upwards [A.oi.mem_nhds ht] with v hv
  exact A.left _ hv

theorem level_patch {F : (Fin (d+1) → ℂ) → ℂ} {u : Fin (d+1) → ℂ}
    {U : Set (Fin (d+1) → ℂ)} (op : IsOpen U) (hu : u ∈ U)
    (zero : F u = 0) (smooth : ContDiffAt ℂ 1 F u) (nz : fderiv ℂ F u ≠ 0) :
    Nonempty (LevelPatch F U u) := by
  obtain ⟨P,G,_,dG,rG,lG⟩ := level_inverse smooth nz
  let T (v : Fin (d+1) → ℂ) := (P v,F v)
  obtain ⟨O,good,oo,ot⟩ := eventually_nhds_iff.mp
    (rG.and (dG.eventually (by simp)))
  have cont : ContinuousAt T u := P.continuous.continuousAt.prodMk smooth.continuousAt
  have near : ∀ᶠ v in 𝓝 u, v ∈ U ∧ G (T v) = v ∧ T v ∈ O :=
    (eventually_mem_set.mpr (op.mem_nhds hu)).and
      (lG.and (eventually_mem_set.mpr (cont (oo.mem_nhds ot))))
  obtain ⟨B,ok,ob,ub⟩ := eventually_nhds_iff.mp near
  let J (x : Fin d → ℂ) := (x,(0 : ℂ))
  let I := J ⁻¹' (O ∩ G ⁻¹' B)
  have cg : ContinuousOn G O := fun z hz => (good z hz).2.continuousAt.continuousWithinAt
  have cj : Continuous J := continuous_id.prodMk continuous_const
  have oi : IsOpen I := (cg.isOpen_inter_preimage oo ob).preimage cj
  have dj : Differentiable ℂ J := differentiable_id.prodMk (differentiable_const _)
  refine ⟨⟨B,I,G ∘ J,P,ob,fun _ hv => (ok _ hv).1,ub,oi,?_,?_,?_,?_⟩⟩
  · intro t ht
    exact (((good (J t) ht.1).2.differentiableAt one_ne_zero).comp t (dj t)).differentiableWithinAt
  · intro t ht
    exact ⟨ht.2,congrArg Prod.snd (good (J t) ht.1).1⟩
  · intro t ht
    exact congrArg Prod.fst (good (J t) ht.1).1
  intro v hv h
  have j : J (P v) = T v := by unfold J T; rw [h]
  have eq := (congrArg G j).trans (ok v hv).2.1
  exact ⟨⟨j.symm ▸ (ok v hv).2.2,show G (J (P v)) ∈ B by rw [eq]; exact hv⟩,eq⟩
end SupportDimension

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Module
open scoped Topology
variable {n m d c e : ℕ} {B C D : Set (HSpace n)}
  {f : HSpace n → HSpace m} {P : LiftChart C d} {x : HChartSpace d}
  {L : Row m}

theorem slice_at (A : LiftChart C (d+1)) {u : HChartSpace (d+1)}
    {U : Set (HChartSpace (d+1))} {F : HChartSpace (d+1) → ℂ}
    (op : IsOpen U) (sub : U ⊆ A.U) (hu : u ∈ U)
    (hit : ∀ v ∈ U, F v = 0 ↔ projPt (A.g v) ∈ D)
    (zero : F u = 0) (smooth : ContDiffAt ℂ 1 F u) (ne : fderiv ℂ F u ≠ 0) :
    ∃ R : LiftChart (C ∩ D) d, projPt (A.g u) ∈ R.V := by
  obtain ⟨G⟩ := level_patch op hu zero smooth ne
  let f (v) := projPt (A.g v)
  obtain ⟨W,ow,eq⟩ := A.relative_open G.op (G.sub.trans sub)
  have through : f u ∈ W :=
    (show f u ∈ C ∩ W by rw [← eq]; exact ⟨u,G.mem,rfl⟩).2
  have gw : MapsTo G.p G.I A.U := fun t ht => sub (G.sub (G.hit _ ht).1)
  have lift : HolLiftInto ((C ∩ D)) G.I (A.g ∘ G.p) := by
    refine ⟨G.oi,A.lift.2.1.comp G.diff gw,?_⟩
    intro t ht
    have cone : A.g (G.p t) ∈ coneOf C := A.lift.2.2 _ (gw ht)
    exact ⟨cone.1,cone.2,(hit _ (G.sub (G.hit _ ht).1)).mp (G.hit t ht).2⟩
  have image : (fun t => f (G.p t)) '' G.I = (C ∩ D) ∩ W := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨(lift.2.2 t ht).2,?_⟩
      exact (show f (G.p t) ∈ C ∩ W by
        rw [← eq]; exact ⟨_,(G.hit t ht).1,rfl⟩).2
    rintro ⟨hx,wx⟩
    obtain ⟨v,hv,rfl⟩ := (show x ∈ f '' G.B by rw [show f '' G.B = C ∩ W from eq]; exact ⟨hx.1,wx⟩)
    have z : F v = 0 := (hit _ (G.sub hv)).mpr hx.2
    obtain ⟨hit,back⟩ := G.right v hv z
    exact ⟨_,hit,congrArg f back⟩
  have incl : (C ∩ D) ∩ W ⊆ C ∩ A.V := by
    rw [← image,← A.image]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,gw ht,rfl⟩
  have co : ContinuousOn (G.P ∘ A.h) ((C ∩ D) ∩ W) :=
    G.P.continuous.comp_continuousOn (A.cont.mono incl)
  refine ⟨⟨G.I,W,A.g ∘ G.p,G.P ∘ A.h,lift,ow,image,co,?_,?_⟩,through⟩
  · intro t ht
    change G.P (A.h (projPt (A.g (G.p t)))) = t
    rw [A.ret _ (gw ht),G.left _ ht]
  intro t ht
  have dg := ((G.diff.differentiableAt (G.oi.mem_nhds ht)).restrictScalars ℝ).hasFDerivAt
  have df := ((lift_c1 A.lift (gw ht)).differentiableAt one_ne_zero).hasFDerivAt
  change Function.Injective (fderiv ℝ (f ∘ G.p) t)
  have chain : fderiv ℝ (f ∘ G.p) t = (fderiv ℝ f (G.p t)).comp (fderiv ℝ G.p t) :=
    (df.comp t dg).fderiv
  rw [chain]
  exact (A.inj _ (gw ht)).comp (G.inj ht)

def rowSet (f : HSpace n → HSpace m) (L : Row m) := {p | L (rep (f p)) = 0}

lemma rowSet_iff {p : HSpace n} {a : HomVec m} (na : a ≠ 0) (eq : projPt a = f p) :
    p ∈ rowSet f L ↔ L a = 0 := by
  change L (rep (f p)) = 0 ↔ _
  rw [← eq]
  obtain ⟨t,nt,e⟩ := Facts.exists_smul_of_projPt_eq (rep_proj na).1 na (rep_proj na).2
  rw [e,map_smul,smul_eq_zero]
  exact or_iff_right nt

theorem GoodRow.sliced (good : GoodRow C (d+1) f L) :
    HasCharts (C ∩ rowSet f L) d := by
  intro p hp
  obtain ⟨P,h,v,hg,nz⟩ := good p hp.1
  obtain ⟨mem,eq⟩ := P.coordinate ⟨hp.1,v⟩
  unfold LiftGerm at hg
  obtain ⟨U,hit,op,near⟩ := _root_.mem_nhds_iff.mp
    (Filter.Eventually.and (P.lift.1.eventually_mem mem) hg)
  have hsub : U ⊆ P.U := fun y hy => (hit hy).1
  have diff : DifferentiableOn ℂ h U := fun y hy => (hit hy).2.1.differentiableWithinAt
  have zero : L (h (P.h p)) = 0 :=
    (rowSet_iff hg.self_of_nhds.2.1 hg.self_of_nhds.2.2).mp (by rw [eq]; exact hp.2)
  have smooth : ContDiffAt ℂ 1 (L ∘ h) (P.h p) :=
    L.contDiff.contDiffAt.comp _ (complex_c1 op diff near)
  have ne : fderiv ℂ (L ∘ h) (P.h p) ≠ 0 := by
    rw [(L.hasFDerivAt.comp _ hg.self_of_nhds.1.hasFDerivAt).fderiv]
    exact nz zero
  rw [← eq]
  exact slice_at P op hsub near (fun v hv =>
    (rowSet_iff (L := L) (hit hv).2.2.1 (hit hv).2.2.2).symm) zero smooth ne

theorem GoodRow.empty (good : GoodRow C 0 f L) :
    C ∩ rowSet f L = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨P,h,v,hg,nz⟩ := good p hp.1
  obtain ⟨mem,eq⟩ := P.coordinate ⟨hp.1,v⟩
  unfold LiftGerm at hg
  have zero : L (h (P.h p)) = 0 :=
    (rowSet_iff hg.self_of_nhds.2.1 hg.self_of_nhds.2.2).mp (by rw [eq]; exact hp.2)
  apply nz zero
  apply ContinuousLinearMap.ext
  intro w
  rw [Subsingleton.elim w 0,map_zero,map_zero]

theorem GoodRow.drop (good : GoodRow C d f L) (p : HSpace n) (hp : p ∈ C ∩ rowSet f L) :
    0 < d ∧ HasCharts (C ∩ rowSet f L) (d-1) := by
  cases d with
  | zero =>
    rw [good.empty] at hp
    contradiction
  | succ d => exact ⟨Nat.succ_pos d,good.sliced⟩
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n m d r : ℕ} {C B : Set (HSpace n)}
  {f : HSpace n → HSpace m} {P : LiftChart C d} {x : HChartSpace d}
  {a b : HChartSpace d → HomVec m} {L : Row m}

lemma scale_germ (da : DifferentiableAt ℂ a x) (db : DifferentiableAt ℂ b x)
    (eq : ∀ᶠ y in 𝓝 x, a y ≠ 0 ∧ b y ≠ 0 ∧ projPt (a y) = projPt (b y)) :
    ∃ t : HChartSpace d → ℂ, DifferentiableAt ℂ t x ∧ t x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, a y = t y • b y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp eq.self_of_nhds.2.1
  change b x i ≠ 0 at hi
  let t (y) := a y i / b y i
  have dt : DifferentiableAt ℂ t x :=
    by
      simp only [t,div_eq_mul_inv]
      exact (differentiableAt_pi.mp da i).mul ((differentiableAt_pi.mp db i).inv hi)
  have e : ∀ᶠ y in 𝓝 x, a y = t y • b y := by
    filter_upwards [eq,(differentiableAt_pi.mp db i).continuousAt.eventually_ne hi] with y hy ny
    obtain ⟨s,ns,h⟩ := Facts.exists_smul_of_projPt_eq hy.1 hy.2.1 hy.2.2
    have ts : t y = s := by
      unfold t
      rw [h,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ ny]
    rw [ts,h]
  refine ⟨t,dt,?_,e⟩
  intro z
  have na := eq.self_of_nhds.1
  exact na (e.self_of_nhds.trans (by rw [z,zero_smul]))

lemma jet_transfer (da : DifferentiableAt ℂ a x) (db : DifferentiableAt ℂ b x)
    (eq : ∀ᶠ y in 𝓝 x, a y ≠ 0 ∧ b y ≠ 0 ∧ projPt (a y) = projPt (b y))
    (z : L (b x) = 0) (dz : fderiv ℂ (L ∘ b) x = 0) :
    L (a x) = 0 ∧ L.comp (fderiv ℂ a x) = 0 := by
  obtain ⟨t,dt,_,same⟩ := scale_germ da db eq
  have e : L ∘ a =ᶠ[𝓝 x] fun y => t y * (L ∘ b) y := by
    filter_upwards [same] with y hy
    simp only [Function.comp_apply,hy,map_smul,smul_eq_mul]
  constructor
  · rw [same.self_of_nhds,map_smul,z,smul_zero]
  have der := (L.hasFDerivAt.comp x da.hasFDerivAt).fderiv
  rw [← der,e.fderiv_eq,fderiv_fun_mul dt (L.differentiableAt.comp x db),dz,Function.comp_apply,z]
  ext v
  simp

theorem GoodRow.differential (good : GoodRow C d f L) (mem : x ∈ P.U)
    (hg : LiftGerm P f x b) (zero : L (b x) = 0) :
    fderiv ℂ (L ∘ b) x ≠ 0 := by
  let p := projPt (P.g x)
  obtain ⟨A,h,v,hh,nz⟩ := good p (P.lift.2.2 _ mem).2
  let u := A.h p
  obtain ⟨hu,eq⟩ := A.coordinate ⟨(P.lift.2.2 _ mem).2,v⟩
  have pm : p ∈ P.V :=
    (P.image.subset (show p ∈ (fun y => projPt (P.g y)) '' P.U from ⟨x,mem,rfl⟩)).2
  let γ (y) := P.h (projPt (A.g y))
  have du : DifferentiableAt ℂ γ u :=
    P.transition A.lift hu (by rw [eq]; exact pm)
  have ce : γ u = x := by
    unfold γ u
    rw [eq]
    exact P.ret _ mem
  unfold LiftGerm at hh hg
  have eg : ∀ᶠ y in 𝓝 u, DifferentiableAt ℂ b (γ y) ∧ b (γ y) ≠ 0 ∧
      projPt (b (γ y)) = f (projPt (P.g (γ y))) :=
    (show Tendsto γ (𝓝 u) (𝓝 x) from ce ▸ du.continuousAt.tendsto).eventually hg
  have agree : ∀ᶠ y in 𝓝 u, h y ≠ 0 ∧ (b ∘ γ) y ≠ 0 ∧ projPt (h y) = projPt ((b ∘ γ) y) := by
    have near : ∀ᶠ y in 𝓝 u, projPt (A.g y) ∈ P.V :=
      (lift_c1 A.lift hu).continuousAt.eventually (P.op.eventually_mem (by change projPt (A.g u) ∈ P.V; rw [show projPt (A.g u) = p from eq]; exact pm))
    filter_upwards [A.lift.1.mem_nhds hu,hh,near,eg] with y hy mh hv mb
    have e := (P.coordinate ⟨(A.lift.2.2 _ hy).2,hv⟩).2
    exact ⟨mh.2.1,mb.2.1,mh.2.2.trans ((congrArg f e).symm.trans mb.2.2.symm)⟩
  intro bad
  have z : L ((b ∘ γ) u) = 0 := by rw [Function.comp_apply,ce,zero]
  have dz : fderiv ℂ (L ∘ (b ∘ γ)) u = 0 := by
    change fderiv ℂ ((L ∘ b) ∘ γ) u = 0
    rw [fderiv_comp u (L.differentiableAt.comp _ eg.self_of_nhds.1) du,ce,bad]
    ext w
    simp
  obtain ⟨z',d'⟩ := jet_transfer hh.self_of_nhds.1 (eg.self_of_nhds.1.comp u du) agree z dz
  exact nz z' d'
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n m d r : ℕ} {C B : Set (HSpace n)}
  {f : HSpace n → HSpace m} {P : LiftChart B d} {x : HChartSpace d}
  {g : HChartSpace d → HomVec m} {L : Row m}

def Along (P : LiftChart B d) (x : HChartSpace d) (C : Set (HSpace n))
    (v : HChartSpace d) : Prop :=
  ∀ σ : HChartSpace d → ℂ, DifferentiableAt ℂ σ x →
    (∀ᶠ y in 𝓝 x, projPt (P.g y) ∈ C → σ y = 0) → fderiv ℂ σ x v = 0

theorem GoodRow.along (good : GoodRow C r f L) (sub : C ⊆ B)
    (mem : x ∈ P.U) (hx : projPt (P.g x) ∈ C)
    (hg : LiftGerm P f x g) (z : L (g x) = 0) :
    ∃ v, Along P x C v ∧ fderiv ℂ (L ∘ g) x v ≠ 0 := by
  let p := projPt (P.g x)
  obtain ⟨A,h,uA,_⟩ := good _ hx
  let u := A.h p
  obtain ⟨hu,ep⟩ := A.coordinate ⟨hx,uA⟩
  let φ (y) := projPt (A.g y)
  let γ (y) := P.h (φ y)
  have lv : HolLiftInto B A.U A.g :=
    ⟨A.lift.1,A.lift.2.1,fun y hy => ⟨(A.lift.2.2 y hy).1,sub (A.lift.2.2 y hy).2⟩⟩
  have pm : p ∈ P.V :=
    (P.image.subset (show p ∈ (fun y => projPt (P.g y)) '' P.U from ⟨x,mem,rfl⟩)).2
  have v0 : φ u ∈ P.V := by unfold φ u; rw [ep]; exact pm
  have dg : DifferentiableAt ℂ γ u := P.transition lv hu v0
  have cx : γ u = x := by
    unfold γ φ u
    rw [ep]
    exact P.ret _ mem
  have lim : Tendsto γ (𝓝 u) (𝓝 x) := by rw [← cx]; exact dg.continuousAt
  have hit : ∀ᶠ y in 𝓝 u, DifferentiableAt ℂ γ y ∧ φ y ∈ C ∧ projPt (P.g (γ y)) = φ y := by
    have co : ContinuousAt φ u := (lift_c1 A.lift hu).continuousAt
    filter_upwards [A.lift.1.mem_nhds hu,co.eventually (P.op.eventually_mem v0)] with y hy wy
    exact ⟨P.transition lv hy wy,(A.lift.2.2 _ hy).2,(P.coordinate ⟨(lv.2.2 _ hy).2,wy⟩).2⟩
  unfold LiftGerm at hg
  have comp : LiftGerm A f u (g ∘ γ) := by
    unfold LiftGerm
    filter_upwards [lim.eventually hg,hit] with y gy hy
    exact ⟨gy.1.comp _ hy.1,gy.2.1,gy.2.2.trans (congrArg f hy.2.2)⟩
  have ne := good.differential hu comp (by rw [Function.comp_apply,cx]; exact z)
  change fderiv ℂ ((L ∘ g) ∘ γ) u ≠ 0 at ne
  have ch (σ : HChartSpace d → ℂ) (ds : DifferentiableAt ℂ σ x) :
      fderiv ℂ (σ ∘ γ) u = (fderiv ℂ σ x).comp (fderiv ℂ γ u) := by
    rw [fderiv_comp u (by rw [cx]; exact ds) dg,cx]
  rw [ch _ (L.differentiableAt.comp _ hg.self_of_nhds.1)] at ne
  obtain ⟨v,nv⟩ : ∃ v, fderiv ℂ (L ∘ g) x (fderiv ℂ γ u v) ≠ 0 := by
    by_contra! h0
    exact ne (ContinuousLinearMap.ext h0)
  refine ⟨_,?_,nv⟩
  intro σ ds z0
  have agree : σ ∘ γ =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [hit,lim.eventually z0] with y hy dy
    exact dy (hy.2.2.symm ▸ hy.2.1)
  have zero := agree.fderiv_eq (𝕜 := ℂ)
  rw [ch σ ds,(hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) u).fderiv] at zero
  exact DFunLike.congr_fun zero v
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Module
open scoped Topology
variable {n m d : ℕ} {B C : Set (HSpace n)}
  {f : HSpace n → HSpace m} {L : Row m}

abbrev Layers (n : ℕ) := Set (ℕ × Set (HSpace n))

def Controlled (B : Set (HSpace n)) (S : Layers n) : Prop :=
  S.Countable ∧ ∀ z ∈ S, z.2 ⊆ B ∧ HasCharts z.2 z.1

def step (S : Layers n) (E : Set (HSpace n)) : Layers n :=
  S ∪ (fun z => (z.1 - 1, z.2 ∩ E)) '' S

theorem Controlled.step {S : Layers n} (h : Controlled B S)
    (good : ∀ z ∈ S, GoodRow z.2 z.1 f L) :
    Controlled B (step S (rowSet f L)) := by
  refine ⟨h.1.union (h.1.image _),?_⟩
  rintro z (hz|⟨⟨d,C⟩,hz,rfl⟩)
  · exact h.2 _ hz
  have t : GoodRow C d f L := good _ hz
  refine ⟨inter_subset_left.trans (h.2 _ hz).1,?_⟩
  intro p hp
  exact (t.drop p hp).2 p hp

theorem Controlled.pick {S : Layers n} (h : Controlled B S) (imm : Immersed B f) :
    ∃ L : Row m, ∀ z ∈ S, GoodRow z.2 z.1 f L := by
  letI : Countable S := h.1.to_subtype
  obtain ⟨L,good⟩ := imm.simultaneous (fun z : S => z.val.2) (fun z => z.val.1)
    (fun z => (h.2 _ z.property).1) (fun z => (h.2 _ z.property).2)
  exact ⟨L,fun z hz => good ⟨z,hz⟩⟩
variable {M : ℕ → ℕ} {q : ∀ i, HSpace n → HSpace (M i)}
  {R : ∀ i, Row (M i)} {S : ℕ → Layers n}

def Staged (q : ∀ i, HSpace n → HSpace (M i)) (R : ∀ i, Row (M i))
    (S : ℕ → Layers n) : Prop :=
  ∀ i, (∀ z ∈ S i, GoodRow z.2 z.1 (q i) (R i)) ∧
    S (i+1) = step (S i) (rowSet (q i) (R i))

theorem select_rows {Z : Layers n} (base : Controlled B Z)
    (imm : ∀ i, Immersed B (q i)) :
    ∃ (R : ∀ i, Row (M i)) (S : ℕ → Layers n),
      S 0 = Z ∧ (∀ i, Controlled B (S i)) ∧ Staged q R S := by
  classical
  let X := {z : Layers n // Controlled B z}
  have pick (i : ℕ) (z : X) : ∃ L : Row (M i), ∀ w ∈ z.val, GoodRow w.2 w.1 (q i) L :=
    z.property.pick (imm i)
  choose L good using pick
  let next (i : ℕ) (z : X) : X :=
    ⟨step z.val (rowSet (q i) (L i z)),z.property.step (good i z)⟩
  let state : ℕ → X := Nat.rec (motive := fun _ => X) ⟨Z,base⟩ next
  exact ⟨fun i => L i (state i),fun i => (state i).val,rfl,fun i => (state i).property,
    fun i => ⟨good i (state i),rfl⟩⟩

lemma Staged.mono (h : Staged q R S) : Monotone S := by
  apply monotone_nat_of_le_succ
  intro i
  rw [(h i).2]
  exact subset_union_left

theorem Staged.no_common (h : Staged q R S) (a : ℕ) (mem : (d,C) ∈ S a)
    (j : ℕ → ℕ) (inc : StrictMono j) (start : a ≤ j 0)
    {p : HSpace n} (hp : p ∈ C) :
    ∃ i ≤ d, p ∉ rowSet (q (j i)) (R (j i)) := by
  induction d generalizing a C j with
  | zero =>
    have g : GoodRow C 0 (q (j 0)) (R (j 0)) :=
      (h (j 0)).1 _ (h.mono start mem)
    refine ⟨0,le_rfl,fun h0 => ?_⟩
    have bad : p ∈ C ∩ rowSet (q (j 0)) (R (j 0)) := ⟨hp,h0⟩
    rw [g.empty] at bad
    contradiction
  | succ d ih =>
    by_cases h0 : p ∈ rowSet (q (j 0)) (R (j 0))
    · have layer : (d,C ∩ rowSet (q (j 0)) (R (j 0))) ∈ S (j 0+1) := by
        rw [(h (j 0)).2]
        exact Or.inr ⟨(d+1,C),h.mono start mem,rfl⟩
      obtain ⟨i,hi,ne⟩ := ih (j 0+1) layer (fun i => j (i+1))
        (inc.comp (fun _ _ lt => Nat.succ_lt_succ lt)) (inc (Nat.lt_succ_self 0)) ⟨hp,h0⟩
      exact ⟨i+1,Nat.succ_le_succ hi,ne⟩
    exact ⟨0,Nat.zero_le _,h0⟩
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n d r : ℕ} {B C : Set (HSpace n)}
  {M : ℕ → ℕ} {q : ∀ i, HSpace n → HSpace (M i)}
  {R : ∀ i, Row (M i)} {S : ℕ → Layers n}

def meet (C : Set (HSpace n)) (q : ∀ i, HSpace n → HSpace (M i))
    (R : ∀ i, Row (M i)) (T : Finset ℕ) :=
  {p ∈ C | ∀ i ∈ T, p ∈ rowSet (q i) (R i)}

theorem Staged.layer (h : Staged q R S) (mem : (r,C) ∈ S 0)
    (j : ℕ) (T : Finset ℕ) (prev : ∀ i ∈ T, i < j) :
    ∃ k, (k,meet C q R T) ∈ S j := by
  induction j generalizing T with
  | zero =>
    have e : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => Nat.not_lt_zero _ (prev _ hi)
    refine ⟨r,?_⟩
    simpa [meet,e] using mem
  | succ j ih =>
    by_cases hj : j ∈ T
    · have p : ∀ i ∈ T.erase j, i < j := by
        intro i hi
        obtain ⟨ni,mi⟩ := Finset.mem_erase.mp hi
        exact lt_of_le_of_ne (Nat.le_of_lt_succ (prev i mi)) ni
      obtain ⟨k,hk⟩ := ih (T.erase j) p
      have e : meet C q R T = meet C q R (T.erase j) ∩ rowSet (q j) (R j) := by
        ext x
        constructor
        · rintro ⟨cx,tx⟩
          exact ⟨⟨cx,fun i hi => tx _ (Finset.mem_of_mem_erase hi)⟩,tx _ hj⟩
        rintro ⟨⟨cx,tx⟩,jx⟩
        refine ⟨cx,?_⟩
        intro i hi
        by_cases eq : i = j
        · subst i; exact jx
        exact tx i (Finset.mem_erase.mpr ⟨eq,hi⟩)
      refine ⟨k-1,?_⟩
      rw [e,(h j).2]
      exact Or.inr ⟨_,hk,rfl⟩
    have p : ∀ i ∈ T, i < j :=
      fun i hi => lt_of_le_of_ne (Nat.le_of_lt_succ (prev i hi))
        (fun e => hj (e ▸ hi))
    obtain ⟨k,hk⟩ := ih T p
    exact ⟨k,h.mono (Nat.le_succ _) hk⟩

theorem triangular {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (A : V →ₗ[ℂ] W) (onto : Function.Surjective A)
    (B : ℕ → V →ₗ[ℂ] ℂ) (T : Finset ℕ)
    (dir : ∀ i ∈ T, ∃ v, A v = 0 ∧ B i v ≠ 0 ∧ ∀ j ∈ T, j < i → B j v = 0)
    (a : W) (b : ℕ → ℂ) :
    ∃ v, A v = a ∧ ∀ i ∈ T, B i v = b i := by
  classical
  induction T using Finset.strongInductionOn
  rename_i T ih
  by_cases hn : T.Nonempty
  · let k := T.max' hn
    have hit : k ∈ T := T.max'_mem hn
    obtain ⟨v,av,bv⟩ := ih (T.erase k) (Finset.erase_ssubset hit) (by
      intro i hi
      obtain ⟨v,ea,ne,eb⟩ := dir _ (Finset.mem_of_mem_erase hi)
      exact ⟨v,ea,ne,fun j hj => eb j (Finset.mem_of_mem_erase hj)⟩)
    obtain ⟨w,aw,nw,bw⟩ := dir k hit
    let t := (b k - B k v)/B k w
    refine ⟨v+t • w,by rw [map_add,map_smul,av,aw,smul_zero,add_zero],?_⟩
    intro i hi
    rw [map_add,map_smul,smul_eq_mul]
    by_cases eq : i = k
    · subst i
      rw [show t * B k w = b k - B k v from div_mul_cancel₀ _ nw]
      abel
    have lt : i < k := lt_of_le_of_ne (Finset.le_max' _ _ hi) eq
    rw [bw _ hi lt,mul_zero,add_zero,bv _ (Finset.mem_erase.mpr ⟨eq,hi⟩)]
  obtain ⟨v,hv⟩ := onto a
  exact ⟨v,hv,fun i hi => absurd ⟨i,hi⟩ hn⟩
variable {P : LiftChart B d} {x : HChartSpace d} {T : Finset ℕ}
  {g : ∀ i, HChartSpace d → HomVec (M i)}

theorem Staged.complete_tangents (h : Staged q R S) (mem : (r,C) ∈ S 0)
    (sub : C ⊆ B) (mx : x ∈ P.U) (cx : projPt (P.g x) ∈ C)
    (hg : ∀ i ∈ T, LiftGerm P (q i) x (g i)) (zero : ∀ i ∈ T, R i (g i x) = 0)
    {W : Type} [AddCommGroup W] [Module ℂ W] (A : HChartSpace d →ₗ[ℂ] W)
    (onto : Function.Surjective A) (old : ∀ v, Along P x C v → A v = 0)
    (a : W) (b : ℕ → ℂ) :
    ∃ v, A v = a ∧ ∀ i ∈ T, fderiv ℂ (R i ∘ g i) x v = b i := by
  let D (i) := (fderiv ℂ (R i ∘ g i) x).toLinearMap
  apply triangular A onto D T _ a b
  intro i hi
  let J := T.filter (fun j => j < i)
  obtain ⟨k,hk⟩ := h.layer mem i J (fun j hj => (Finset.mem_filter.mp hj).2)
  have hx : projPt (P.g x) ∈ meet C q R J := by
    refine ⟨cx,?_⟩
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).1
    have ej := (hg j hj').self_of_nhds
    exact (rowSet_iff ej.2.1 ej.2.2).mpr (zero j hj')
  have row : GoodRow (meet C q R J) k (q i) (R i) := (h i).1 _ hk
  obtain ⟨v,tan,ne⟩ := row.along (fun _ hy => sub hy.1) mx hx (hg i hi) (zero i hi)
  refine ⟨v,old v ?_,ne,?_⟩
  · intro σ ds ev
    exact tan σ ds (ev.mono fun _ h0 e => h0 e.1)
  intro j hj lt
  have gm := hg j hj
  unfold LiftGerm at gm
  apply tan (R j ∘ g j) ((R j).differentiableAt.comp _ gm.self_of_nhds.1)
  filter_upwards [gm] with y hy
  intro me
  exact (rowSet_iff hy.2.1 hy.2.2).mp (me.2 j (Finset.mem_filter.mpr ⟨hj,lt⟩))
end SmallHodge.Normal

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m : ℕ}

abbrev Pick (r d : ℕ) := Fin r → Fin (d+1)
abbrev Family (r d : ℕ) := Fin r → HomVec d
abbrev Cell (n r d : ℕ) := (Fin (n+1) × Fin (n+1)) ⊕ (Fin r × Fin (d+1))
abbrev Slot (n r d : ℕ) := Cell n r d × Pick r d
def size (n r d : ℕ) := Fintype.card (Slot n r d) - 1

def label (n r d : ℕ) : Slot n r d ≃ Fin (size n r d+1) :=
  Fintype.equivOfCardEq (by
    refine Eq.trans ?_ (Fintype.card_fin _).symm
    letI : Nonempty (Slot n r d) := ⟨(Sum.inl (0,0),fun _ => 0)⟩
    exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Fintype.card_pos (α := Slot n r d)))).symm)

def choiceProd (c : Family r d) (J : Pick r d) := ∏ a, c a (J a)

def main (m : ℕ) (z : HomVec n) (w : Family r d) (p : Cell n r d) : ℂ :=
  Sum.elim (fun i => z i.1 ^ (m-1) * z i.2) (fun i => w i.1 i.2) p

def vector (m : ℕ) (z : HomVec n) (w c : Family r d) : HomVec (size n r d) :=
  fun i => main m z w ((label n r d).symm i).1 * choiceProd c ((label n r d).symm i).2

lemma vector_slot (z : HomVec n) (w c : Family r d) (i : Cell n r d) (J : Pick r d) :
    vector m z w c (label n r d (i,J)) = main m z w i * choiceProd c J := by simp [vector]

def axis (i : Fin (n+1)) (J : Pick r d) : Fin (size n r d+1) := label n r d (Sum.inl (i,i),J)

lemma vector_axis (hm : 0 < m) (z : HomVec n) (w c : Family r d) (i) (J) :
    vector m z w c (axis i J) = (z i)^m * choiceProd c J := by
  rw [axis,vector_slot]
  change z i^(m-1) * z i * _ = _
  rw [← pow_succ,Nat.sub_add_cancel hm]
variable {z : HomVec n} {c w : Family r d} {J : Pick r d} {i : Fin (n+1)}

lemma pick_prod (hit : ∀ a, c a (J a) ≠ 0) : choiceProd c J ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ => hit a

lemma exists_pick (nc : ∀ a, c a ≠ 0) : ∃ J : Pick r d, ∀ a, c a (J a) ≠ 0 := by
  have h (a) : ∃ i, c a i ≠ 0 := Function.ne_iff.mp (nc a)
  exact Classical.axiomOfChoice h

lemma vector_ne (hm : 0 < m) (nz : z ≠ 0) (nc : ∀ a, c a ≠ 0) : vector m z w c ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  obtain ⟨J,hJ⟩ := exists_pick nc
  intro bad
  apply mul_ne_zero (pow_ne_zero m (show z i ≠ 0 from hi)) (pick_prod hJ)
  rw [← vector_axis hm z w,bad,Pi.zero_apply]

def ratio (i j : Fin (n+1)) (P : HSpace n) : ℂ := P (j,i)/P (i,i)

lemma diagonal_iff (a : HomVec n) (na : a ≠ 0) (i : Fin (n+1)) :
    projPt a (i,i) ≠ 0 ↔ a i ≠ 0 := by
  simp only [projPt,ne_eq,div_eq_zero_iff,mul_eq_zero,star_eq_zero,normSum_ne_zero' na,
    or_self,or_false]

lemma ratio_value {a : HomVec n} (hi : a i ≠ 0) (j) : ratio i j (projPt a) = a j / a i := by
  have na : a ≠ 0 := fun h => hi (congrFun h i)
  have h := normSum_ne_zero' na
  have hs : star (a i) ≠ 0 := by simpa using hi
  unfold ratio projPt
  field_simp

def baseRead (i : Fin (n+1)) (J : Pick r d) (P : HSpace (size n r d)) : HomVec n :=
  fun l => ratio (axis i J) (label n r d (Sum.inl (i,l),J)) P

def rootRead (i : Fin (n+1)) (J : Pick r d) (P : HSpace (size n r d)) : Family r d :=
  fun a j => ratio (axis i J) (label n r d (Sum.inr (a,j),J)) P

def dirRead (i : Fin (n+1)) (J : Pick r d) (P : HSpace (size n r d)) : Family r d :=
  fun a j => ratio (axis i J) (axis i (Function.update J a j)) P

lemma axis_ne (hm : 0 < m) (hi : z i ≠ 0) (hj : ∀ a, c a (J a) ≠ 0) :
    vector m z w c (axis i J) ≠ 0 := by
  rw [vector_axis hm]
  exact mul_ne_zero (pow_ne_zero _ hi) (pick_prod hj)

lemma baseRead_value (hm : 0 < m) (hi : z i ≠ 0) (hj : ∀ a, c a (J a) ≠ 0) :
    baseRead i J (projPt (vector m z w c)) = (z i)⁻¹ • z := by
  funext l
  rw [baseRead,ratio_value (axis_ne hm hi hj),vector_slot,vector_axis hm]
  change z i^(m-1) * z l * choiceProd c J / (z i^m * choiceProd c J) = _
  have pr := pick_prod hj
  have e : z i^m = z i^(m-1)*z i := by rw [← pow_succ,Nat.sub_add_cancel hm]
  rw [e,Pi.smul_apply,smul_eq_mul]
  field_simp

lemma rootRead_value (hm : 0 < m) (hi : z i ≠ 0) (hj : ∀ a, c a (J a) ≠ 0) :
    rootRead i J (projPt (vector m z w c)) = (z i^m)⁻¹ • w := by
  funext a j
  rw [rootRead,ratio_value (axis_ne hm hi hj),vector_slot,vector_axis hm]
  change w a j * choiceProd c J / (z i^m * choiceProd c J) = (z i^m)⁻¹ * w a j
  have pr := pick_prod hj
  field_simp

lemma choice_update (c : Family r d) (J : Pick r d) (a : Fin r) (j : Fin (d+1)) :
    choiceProd c (Function.update J a j) * c a (J a) = choiceProd c J * c a j := by
  have eq : ∏ b ∈ Finset.univ.erase a, c b (Function.update J a j b) =
      ∏ b ∈ Finset.univ.erase a, c b (J b) := by
    apply Finset.prod_congr rfl
    intro b hb
    rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
  unfold choiceProd
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a),
    ← Finset.prod_erase_mul Finset.univ (fun b => c b (J b)) (Finset.mem_univ a),
    eq,Function.update_self]
  ring

lemma dirRead_value (hm : 0 < m) (hi : z i ≠ 0) (hj : ∀ a, c a (J a) ≠ 0) (a : Fin r) :
    dirRead i J (projPt (vector m z w c)) a = (c a (J a))⁻¹ • c a := by
  funext j
  rw [dirRead,ratio_value (axis_ne hm hi hj),vector_axis hm,vector_axis hm,
    Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul]
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hi) (pick_prod hj)) (hj a)).mpr
  rw [mul_assoc,choice_update]
  ring
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {z : E → HomVec n} {w c : E → Family r d} {x : E}

theorem vector_diff (dz : DifferentiableAt ℂ z x) (dw : DifferentiableAt ℂ w x)
    (dc : DifferentiableAt ℂ c x) :
    DifferentiableAt ℂ (fun y => vector m (z y) (w y) (c y)) x := by
  have dp (J : Pick r d) (s : Finset (Fin r)) :
      DifferentiableAt ℂ (fun y => ∏ a ∈ s, c y a (J a)) x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s h ih =>
      simp only [Finset.prod_insert h]
      exact (differentiableAt_pi.mp (differentiableAt_pi.mp dc a) (J a)).mul ih
  have dm (l : Cell n r d) : DifferentiableAt ℂ (fun y => main m (z y) (w y) l) x := by
    cases l with
    | inl p =>
      exact ((differentiableAt_pi.mp dz p.1).pow (m-1)).mul (differentiableAt_pi.mp dz p.2)
    | inr p => exact differentiableAt_pi.mp (differentiableAt_pi.mp dw p.1) p.2
  apply differentiableAt_pi.mpr
  intro i
  let l := (label n r d).symm i
  exact (dm l.1).mul (dp l.2 Finset.univ)

theorem ratio_smooth {P : HSpace n} {i : Fin (n+1)} (hi : P (i,i) ≠ 0) (j) :
    DifferentiableAt ℂ (ratio i j) P := by
  have eval (k) : DifferentiableAt ℂ (fun Q : HSpace n => Q k) P :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).differentiableAt
  change DifferentiableAt ℂ (fun Q : HSpace n => Q (j,i) / Q (i,i)) P
  simp only [div_eq_mul_inv]
  exact (eval (j,i)).mul ((eval (i,i)).inv hi)

theorem reads_diff {P : HSpace (size n r d)} {i : Fin (n+1)} {J : Pick r d}
    (hi : P (axis i J,axis i J) ≠ 0) :
    DifferentiableAt ℂ (baseRead i J) P ∧ DifferentiableAt ℂ (rootRead i J) P ∧
    DifferentiableAt ℂ (dirRead i J) P :=
  ⟨differentiableAt_pi.mpr fun l => ratio_smooth hi (label n r d (Sum.inl (i,l),J)),
    differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun j =>
      ratio_smooth hi (label n r d (Sum.inr (a,j),J)),
    differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun j =>
      ratio_smooth hi (axis i (Function.update J a j))⟩
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m : ℕ}

lemma vector_scale (hm : 0 < m) (z : HomVec n) (w c : Family r d)
    (a : ℂ) (b : Fin r → ℂ) :
    vector m (a • z) (a^m • w) (fun i => b i • c i) =
      (a^m * ∏ i, b i) • vector m z w c := by
  have cp (J : Pick r d) : choiceProd (fun i => b i • c i) J = (∏ i, b i)*choiceProd c J := by
    simp only [choiceProd,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  have cm (p : Cell n r d) : main m (a • z) (a^m • w) p = a^m * main m z w p := by
    cases p with
    | inr i => rfl
    | inl i =>
      change (a*z i.1)^(m-1)*(a*z i.2) = a^m*(z i.1^(m-1)*z i.2)
      rw [mul_pow,show a^m = a^(m-1)*a from by rw [← pow_succ,Nat.sub_add_cancel hm]]
      ring
  funext i
  simp only [vector,cm,cp,Pi.smul_apply,smul_eq_mul]
  ring

lemma project_scale (hm : 0 < m) (z : HomVec n) (w c : Family r d)
    {a : ℂ} {b : Fin r → ℂ} (na : a ≠ 0) (nb : ∀ i, b i ≠ 0) :
    projPt (vector m (a • z) (a^m • w) (fun i => b i • c i)) = projPt (vector m z w c) := by
  have ne : a^m * ∏ i, b i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ na) (Finset.prod_ne_zero_iff.mpr fun i _ => nb i)
  rw [vector_scale hm,projPt_smul _ ne]
end SmallHodge.Normal.Kummer

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture
variable {d : ℕ}

def coverPow (I : Finset (Fin d)) (e : ℕ) (u : HChartSpace d) : HChartSpace d :=
  fun i => if i ∈ I then u i ^ e else u i

def off (I : Finset (Fin d)) (u : HChartSpace d) : Prop := ∀ i ∈ I, u i ≠ 0

lemma coverPow_diff (I : Finset (Fin d)) (e : ℕ) : Differentiable ℂ (coverPow I e) := by
  apply differentiable_pi.mpr
  intro i
  by_cases hi : i ∈ I <;> simp only [coverPow,hi,↓reduceIte] <;> fun_prop
end SmallHodge.Splitting

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Module SmallHodge.Splitting
open scoped Topology
variable {ι : Type} [Fintype ι] {d k e : ℕ}
  {x : HChartSpace d}

theorem split_surjective (A : HChartSpace d →L[ℂ] (ι → ℂ))
    (onto : Function.Surjective A) :
    ∃ (k : ℕ) (P : HChartSpace d →L[ℂ] HChartSpace k)
      (T : HChartSpace d ≃L[ℂ] (ι → ℂ) × HChartSpace k),
      (T : _ →L[ℂ] _) = A.prod P ∧ d = Fintype.card ι + k := by
  let K := LinearMap.ker A.toLinearMap
  let k := finrank ℂ K
  have eq : d = Fintype.card ι + k := by
    have t := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_pi,Module.finrank_pi,
      Fintype.card_fin] at t
    exact t.symm
  let R : K ≃L[ℂ] HChartSpace k := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_pi,Fintype.card_fin])
  let P := R.toContinuousLinearMap.comp (splitProjection K)
  let T := A.prod P
  have inj : Function.Injective T.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    change (A y,R (splitProjection K y)) = (0,0) at hy
    exact splitProjection_zero K y (congrArg Prod.fst hy)
      (R.injective ((congrArg Prod.snd hy).trans (map_zero R).symm))
  have dim : finrank ℂ (HChartSpace d) = finrank ℂ ((ι → ℂ) × HChartSpace k) := by
    rw [finrank_prod,finrank_pi,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin]
    exact eq
  exact ⟨k,P,(LinearMap.linearEquivOfInjective T.toLinearMap inj dim).toContinuousLinearEquiv,
    rfl,eq⟩

def order (E : ι ⊕ Fin k ≃ Fin d) : HChartSpace d ≃L[ℂ] (ι → ℂ) × HChartSpace k :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun u => (fun i => u (E (Sum.inl i)),fun j => u (E (Sum.inr j)))
    invFun := fun a j => Sum.elim a.1 a.2 (E.symm j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := by
      intro x
      funext j
      obtain ⟨i,rfl⟩ := E.surjective j
      cases i <;> simp
    right_inv := by
      intro a
      apply Prod.ext <;> funext j <;> simp }

def axes (E : ι ⊕ Fin k ≃ Fin d) : Finset (Fin d) :=
  Finset.univ.image (fun i => E (Sum.inl i))

lemma order_power (E : ι ⊕ Fin k ≃ Fin d) (u : HChartSpace d) :
    order E (coverPow (axes E) e u) =
      (fun i => ((order E u).1 i)^e,(order E u).2) := by
  apply Prod.ext
  · funext i
    change coverPow (axes E) e u (E (Sum.inl i)) = (u (E (Sum.inl i)))^e
    exact if_pos (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  funext j
  change coverPow (axes E) e u (E (Sum.inr j)) = u (E (Sum.inr j))
  apply if_neg
  intro bad
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp bad
  exact Sum.inl_ne_inr (E.injective eq)

lemma order_off (E : ι ⊕ Fin k ≃ Fin d) (u : HChartSpace d) (h : off (axes E) u)
    (i : ι) : (order E u).1 i ≠ 0 :=
  h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)

lemma power_zero (I : Finset (Fin d)) (he : 0 < e) : coverPow I e 0 = 0 := by
  funext i
  simp [coverPow,zero_pow he.ne']

theorem frame {F : HChartSpace d → (ι → ℂ)} (smooth : ContDiffAt ℂ 1 F x)
    (zero : F x = 0) (onto : Function.Surjective (fderiv ℂ F x)) :
    ∃ (k : ℕ) (E : ι ⊕ Fin k ≃ Fin d) (P : HChartSpace d →L[ℂ] HChartSpace k)
      (G : HChartSpace d → HChartSpace d), G 0 = x ∧ ContDiffAt ℂ 1 G 0 ∧
      (∀ᶠ u in 𝓝 0, (F (G u),P (G u-x)) = order E u) ∧
      (∀ᶠ y in 𝓝 x, G ((order E).symm (F y,P (y-x))) = y) := by
  obtain ⟨k,P,T,eq,dim⟩ := split_surjective _ onto
  let E : ι ⊕ Fin k ≃ Fin d := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,dim])
  let H (y) := (F y,P (y-x))
  have reg : ContDiffAt ℂ 1 H x :=
    smooth.prodMk (P.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))
  have der : HasFDerivAt H (T : _ →L[ℂ] _) x := by
    rw [eq]
    have dp := P.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℂ) x).sub_const x)
    exact (smooth.differentiableAt one_ne_zero).hasFDerivAt.prodMk dp
  obtain ⟨R,rx,dr,left,right⟩ := inverse_patch reg der
  have hx : H x = 0 := by simp [H,zero]
  rw [hx] at rx dr left
  let G := R ∘ order E
  have ne : ContDiffAt ℂ 1 R (order E 0) := by rw [map_zero]; exact dr
  refine ⟨k,E,P,G,by rw [show G 0 = R (order E 0) from rfl,map_zero,rx],
    ne.comp 0 (order E).contDiff.contDiffAt,?_,?_⟩
  · have h : Tendsto (order E) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using ((order E).continuous.tendsto (0 : HChartSpace d))
    exact h.eventually left
  filter_upwards [right] with y hy
  unfold G
  rw [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  exact hy

theorem root_inverse {w : ℂ} (he : 0 < e) (nw : w ≠ 0) :
    ∃ R : ℂ → ℂ, R (w^e) = w ∧ ContDiffAt ℂ 1 R (w^e) ∧
      (∀ᶠ t in 𝓝 (w^e), (R t)^e = t) ∧ (∀ᶠ z in 𝓝 w, R (z^e) = z) := by
  let a := (e : ℂ) * w^(e-1)
  have na : a ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr he.ne') (pow_ne_zero _ nw)
  let A := ContinuousLinearMap.toSpanSingleton ℂ a
  have inj : Function.Injective A.toLinearMap := by
    intro u v eq
    change u*a = v*a at eq
    exact mul_right_cancel₀ na eq
  let T := (LinearMap.linearEquivOfInjective A.toLinearMap inj rfl).toContinuousLinearEquiv
  have der : HasFDerivAt (fun z : ℂ => z^e) (T : _ →L[ℂ] _) w :=
    hasDerivAt_iff_hasFDerivAt.mp (hasDerivAt_pow e w)
  have reg : ContDiffAt ℂ 1 (fun z : ℂ => z^e) w := contDiffAt_id.pow e
  exact inverse_patch reg der
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Module SmallHodge.Splitting
open scoped Topology
variable {ι : Type} [Fintype ι] {d k e : ℕ}
  {x : HChartSpace d} {w : ι → ℂ} {Q : HChartSpace d → (ι → ℂ)}

structure RootPatch (Q : HChartSpace d → (ι → ℂ)) (e : ℕ)
    (x : HChartSpace d) (w : ι → ℂ) where
  I : Finset (Fin d)
  base : HChartSpace d → HChartSpace d
  roots : HChartSpace d → (ι → ℂ)
  read : HChartSpace d × (ι → ℂ) → HChartSpace d
  atBase : base 0 = x
  atRoots : roots 0 = w
  atRead : read (x,w) = 0
  base_reg : ContDiffAt ℂ 1 base 0
  roots_reg : ContDiffAt ℂ 1 roots 0
  read_reg : ContDiffAt ℂ 1 read (x,w)
  good : ∀ᶠ u in 𝓝 0, off I u → ∀ i, Q (base u) i ≠ 0
  power : ∀ᶠ u in 𝓝 0, ∀ i, (roots u i)^e = Q (base (coverPow I e u)) i
  left : ∀ᶠ u in 𝓝 0, read (base (coverPow I e u),roots u) = u
  right : ∀ᶠ a in 𝓝 (x,w), (∀ i, (a.2 i)^e = Q a.1 i) →
    (base (coverPow I e (read a)),roots (read a)) = a

theorem power_smooth (I : Finset (Fin d)) (u : HChartSpace d) :
    ContDiffAt ℂ 1 (coverPow I e) u := by
  apply contDiffAt_pi.mpr
  intro i
  by_cases hi : i ∈ I <;> simp only [coverPow,hi,↓reduceIte] <;> fun_prop
set_option maxHeartbeats 1000000 in
theorem local_root_patch [DecidableEq ι] (he : 0 < e) (A : Finset ι)
    (eq : ∀ i, w i ^ e = Q x i) (van : ∀ i, i ∈ A ↔ w i = 0)
    (diff : ContDiffAt ℂ 1 Q x)
    (surj : Function.Surjective (fderiv ℂ (fun y => fun i : A => Q y i) x)) :
    Nonempty (RootPatch Q e x w) := by
  let F : HChartSpace d → A → ℂ := fun y i => Q y i
  have zero : F x = 0 := by
    funext i
    change Q x i = 0
    rw [← eq,(van i).mp i.property,zero_pow he.ne']
  have sm : ContDiffAt ℂ 1 F x := contDiffAt_pi.mpr fun i => contDiffAt_pi.mp diff i
  obtain ⟨k,E,P,G,origin,dG,left,right⟩ := frame sm zero surj
  let I := axes E
  let π := coverPow I e
  let B (u) := G (π u)
  have p0 : π 0 = 0 := power_zero I he
  have b0 : B 0 = x := by rw [show B 0 = G (π 0) from rfl,p0,origin]
  have dπ : ContDiffAt ℂ 1 π 0 := power_smooth _ _
  have dB : ContDiffAt ℂ 1 B 0 :=
    (show ContDiffAt ℂ 1 G (π 0) from p0.symm ▸ dG).comp 0 dπ
  have dx : Tendsto G (𝓝 0) (𝓝 x) := by rw [← origin]; exact dG.continuousAt
  have dy : Tendsto B (𝓝 0) (𝓝 x) := by rw [← b0]; exact dB.continuousAt
  have dp : Tendsto π (𝓝 0) (𝓝 0) := by
    simpa only [p0] using dπ.continuousAt.tendsto
  have inv (i) : ∃ R : ℂ → ℂ, i ∉ A → R (Q x i) = w i ∧ ContDiffAt ℂ 1 R (Q x i) ∧
      (∀ᶠ t in 𝓝 (Q x i), (R t)^e = t) ∧ (∀ᶠ z in 𝓝 (w i), R (z^e) = z) := by
    by_cases a : i ∈ A
    · exact ⟨0,fun h => absurd a h⟩
    rw [← eq i]
    obtain ⟨R,t⟩ := root_inverse he (fun h => a ((van i).mpr h))
    exact ⟨R,fun _ => t⟩
  choose R hR using inv
  let roots (u : HChartSpace d) (i : ι) :=
    if a : i ∈ A then (order E u).1 ⟨i,a⟩ else R i (Q (B u) i)
  let read (v : HChartSpace d × (ι → ℂ)) :=
    (order E).symm (fun i : A => v.2 i,P (v.1-x))
  have active (u : HChartSpace d) (i : A) : roots u i = (order E u).1 i :=
    dif_pos i.property
  have inactive (u : HChartSpace d) {i : ι} (a : i ∉ A) :
      roots u i = R i (Q (B u) i) := dif_neg a
  have r0 : roots 0 = w := by
    funext i
    by_cases a : i ∈ A
    · rw [show roots 0 i = _ from active 0 ⟨i,a⟩,map_zero,(van i).mp a]
      rfl
    rw [inactive _ a,b0,(hR _ a).1]
  have read0 : read (x,w) = 0 := by
    have z : (fun i : A => w i) = 0 := funext fun i => (van i).mp i.property
    unfold read
    simp only [z,sub_self,map_zero]
    exact (order E).symm.map_zero
  have ds : ContDiffAt ℂ 1 read (x,w) := by
    unfold read
    apply (order E).symm.contDiff.contDiffAt.comp
    have dc : ContDiffAt ℂ 1 (fun v : HChartSpace d × (ι → ℂ) => fun i : A => v.2 i) (x,w) := by
      have c : ContDiffAt ℂ 1 (Prod.snd : HChartSpace d × (ι → ℂ) → (ι → ℂ)) (x,w) := contDiffAt_snd
      exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mp c i
    exact dc.prodMk (P.contDiff.contDiffAt.comp _ (contDiffAt_fst.sub contDiffAt_const))
  have qbit (i : ι) : ContDiffAt ℂ 1 (fun y => Q y i) x := contDiffAt_pi.mp diff i
  have dr : ContDiffAt ℂ 1 roots 0 := by
    apply contDiffAt_pi.mpr
    intro i
    by_cases a : i ∈ A
    · simp only [roots,dif_pos a]
      exact contDiffAt_pi.mp ((order E).contDiff.contDiffAt.fst) ⟨i,a⟩
    simp only [roots,dif_neg a]
    have f : ContDiffAt ℂ 1 (fun y => Q y i) (B 0) := by rw [b0]; exact qbit i
    exact (show ContDiffAt ℂ 1 (R i) (Q (B 0) i) by rw [b0]; exact (hR i a).2.1).comp 0
      (f.comp 0 dB)
  have front : ∀ᶠ u in 𝓝 0, (F (B u),P (B u-x)) =
      (fun i => ((order E u).1 i)^e,(order E u).2) := by
    filter_upwards [dp.eventually left] with u hu
    exact hu.trans (order_power E u)
  refine ⟨⟨I,G,roots,read,origin,r0,read0,dG,dr,ds,?_,?_,?_,?_⟩⟩
  · have extra (i : ι) : ∀ᶠ u in 𝓝 0, i ∉ A → Q (G u) i ≠ 0 := by
      by_cases a : i ∈ A
      · exact Eventually.of_forall fun u h => absurd a h
      have nz : Q x i ≠ 0 := (eq i) ▸ pow_ne_zero e (fun h => a ((van i).mpr h))
      exact (dx.eventually ((qbit i).continuousAt.eventually_ne nz)).mono fun _ n _ => n
    filter_upwards [left,eventually_all.mpr extra] with u hu ex
    intro offu i
    by_cases a : i ∈ A
    · have ec : F (G u) ⟨i,a⟩ = (order E u).1 ⟨i,a⟩ := congrFun (congrArg Prod.fst hu) ⟨i,a⟩
      exact fun hz => order_off E u offu ⟨i,a⟩ (ec.symm.trans hz)
    exact ex i a
  · apply eventually_all.mpr
    intro i
    by_cases a : i ∈ A
    · filter_upwards [front] with u hu
      exact (congrArg (fun z : ℂ => z^e) (active u ⟨i,a⟩)).trans
        (congrFun (congrArg Prod.fst hu) ⟨i,a⟩).symm
    filter_upwards [dy.eventually ((qbit i).continuousAt.eventually (hR i a).2.2.1)] with u hu
    rw [inactive u a]
    exact hu
  · filter_upwards [front] with u hu
    apply (order E).injective
    unfold read
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have e2 : P (B u-x) = (order E u).2 := congrArg Prod.snd hu
    exact Prod.ext (funext (active u)) e2
  have extra (i : ι) : ∀ᶠ v in 𝓝 (x,w), i ∉ A → R i (v.2 i ^ e) = v.2 i := by
    by_cases a : i ∈ A
    · exact Eventually.of_forall fun _ h => absurd a h
    have cv : ContinuousAt (fun v : HChartSpace d × (ι → ℂ) => v.2 i) (x,w) :=
      (continuous_apply i).continuousAt.comp continuousAt_snd
    exact (cv.eventually (hR i a).2.2.2).mono fun _ hy _ => hy
  filter_upwards [continuousAt_fst.eventually right,eventually_all.mpr extra] with v hv ev
  intro sol
  have Eread : order E (read v) = (fun i : A => v.2 i,P (v.1-x)) :=
    (order E).apply_symm_apply _
  have ec : π (read v) = (order E).symm (F v.1,P (v.1-x)) := by
    apply (order E).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,show order E (π (read v)) = _ from
      order_power (e := e) E (read v),Eread]
    exact Prod.ext (funext fun i => sol i) rfl
  have eb : B (read v) = v.1 := by unfold B; rw [ec]; exact hv
  refine Prod.ext eb ?_
  funext i
  change roots (read v) i = v.2 i
  by_cases a : i ∈ A
  · exact (active (read v) ⟨i,a⟩).trans (congrFun (congrArg Prod.fst Eread) ⟨i,a⟩)
  rw [inactive _ a,eb,← sol i]
  exact ev i a
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m e : ℕ}
  {z : HomVec n} {w c : Family r d} {i : Fin (n+1)} {J : Pick r d}

abbrev Triple (n r d : ℕ) := HomVec n × Family r d × Family r d

def point (m : ℕ) (t : Triple n r d) := projPt (vector m t.1 t.2.1 t.2.2)

def hit (P : HSpace (size n r d)) (i : Fin (n+1)) (J : Pick r d) : Prop :=
  P (axis i J,axis i J) ≠ 0

lemma hit_iff (hm : 0 < m) (nz : z ≠ 0) (nc : ∀ a, c a ≠ 0) :
    hit (point m (z,w,c)) i J ↔ z i ≠ 0 ∧ ∀ a, c a (J a) ≠ 0 := by
  unfold hit point
  rw [diagonal_iff _ (vector_ne hm nz nc),vector_axis hm]
  constructor
  · intro h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    exact ⟨fun bad => h1 (by rw [bad,zero_pow hm.ne']),
      fun a => Finset.prod_ne_zero_iff.mp h2 a (Finset.mem_univ _)⟩
  rintro ⟨a,b⟩
  exact mul_ne_zero (pow_ne_zero _ a) (pick_prod b)

def select (n r d : ℕ) (P : HSpace (size n r d)) : Fin (n+1) × Pick r d := by
  classical
  exact if h : ∃ p : Fin (n+1) × Pick r d, hit P p.1 p.2 then h.choose else (0,fun _ => 0)

def base (n r d : ℕ) (P : HSpace (size n r d)) : HSpace n :=
  projPt (baseRead (select n r d P).1 (select n r d P).2 P)

lemma local_base (hm : 0 < m) (nz : z ≠ 0) (nc : ∀ a, c a ≠ 0)
    (ok : hit (point m (z,w,c)) i J) :
    projPt (baseRead i J (point m (z,w,c))) = projPt z := by
  obtain ⟨hi,hJ⟩ := (hit_iff hm nz nc).mp ok
  change projPt (baseRead i J (projPt (vector m z w c))) = _
  rw [baseRead_value hm hi hJ,projPt_smul _ (inv_ne_zero hi)]

lemma base_eq (hm : 0 < m) (nz : z ≠ 0) (nc : ∀ a, c a ≠ 0) :
    base n r d (point m (z,w,c)) = projPt z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  obtain ⟨J,hJ⟩ := exists_pick nc
  have h : ∃ p : Fin (n+1) × Pick r d, hit (point m (z,w,c)) p.1 p.2 :=
    ⟨(i,J),(hit_iff hm nz nc).mpr ⟨hi,hJ⟩⟩
  unfold base select
  rw [dif_pos h]
  exact local_base hm nz nc h.choose_spec

def pw (e : ℕ) (c : HomVec d) : HomVec d := fun j => c j ^ e

lemma pw_ne {v : HomVec d} (nv : v ≠ 0) : pw e v ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
  exact fun z => pow_ne_zero e (show v i ≠ 0 from hi) (congrFun z i)

lemma pw_scale (v : HomVec d) (a : ℂ) : pw e (a • v) = a^e • pw e v := by
  funext j
  exact mul_pow a (v j) e

theorem pw_cont (e d : ℕ) : Continuous (pw e : HomVec d → HomVec d) :=
  continuous_pi fun j => (continuous_apply j).pow e

structure Data (n r d m e : ℕ) where
  B : Set (HSpace n)
  s : HomVec n → Family r d
  f : HSpace n → Fin r → HSpace d
  hm : 0 < m
  he : 0 < e
  cp : IsCompact B
  chart : HasCharts B d
  cs : Continuous s
  cf : ContinuousOn f B
  scale : ∀ (a : ℂ) (b : HomVec n), a ≠ 0 → b ≠ 0 → projPt b ∈ B →
    s (a • b) = a^(m*e) • s b
variable (D : Data n r d m e)

def Data.Valid (t : Triple n r d) : Prop :=
  t.1 ≠ 0 ∧ projPt t.1 ∈ D.B ∧ (∀ a, t.2.2 a ≠ 0) ∧
  (∀ a, pw e (t.2.1 a) = D.s t.1 a) ∧
  (∀ a, projPt (pw e (t.2.2 a)) = D.f (projPt t.1) a) ∧
  ∀ a i j, t.2.1 a i * t.2.2 a j = t.2.1 a j * t.2.2 a i

def Data.total := point m '' {t | D.Valid t}

lemma Data.Valid.rescale {D : Data n r d m e} (h : D.Valid (z,w,c))
    {a : ℂ} {b : Fin r → ℂ} (na : a ≠ 0) (nb : ∀ i, b i ≠ 0) :
    D.Valid (a • z, a^m • w, fun i => b i • c i) := by
  rcases h with ⟨nz,hp,nc,hw,hc,prop⟩
  change z ≠ 0 at nz
  change projPt z ∈ D.B at hp
  refine ⟨smul_ne_zero na nz,?_,fun i => smul_ne_zero (nb i) (nc i),?_,?_,?_⟩
  · rw [projPt_smul _ na]; exact hp
  · intro i
    change pw e (a^m • w i) = D.s (a • z) i
    rw [pw_scale,D.scale a z na nz hp,show pw e (w i) = D.s z i from hw i,pow_mul,Pi.smul_apply]
  · intro i
    change projPt (pw e (b i • c i)) = D.f (projPt (a • z)) i
    rw [pw_scale,projPt_smul _ (pow_ne_zero _ (nb i)),projPt_smul _ na]
    exact hc i
  intro i j k
  change (a^m * w i j) * (b i * c i k) = (a^m * w i k) * (b i * c i j)
  have e1 : w i j * c i k = w i k * c i j := prop i j k
  linear_combination (a^m * b i) * e1

lemma Data.maps : MapsTo (base n r d) D.total D.B := by
  rintro _ ⟨⟨z,w,c⟩,t,rfl⟩
  rw [base_eq D.hm t.1 t.2.2.1]
  exact t.2.1

def Data.Factorable : Prop :=
  ∀ x ∈ D.B, ∃ (z : HomVec n) (σ : Fin r → ℂ) (g : Family r d),
    z ≠ 0 ∧ projPt z = x ∧ ∀ a, g a ≠ 0 ∧ projPt (g a) = D.f x a ∧ D.s z a = σ a • g a

theorem Data.onto (h : D.Factorable) : D.B ⊆ base n r d '' D.total := by
  intro p hp
  obtain ⟨z,σ,g,nz,eq,good⟩ := h p hp
  choose c hc using fun a j => IsAlgClosed.exists_pow_nat_eq (g a j) D.he
  choose w hw using fun a => IsAlgClosed.exists_pow_nat_eq (σ a) D.he
  have pg (a) : pw e (c a) = g a := funext (hc a)
  have nc (a) : c a ≠ 0 := by
    intro bad
    apply (good a).1
    rw [← pg,bad]
    funext i
    exact zero_pow D.he.ne'
  let v := fun a => w a • c a
  refine ⟨point m (z,v,c),⟨(z,v,c),?_,rfl⟩,(base_eq D.hm nz nc).trans eq⟩
  refine ⟨nz,by rw [eq]; exact hp,nc,?_,?_,?_⟩
  · intro a
    change pw e (w a • c a) = D.s z a
    rw [pw_scale,hw,pg,(good a).2.2]
  · intro a
    change projPt (pw e (c a)) = D.f (projPt z) a
    rw [pg,eq,(good a).2.1]
  intro a i j
  change (w a*c a i)*c a j = (w a*c a j)*c a i
  ring
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Metric
open scoped Topology
variable {n r d m e : ℕ} (D : Data n r d m e)

def Data.units := {t : Triple n r d | D.Valid t ∧ ‖t.1‖ = 1 ∧ ∀ a, ‖t.2.2 a‖ = 1}

lemma unit_factor {p : HomVec n} (np : p ≠ 0) : ∃ a : ℂ, a ≠ 0 ∧ ‖a • p‖ = 1 := by
  have h := norm_pos_iff.mpr np
  refine ⟨((‖p‖ : ℝ) : ℂ)⁻¹,inv_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'),?_⟩
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,inv_mul_cancel₀ h.ne']

lemma Data.unit_total : D.total = point m '' D.units := by
  ext x
  constructor
  · rintro ⟨⟨z,w,c⟩,h,rfl⟩
    obtain ⟨a,na,eq⟩ := unit_factor (show z ≠ 0 from h.1)
    choose b nb eb using fun i => unit_factor (show c i ≠ 0 from h.2.2.1 i)
    exact ⟨(a • z,a^m • w,fun i => b i • c i),
      ⟨Data.Valid.rescale h na nb,eq,eb⟩,project_scale D.hm z w c na nb⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨t,ht.1,rfl⟩

lemma one_norm_ne {E : Type} [NormedAddCommGroup E] {v : E} (h : ‖v‖ = 1) : v ≠ 0 :=
  norm_pos_iff.mp (h.symm ▸ (zero_lt_one : (0:ℝ) < 1))

theorem Data.closed_units : IsClosed D.units := by
  apply IsSeqClosed.isClosed
  rintro t ⟨z,w,c⟩ ht lim
  have dz : Tendsto (fun i => (t i).1) atTop (𝓝 z) := lim.fst_nhds
  have dw (a) : Tendsto (fun i => (t i).2.1 a) atTop (𝓝 (w a)) :=
    tendsto_pi_nhds.mp lim.snd_nhds.fst_nhds a
  have dc (a) : Tendsto (fun i => (t i).2.2 a) atTop (𝓝 (c a)) :=
    tendsto_pi_nhds.mp lim.snd_nhds.snd_nhds a
  have uz : ‖z‖ = 1 :=
    tendsto_nhds_unique dz.norm (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (ht i).2.1.symm))
  have uc (a) : ‖c a‖ = 1 :=
    tendsto_nhds_unique (dc a).norm (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => ((ht i).2.2 a).symm))
  have nz := one_norm_ne uz
  have nc (a) := one_norm_ne (uc a)
  have p : Tendsto (fun i => projPt (t i).1) atTop (𝓝 (projPt z)) :=
    (proj_smooth nz).continuousAt.tendsto.comp dz
  have pb : ∀ᶠ i in atTop, projPt (t i).1 ∈ D.B :=
    Eventually.of_forall fun i => (ht i).1.2.1
  have zmem := D.cp.isClosed.mem_of_tendsto p pb
  refine ⟨⟨nz,zmem,nc,?_,?_,?_⟩,uz,uc⟩
  · intro a
    have left := ((pw_cont e d).tendsto _).comp (dw a)
    have right := tendsto_pi_nhds.mp ((D.cs.tendsto z).comp dz) a
    exact tendsto_nhds_unique left (right.congr'
      (Eventually.of_forall fun i => ((ht i).1.2.2.2.1 a).symm))
  · intro a
    have left := (proj_smooth (pw_ne (e := e) (nc a))).continuousAt.tendsto.comp
      (((pw_cont e d).tendsto _).comp (dc a))
    have df := (D.cf _ zmem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨p,pb⟩)
    have right := tendsto_pi_nhds.mp df a
    exact tendsto_nhds_unique left (right.congr'
      (Eventually.of_forall fun i => ((ht i).1.2.2.2.2.1 a).symm))
  intro a j k
  have left := (tendsto_pi_nhds.mp (dw a) j).mul (tendsto_pi_nhds.mp (dc a) k)
  have right := (tendsto_pi_nhds.mp (dw a) k).mul (tendsto_pi_nhds.mp (dc a) j)
  exact tendsto_nhds_unique left (right.congr'
    (Eventually.of_forall fun i => ((ht i).1.2.2.2.2.2 a j k).symm))

theorem Data.compact_units : IsCompact D.units := by
  obtain ⟨R,bound⟩ := (isCompact_sphere (0 : HomVec n) 1).exists_bound_of_continuousOn
    D.cs.continuousOn
  let T := max R 1
  have one : 1 ≤ T := le_max_right R _
  have pos := (zero_le_one.trans one)
  apply (isCompact_closedBall (0 : Triple n r d) T).of_isClosed_subset D.closed_units
  rintro ⟨z,w,c⟩ h
  have uz : ‖z‖ = 1 := h.2.1
  have bz : ‖D.s z‖ ≤ T := (bound z (by rw [mem_sphere,dist_zero_right,uz])).trans (le_max_left _ _)
  have bc : ‖c‖ ≤ T := (pi_norm_le_iff_of_nonneg pos).mpr fun a => (h.2.2 a).trans_le one
  have bw : ‖w‖ ≤ T := by
    apply (pi_norm_le_iff_of_nonneg pos).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg pos).mpr
    intro j
    rcases le_total ‖w a j‖ 1 with l|l
    · exact l.trans one
    calc
      ‖w a j‖ ≤ ‖w a j‖^e := le_self_pow₀ l D.he.ne'
      _ = ‖D.s z a j‖ := by
        rw [← norm_pow,show w a j ^ e = D.s z a j from congrFun (h.1.2.2.2.1 a) j]
      _ ≤ ‖D.s z a‖ := norm_le_pi_norm _ _
      _ ≤ ‖D.s z‖ := norm_le_pi_norm _ _
      _ ≤ T := bz
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
  exact max_le (uz.trans_le one) (max_le bw bc)

theorem Data.compact_total : IsCompact D.total := by
  rw [D.unit_total]
  apply D.compact_units.image_of_continuousOn
  intro t ht
  have dv : DifferentiableAt ℂ (fun v : Triple n r d => vector m v.1 v.2.1 v.2.2) t :=
    vector_diff differentiableAt_fst differentiableAt_snd.fst differentiableAt_snd.snd
  exact ((proj_smooth (vector_ne D.hm ht.1.1 ht.1.2.2.1)).continuousAt.comp
    (f := fun v : Triple n r d => vector m v.1 v.2.1 v.2.2) dv.continuousAt).continuousWithinAt
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Module
open scoped Topology
variable {n r d m e : ℕ} {z : HomVec n} {w c g : Family r d}
  {J : Pick r d} {σ : Fin r → ℂ} {D : Data n r d m e}

abbrev Loc (r d : ℕ) := Fin r × Fin (d+1)
abbrev Root (r d : ℕ) := Loc r d → ℂ

def equations (J : Pick r d) (σ : Fin r → ℂ) (g : Family r d) : Root r d :=
  fun ij => if ij.2 = J ij.1 then σ ij.1 * g ij.1 (J ij.1) else g ij.1 ij.2 / g ij.1 (J ij.1)

def orientation (J : Pick r d) (u : Root r d) : Family r d :=
  fun a j => if j = J a then 1 else u (a,j)

def height (J : Pick r d) (u : Root r d) : Family r d :=
  fun a j => u (a,J a) * orientation J u a j

def display (m : ℕ) (z : HomVec n) (J : Pick r d) (u : Root r d) :=
  vector m z (height J u) (orientation J u)

def glue (J : Pick r d) (w c : Family r d) : Root r d :=
  fun ij => if ij.2 = J ij.1 then w ij.1 ij.2 else c ij.1 ij.2

def extract (m : ℕ) (i : Fin (n+1)) (J : Pick r d) (z : HomVec n)
    (P : HSpace (size n r d)) :=
  glue J ((z i)^m • rootRead i J P) (dirRead i J P)

lemma orientation_center (J : Pick r d) (u : Root r d) (a) : orientation J u a (J a) = 1 :=
  if_pos rfl

lemma orientation_hit (J : Pick r d) (u : Root r d) (a) : orientation J u a (J a) ≠ 0 :=
  (orientation_center J u a).symm ▸ one_ne_zero

lemma orientation_ne (J : Pick r d) (u : Root r d) (a) : orientation J u a ≠ 0 :=
  fun h => orientation_hit J u a (congrFun h (J a))

lemma glue_height (J : Pick r d) (u : Root r d) : glue J (height J u) (orientation J u) = u := by
  funext ij
  rcases ij with ⟨a,j⟩
  by_cases h : j = J a <;> simp [glue,height,orientation,h]

lemma extract_display (hm : 0 < m) (J : Pick r d) (u : Root r d)
    {i : Fin (n+1)} (hi : z i ≠ 0) :
    extract m i J z (projPt (display m z J u)) = u := by
  unfold extract display
  have ec : dirRead i J (projPt (vector m z (height J u) (orientation J u))) =
      orientation J u := by
    funext a
    rw [dirRead_value hm hi (orientation_hit J u),orientation_center,inv_one,one_smul]
  rw [rootRead_value hm hi (orientation_hit J u),ec,smul_inv_smul₀ (pow_ne_zero _ hi),glue_height]

structure At (D : Data n r d m e) (z : HomVec n) (σ : Fin r → ℂ) (g : Family r d)
    (J : Pick r d) : Prop where
  nz : z ≠ 0
  mem : projPt z ∈ D.B
  unit : ∀ a, g a (J a) ≠ 0
  dir : ∀ a, projPt (g a) = D.f (projPt z) a
  sec : ∀ a, D.s z a = σ a • g a

def Solves (e : ℕ) (J : Pick r d) (σ : Fin r → ℂ) (g : Family r d) (u : Root r d) :=
  ∀ i, u i ^ e = equations J σ g i

lemma Solves.angle {u : Root r d} (h : Solves e J σ g u)
    (ne : ∀ a, g a (J a) ≠ 0) (a) :
    pw e (orientation J u a) = (g a (J a))⁻¹ • g a := by
  funext j
  by_cases hj : j = J a
  · subst j
    rw [pw,orientation_center,one_pow,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ (ne a)]
  change (orientation J u a j)^e = _
  rw [orientation,if_neg hj,h (a,j),equations,if_neg hj,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem At.valid (h : At D z σ g J) {u : Root r d} (sol : Solves e J σ g u) :
    D.Valid (z,height J u,orientation J u) := by
  refine ⟨h.nz,h.mem,orientation_ne J u,?_,?_,?_⟩
  · intro a
    have eq : height J u a = u (a,J a) • orientation J u a := rfl
    change pw e (height J u a) = D.s z a
    have t : u (a,J a)^e = σ a * g a (J a) := by
      simpa only [equations,ite_true] using sol (a,J a)
    rw [eq,pw_scale,t,sol.angle h.unit a,smul_smul,mul_assoc,mul_inv_cancel₀ (h.unit _),
      mul_one,h.sec]
  · intro a
    change projPt (pw e (orientation J u a)) = D.f (projPt z) a
    rw [sol.angle h.unit a,projPt_smul _ (inv_ne_zero (h.unit a)),h.dir]
  intro a i j
  change (u (a,J a) * orientation J u a i) * orientation J u a j =
    (u (a,J a) * orientation J u a j) * orientation J u a i
  ring

lemma At.central_ne (h : At D z σ g J) (v : D.Valid (z,w,c)) :
    ∀ a, c a (J a) ≠ 0 := by
  intro a
  have p : projPt (pw e (c a)) = projPt (g a) :=
    (v.2.2.2.2.1 a).trans (h.dir a).symm
  have ng : g a ≠ 0 := fun bad => h.unit a (congrFun bad (J a))
  obtain ⟨t,nt,eq⟩ := Facts.exists_smul_of_projPt_eq (pw_ne (v.2.2.1 a)) ng p
  intro bad
  apply mul_ne_zero nt (h.unit a)
  change (t • g a) (J a) = 0
  rw [← eq]
  change c a (J a) ^ e = 0
  rw [bad,zero_pow D.he.ne']

theorem At.normalized (h : At D z σ g J) (v : D.Valid (z,w,c)) (center : ∀ a, c a (J a) = 1) :
    Solves e J σ g (glue J w c) ∧ height J (glue J w c) = w ∧ orientation J (glue J w c) = c := by
  have angle (a) : pw e (c a) = (g a (J a))⁻¹ • g a := by
    have p : projPt (pw e (c a)) = projPt (g a) := (v.2.2.2.2.1 a).trans (h.dir a).symm
    have ng : g a ≠ 0 := fun bad => h.unit a (congrFun bad (J a))
    obtain ⟨t,nt,eq⟩ := Facts.exists_smul_of_projPt_eq (pw_ne (v.2.2.1 a)) ng p
    have p1 : t * g a (J a) = 1 := by
      change (t • g a) (J a) = 1
      rw [← eq]
      change c a (J a) ^ e = 1
      rw [center,one_pow]
    have et : t = (g a (J a))⁻¹ := by
      apply mul_right_cancel₀ (h.unit a)
      rw [p1,inv_mul_cancel₀ (h.unit a)]
    exact eq.trans (congrArg (fun u : ℂ => u • g a) et)
  have own : orientation J (glue J w c) = c := by
    funext a j
    by_cases hj : j = J a <;> simp [orientation,glue,hj,center]
  refine ⟨?_,?_,own⟩
  · rintro ⟨a,j⟩
    by_cases hj : j = J a
    · subst j
      have he : w a (J a)^e = D.s z a (J a) := congrFun (v.2.2.2.1 a) _
      simp only [glue,ite_true,he,equations,h.sec,Pi.smul_apply,smul_eq_mul]
    have he : c a j ^ e = (g a (J a))⁻¹ * g a j := congrFun (angle a) j
    simp only [glue,hj,↓reduceIte,he,equations,div_eq_inv_mul]
  funext a j
  have p : w a (J a)*c a j = w a j*c a (J a) := v.2.2.2.2.2 a (J a) j
  change glue J w c (a,J a) * orientation J (glue J w c) a j = w a j
  rw [own]
  simp only [glue,ite_true,p,center,mul_one]
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Module
open scoped Topology
variable {n r d m e : ℕ} {z : HomVec n} {w c g : Family r d}
  {J : Pick r d} {σ : Fin r → ℂ} {D : Data n r d m e} {i : Fin (n+1)}
  {p : HSpace (size n r d)}

lemma choose_scale (nz : z ≠ 0) (p0 : p ∈ D.total) (bp : base n r d p = projPt z) :
    ∃ w c, D.Valid (z,w,c) ∧ point m (z,w,c) = p := by
  obtain ⟨⟨b,w,c⟩,val,rfl⟩ := p0
  have v : D.Valid (b,w,c) := val
  rw [base_eq D.hm v.1 v.2.2.1] at bp
  obtain ⟨a,na,eq⟩ := Facts.exists_smul_of_projPt_eq nz v.1 bp.symm
  have h := Data.Valid.rescale v na (b := fun _ => 1) (fun _ => one_ne_zero)
  have f := project_scale D.hm b w c na (b := fun _ => 1) (fun _ => one_ne_zero)
  rw [eq]
  exact ⟨a^m • w,c,by simpa only [one_smul] using h,
    by unfold point; simpa only [one_smul] using f⟩

theorem At.recover (h : At D z σ g J) (hi : z i ≠ 0)
    (p0 : p ∈ D.total) (bp : base n r d p = projPt z) :
    hit p i J ∧ Solves e J σ g (extract m i J z p) ∧
      projPt (display m z J (extract m i J z p)) = p := by
  obtain ⟨v,b,hv,eq⟩ := choose_scale h.nz p0 bp
  have ne := h.central_ne hv
  have hp : hit p i J := by
    rw [← eq]
    exact (hit_iff D.hm h.nz hv.2.2.1).mpr ⟨hi,ne⟩
  let a (s) := (b s (J s))⁻¹
  let c (s) := a s • b s
  have nc (s) : a s ≠ 0 := inv_ne_zero (ne s)
  have center (s) : c s (J s) = 1 := inv_mul_cancel₀ (ne s)
  have hvc : D.Valid (z,v,c) := by
    simpa only [one_smul,one_pow,c] using Data.Valid.rescale hv (a := 1) one_ne_zero nc
  have ec : point m (z,v,c) = p := by
    have ep : point m (z,v,c) = point m (z,v,b) := by
      unfold point
      simpa only [one_smul,one_pow,c] using project_scale D.hm z v b (a := 1) one_ne_zero nc
    exact ep.trans eq
  obtain ⟨sol,height_eq,angle_eq⟩ := h.normalized hvc center
  have out : projPt (display m z J (glue J v c)) = p := by
    rw [display,height_eq,angle_eq]
    exact ec
  have back : extract m i J z p = glue J v c := by
    rw [← out,extract_display D.hm _ _ hi]
  rw [back]
  exact ⟨hp,sol,out⟩

lemma base_local (p0 : p ∈ D.total) (hitp : hit p i J) :
    base n r d p = projPt (baseRead i J p) := by
  obtain ⟨⟨z,w,c⟩,h,rfl⟩ := p0
  have t : D.Valid (z,w,c) := h
  exact (base_eq D.hm t.1 t.2.2.1).trans (local_base D.hm t.1 t.2.2.1 hitp).symm

lemma display_data (h : At D z σ g J) {u : Root r d} (sol : Solves e J σ g u) :
    display m z J u ≠ 0 ∧ projPt (display m z J u) ∈ D.total ∧
    base n r d (projPt (display m z J u)) = projPt z := by
  exact ⟨vector_ne D.hm h.nz (orientation_ne J u),⟨_,h.valid sol,rfl⟩,
    base_eq D.hm h.nz (orientation_ne J u)⟩
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {b : E → HomVec n} {u : E → Root r d} {x : E}

theorem display_diff (db : DifferentiableAt ℂ b x) (du : DifferentiableAt ℂ u x) :
    DifferentiableAt ℂ (fun t => display m (b t) J (u t)) x := by
  have ang : DifferentiableAt ℂ (fun t => orientation J (u t)) x := by
    apply differentiableAt_pi.mpr
    intro a
    apply differentiableAt_pi.mpr
    intro j
    by_cases hj : j = J a
    · simp only [orientation,hj,ite_true]
      exact differentiableAt_const _
    simp only [orientation,hj,↓reduceIte]
    exact differentiableAt_pi.mp du (a,j)
  have ht : DifferentiableAt ℂ (fun t => height J (u t)) x :=
    differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun j =>
      (differentiableAt_pi.mp du (a,J a)).mul
        (differentiableAt_pi.mp (differentiableAt_pi.mp ang a) j)
  exact vector_diff db ht ang

theorem extract_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → HomVec n} {P : E → HSpace (size n r d)} {y : E}
    (dt : DifferentiableAt ℝ t y) (dp : DifferentiableAt ℝ P y)
    (hp : hit (P y) i J) :
    DifferentiableAt ℝ (fun v => extract m i J (t v) (P v)) y := by
  obtain ⟨_,dw,dc⟩ := reads_diff (i := i) (J := J) hp
  have d1 := (dw.restrictScalars ℝ).comp _ dp
  have d2 := (dc.restrictScalars ℝ).comp _ dp
  apply differentiableAt_pi.mpr
  rintro ⟨a,j⟩
  by_cases hj : j = J a
  · simp only [extract,glue,hj,ite_true,Pi.smul_apply,smul_eq_mul]
    exact ((differentiableAt_pi.mp dt i).pow m).mul
      (differentiableAt_pi.mp (differentiableAt_pi.mp d1 a) (J a))
  simp only [extract,glue,hj,↓reduceIte]
  exact differentiableAt_pi.mp (differentiableAt_pi.mp d2 a) j
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Module
open scoped Topology ContDiff
variable {n d m : ℕ} {B : Set (HSpace n)} {g : HChartSpace d → HomVec n}
  {f : HSpace n → HChartSpace d}

theorem realize
    (good : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ g u ∧ g u ≠ 0 ∧
      projPt (g u) ∈ B ∧ f (projPt (g u)) = u)
    (back : ∀ᶠ p in 𝓝 (projPt (g 0)), DifferentiableAt ℝ f p ∧
      (p ∈ B → projPt (g (f p)) = p)) :
    ∃ P : LiftChart B d, 0 ∈ P.U ∧ P.g = g := by
  let A (u) := projPt (g u)
  obtain ⟨U,ok,op,mem⟩ := _root_.mem_nhds_iff.mp good
  have dg (v) (hv : v ∈ U) : DifferentiableAt ℝ A v :=
    ((proj_smooth (ok hv).2.1).differentiableAt one_ne_zero).comp v
      ((ok hv).1.restrictScalars ℝ)
  have cg : ContinuousOn A U := fun v hv => (dg v hv).continuousAt.continuousWithinAt
  have ev : ∀ᶠ p in 𝓝 (A 0), f p ∈ U :=
    back.self_of_nhds.1.continuousAt.eventually
      (op.eventually_mem (by rw [(ok mem).2.2.2]; exact mem))
  obtain ⟨V,win,ov,pv⟩ := _root_.mem_nhds_iff.mp (ev.and back)
  let W := U ∩ A ⁻¹' V
  have ow : IsOpen W := cg.isOpen_inter_preimage op ov
  have lift : HolLiftInto B W g :=
    ⟨ow,fun v hv => (ok hv.1).1.differentiableWithinAt,
      fun v hv => ⟨(ok hv.1).2.1,(ok hv.1).2.2.1⟩⟩
  have cover : A '' W = B ∩ V := by
    ext p
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(ok hv.1).2.2.1,hv.2⟩
    rintro ⟨hp,vp⟩
    have eq : A (f p) = p := (win vp).2.2 hp
    exact ⟨f p,⟨(win vp).1,show A (f p) ∈ V from eq.symm ▸ vp⟩,eq⟩
  have cont : ContinuousOn f (B ∩ V) :=
    fun _ hv => (win hv.2).2.1.continuousAt.continuousWithinAt
  refine ⟨⟨W,V,g,f,lift,ov,cover,cont,fun _ hv => (ok hv.1).2.2.2,?_⟩,⟨mem,pv⟩,rfl⟩
  intro u hu
  apply injective_of_local_section (g := A) (P := f) (dg u hu.1) (win hu.2).2.1
  exact eventually_of_mem (op.mem_nhds hu.1) fun y hy => (ok hy).2.2.2

theorem local_chart_inverse (P : LiftChart B d) {x : HChartSpace d} (hx : x ∈ P.U) :
    ∃ H : HSpace n → HChartSpace d, H (projPt (P.g x)) = x ∧
      (∀ᶠ p in 𝓝 (projPt (P.g x)), DifferentiableAt ℝ H p ∧
        (p ∈ B → projPt (P.g (H p)) = p)) ∧
      ∀ᶠ y in 𝓝 x, H (projPt (P.g y)) = y := by
  let A (y) := projPt (P.g y)
  have reg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ A y :=
    eventually_of_mem (P.lift.1.mem_nhds hx) fun _ hy => P.smooth hy
  obtain ⟨H,dH,inv⟩ := smooth_left_inverse reg (P.inj _ hx)
  have pv : A x ∈ P.V :=
    (P.image.subset (show A x ∈ A '' P.U from ⟨x,hx,rfl⟩)).2
  have near : ∀ᶠ p in 𝓝[B ∩ P.V] (A x), H (A (P.h p)) = P.h p :=
    (P.cont _ ⟨(P.lift.2.2 x hx).2,pv⟩).eventually (by
      rw [show P.h (A x) = x from P.ret _ hx]
      exact inv)
  rw [eventually_nhdsWithin_iff] at near
  refine ⟨H,inv.self_of_nhds,?_,inv⟩
  filter_upwards [dH,near,P.op.mem_nhds pv] with p gp ep vp
  refine ⟨gp.differentiableAt (by simp),?_⟩
  intro hp
  have h : A (P.h p) = p := (P.coordinate ⟨hp,vp⟩).2
  have e := ep ⟨hp,vp⟩
  rw [h] at e
  rw [e]
  exact h
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m e : ℕ} {J : Pick r d} {D : Data n r d m e} {i : Fin (n+1)}
  {p : HSpace (size n r d)} {P : LiftChart D.B d} {x : HChartSpace d}
  {σ : HChartSpace d → Fin r → ℂ} {g : HChartSpace d → Family r d}

lemma local_read_diff (hp : hit p i J) :
    DifferentiableAt ℝ (fun q => projPt (baseRead i J q)) p := by
  have nz : baseRead i J p ≠ 0 := by
    intro bad
    have zero : p (axis i J,axis i J) / p (axis i J,axis i J) = 0 := congrFun bad i
    exact one_ne_zero ((div_self hp).symm.trans zero)
  have db := (reads_diff (J := J) (i := i) hp).1
  exact ((proj_smooth nz).differentiableAt (by simp)).comp _ (db.restrictScalars ℝ)

lemma near_hit (hp : hit p i J) : ∀ᶠ q in 𝓝 p, hit q i J :=
  (continuous_apply (axis i J,axis i J)).continuousAt.eventually_ne hp

lemma near_base_axis (hx : x ∈ P.U) (hi : P.g x i ≠ 0) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ P.g y ∧ P.g y i ≠ 0 := by
  have gd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ P.g y :=
    eventually_of_mem (P.lift.1.mem_nhds hx) fun y hy =>
      (P.lift.2.1 y hy).differentiableAt (P.lift.1.mem_nhds hy)
  exact gd.and ((differentiableAt_pi.mp gd.self_of_nhds i).continuousAt.eventually_ne hi)
set_option maxHeartbeats 800000 in
theorem unpack (hx : x ∈ P.U)
    (reg : ∀ᶠ y in 𝓝 x, At D (P.g y) (σ y) (g y) J)
    (hi : P.g x i ≠ 0) (mp : p ∈ D.total) (bp : base n r d p = projPt (P.g x)) :
    ∃ L : HSpace (size n r d) → HChartSpace d × Root r d,
      L p = (x,extract m i J (P.g x) p) ∧
      (∀ᶠ K in 𝓝 p, DifferentiableAt ℝ L K ∧
        (K ∈ D.total → Solves e J (σ (L K).1) (g (L K).1) (L K).2 ∧
          projPt (display m (P.g (L K).1) J (L K).2) = K)) ∧
      ∀ᶠ y in 𝓝 x, ∀ u, L (projPt (display m (P.g y) J u)) = (y,u) := by
  obtain ⟨H,cH,rH,lH⟩ := local_chart_inverse P hx
  obtain ⟨hp,_,_⟩ := reg.self_of_nhds.recover hi mp bp
  let A (K) := projPt (baseRead i J K)
  have ca : A p = projPt (P.g x) := (base_local mp hp).symm.trans bp
  let y (K) := H (A K)
  have cy : y p = x := (congrArg H ca).trans cH
  have limits : Tendsto A (𝓝 p) (𝓝 (projPt (P.g x))) := by
    rw [← ca]
    exact (local_read_diff hp).continuousAt.tendsto
  have eh := limits.eventually rH
  have dy : ∀ᶠ K in 𝓝 p, DifferentiableAt ℝ y K := by
    filter_upwards [eh,near_hit hp] with K d h
    exact d.1.comp K (local_read_diff h)
  have limits' : Tendsto y (𝓝 p) (𝓝 x) := by
    rw [← cy]
    exact dy.self_of_nhds.continuousAt.tendsto
  let L (K) := (y K,extract m i J (P.g (y K)) K)
  have near := near_base_axis hx hi
  refine ⟨L,by simp only [L,cy],?_,?_⟩
  · filter_upwards [eh,dy,near_hit hp,limits'.eventually (near.and reg)]
      with K dH dyK hitK val
    have dt : DifferentiableAt ℝ (fun q => P.g (y q)) K :=
      (val.1.1.restrictScalars ℝ).comp K dyK
    have dex := extract_diff (m := m) (P := id) dt (differentiableAt_id) hitK
    refine ⟨dyK.prodMk dex,?_⟩
    intro mK
    have ek : base n r d K = A K := base_local mK hitK
    have bK : A K ∈ D.B := by
      rw [← ek]
      obtain ⟨⟨z,w,c⟩,ok,rfl⟩ := mK
      have v : D.Valid (z,w,c) := ok
      rw [base_eq D.hm v.1 v.2.2.1]
      exact v.2.1
    have now : base n r d K = projPt (P.g (y K)) := ek.trans (dH.2 bK).symm
    exact (val.2.recover val.1.2 mK now).2
  filter_upwards [near,reg,lH] with t dt val left
  intro u
  have axisOk : hit (point m (P.g t,height J u,orientation J u)) i J :=
    (hit_iff D.hm val.nz (orientation_ne J u)).mpr ⟨dt.2,orientation_hit J u⟩
  have ay : y (projPt (display m (P.g t) J u)) = t :=
    (congrArg H (local_base D.hm val.nz (orientation_ne J u) axisOk)).trans left
  simp only [L,ay,extract_display D.hm J u dt.2]
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Splitting
open scoped Topology
variable {n r d m e : ℕ} {J : Pick r d} {D : Data n r d m e} {i : Fin (n+1)}
  {p : HSpace (size n r d)} {P : LiftChart D.B d} {x : HChartSpace d}
  {σ : HChartSpace d → Fin r → ℂ} {g : HChartSpace d → Family r d}

def Covers (D : Data n r d m e) (p : HSpace (size n r d)) : Prop :=
  ∃ (A : LiftChart D.total d) (I : Finset (Fin d)) (b : HChartSpace d → HomVec n),
    0 ∈ A.U ∧ projPt (A.g 0) = p ∧
    (∀ᶠ u in 𝓝 0, DifferentiableAt ℂ b u ∧ b u ≠ 0 ∧ projPt (b u) ∈ D.B ∧
      (off I u → ∀ a, D.s (b u) a ≠ 0)) ∧
    (∀ᶠ u in 𝓝 0, projPt (b (coverPow I e u)) = base n r d (projPt (A.g u)))
set_option maxHeartbeats 1200000 in
theorem cover_of_patch (hx : x ∈ P.U)
    (reg : ∀ᶠ y in 𝓝 x, At D (P.g y) (σ y) (g y) J)
    (hi : P.g x i ≠ 0) (mp : p ∈ D.total) (bp : base n r d p = projPt (P.g x))
    (R : RootPatch (fun y => equations J (σ y) (g y)) e x (extract m i J (P.g x) p)) :
    Covers D p := by
  obtain ⟨L,cL,back,front⟩ := unpack hx reg hi mp bp
  have loc := near_base_axis hx hi
  let T := coverPow R.I e
  have t0 : T 0 = 0 := power_zero R.I D.he
  have dT : Differentiable ℂ T := coverPow_diff _ _
  have tt : Tendsto T (𝓝 0) (𝓝 0) := by
    have h := (dT 0).continuousAt.tendsto
    rw [t0] at h
    exact h
  have tb : Tendsto R.base (𝓝 0) (𝓝 x) := by
    have h := R.base_reg.continuousAt.tendsto
    rw [R.atBase] at h
    exact h
  have tc := tb.comp tt
  let b (v) := P.g (R.base v)
  let F (v) := display m (b (T v)) J (R.roots v)
  let read (K) := R.read (L K)
  have f0 : projPt (F 0) = p := by
    simp only [F,b,t0,R.atBase,R.atRoots]
    exact (reg.self_of_nhds.recover hi mp bp).2.2
  have db : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ b u := by
    filter_upwards [tb.eventually loc,R.base_reg.eventually (by simp)] with u a d
    exact a.1.comp u (d.differentiableAt one_ne_zero)
  have forward : ∀ᶠ v in 𝓝 0, DifferentiableAt ℂ F v ∧ F v ≠ 0 ∧
      projPt (F v) ∈ D.total ∧ read (projPt (F v)) = v ∧
      projPt (b (T v)) = base n r d (projPt (F v)) := by
    filter_upwards [tt.eventually db,tc.eventually reg,tc.eventually front,R.power,
      R.roots_reg.eventually (by simp),R.left] with v d a h s z l
    have dp : DifferentiableAt ℂ (fun u => b (T u)) v := d.comp v (dT v)
    have val := display_data a (u := R.roots v) s
    refine ⟨display_diff dp (z.differentiableAt one_ne_zero),val.1,val.2.1,?_,val.2.2.symm⟩
    change R.read (L (projPt (display m (P.g ((R.base ∘ T) v)) J (R.roots v)))) = v
    rw [h]
    exact l
  have inverse : ∀ᶠ K in 𝓝 (projPt (F 0)), DifferentiableAt ℝ read K ∧
      (K ∈ D.total → projPt (F (read K)) = K) := by
    rw [f0]
    have tl : Tendsto L (𝓝 p) (𝓝 (x,extract m i J (P.g x) p)) := by
      rw [← cL]
      exact back.self_of_nhds.1.continuousAt.tendsto
    filter_upwards [back,tl.eventually R.right,tl.eventually (R.read_reg.eventually (by simp))]
      with K bk inv dr
    refine ⟨((dr.differentiableAt one_ne_zero).restrictScalars ℝ).comp K bk.1,?_⟩
    intro h
    obtain ⟨sol,pnt⟩ := bk.2 h
    have eq := inv sol
    exact (congrArg (fun y : HChartSpace d × Root r d =>
      projPt (display m (P.g y.1) J y.2)) eq).trans pnt
  obtain ⟨A,ha,ga⟩ := realize (f := read) (g := F) (B := D.total)
    (forward.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩) inverse
  refine ⟨A,R.I,b,ha,by rw [ga]; exact f0,?_,?_⟩
  · filter_upwards [db,tb.eventually reg,R.good] with u du a good
    refine ⟨du,a.nz,a.mem,?_⟩
    intro offu j bad
    apply good offu (j,J j)
    simp only [equations,ite_true]
    have eq : D.s (P.g (R.base u)) j = 0 := bad
    rw [a.sec] at eq
    exact congrFun eq (J j)
  rw [ga]
  exact forward.mono fun _ h => h.2.2.2.2
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Splitting
open scoped Topology
variable {n r d m e : ℕ} {J : Pick r d} {D : Data n r d m e} {x : HChartSpace d}
  {p : HSpace (size n r d)} {P : LiftChart D.B d}
  {σ : HChartSpace d → Fin r → ℂ} {g : HChartSpace d → Family r d}

def NormalAt (Q : HChartSpace d → Root r d) (x : HChartSpace d) : Prop :=
  ContDiffAt ℂ 1 Q x ∧
    ∀ A : Finset (Loc r d), (∀ i ∈ A, Q x i = 0) →
      Function.Surjective (fderiv ℂ (fun y => fun i : A => Q y i) x)

def Ready (D : Data n r d m e) : Prop :=
  ∀ z ∈ D.B, ∃ (P : LiftChart D.B d) (x : HChartSpace d) (J : Pick r d)
    (σ : HChartSpace d → Fin r → ℂ) (g : HChartSpace d → Family r d),
    x ∈ P.U ∧ projPt (P.g x) = z ∧
    (∀ᶠ y in 𝓝 x, At D (P.g y) (σ y) (g y) J) ∧
    NormalAt (fun y => equations J (σ y) (g y)) x

theorem covers_of_ready (ok : Ready D) (mp : p ∈ D.total) : Covers D p := by
  classical
  have bm : base n r d p ∈ D.B := by
    obtain ⟨⟨z,w,c⟩,v,rfl⟩ := mp
    have val : D.Valid (z,w,c) := v
    rw [base_eq D.hm val.1 val.2.2.1]
    exact val.2.1
  obtain ⟨P,x,J,σ,g,hx,bp,reg,diff,all⟩ := ok _ bm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp reg.self_of_nhds.nz
  let u := extract m i J (P.g x) p
  have sol : Solves e J (σ x) (g x) u := (reg.self_of_nhds.recover hi mp bp.symm).2.1
  let A := Finset.univ.filter (fun j => u j = 0)
  have van (j) : j ∈ A ↔ u j = 0 := by simp [A]
  have zero (j) (hj : j ∈ A) : equations J (σ x) (g x) j = 0 := by
    rw [← sol j,(van j).mp hj,zero_pow D.he.ne']
  obtain ⟨patch⟩ := local_root_patch (w := u) (x := x)
    (Q := fun y => equations J (σ y) (g y)) D.he A sol van diff (all A zero)
  exact cover_of_patch hx reg hi mp bp.symm patch

theorem Ready.charts (ok : Ready D) : HasCharts D.total d := by
  intro p mp
  obtain ⟨A,I,b,h0,p0,_⟩ := covers_of_ready ok mp
  have v := A.image.subset (show projPt (A.g 0) ∈ (fun u => projPt (A.g u)) '' A.U from
    ⟨0,h0,rfl⟩)
  exact ⟨A,p0 ▸ v.2⟩
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Splitting
open scoped Topology
variable {n r d m e : ℕ} {D : Data n r d m e}

theorem Ready.surjective (ok : Ready D) : D.B ⊆ base n r d '' D.total := by
  apply D.onto
  intro p mp
  obtain ⟨P,x,J,σ,g,hx,cp,reg,_⟩ := ok _ mp
  have h := reg.self_of_nhds
  refine ⟨P.g x,σ x,g x,h.nz,cp,?_⟩
  intro a
  refine ⟨fun bad => h.unit a (congrFun bad (J a)),?_,h.sec a⟩
  rw [← cp]
  exact h.dir a

theorem Ready.complete (ok : Ready D) :
    IsCompact D.total ∧ HasCharts D.total d ∧ base n r d '' D.total = D.B ∧
      ∀ p ∈ D.total, Covers D p :=
  ⟨D.compact_total,ok.charts,Set.Subset.antisymm D.maps.image_subset ok.surjective,
    fun _ h => covers_of_ready ok h⟩
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m e : ℕ} {J : Pick r d} {D : Data n r d m e} {x : HChartSpace d}
  {σ : HChartSpace d → Fin r → ℂ} {g : HChartSpace d → Family r d}

def IndependentAt (σ : HChartSpace d → Fin r → ℂ) (g : HChartSpace d → Family r d)
    (x : HChartSpace d) : Prop :=
  ∀ (b : Fin r → ℂ) (c : Family r d), ∃ v : HChartSpace d,
    (∀ a, σ x a = 0 → fderiv ℂ (fun y => σ y a) x v = b a) ∧
    (∀ a j, g x a j = 0 → fderiv ℂ (fun y => g y a j) x v = c a j)

lemma active_product {f h : HChartSpace d → ℂ}
    (df : DifferentiableAt ℂ f x) (dh : DifferentiableAt ℂ h x)
    (zero : f x = 0) (v : HChartSpace d) :
    fderiv ℂ (fun y => f y * h y) x v = h x * fderiv ℂ f x v := by
  rw [fderiv_fun_mul df dh]
  simp [zero]

lemma active_ratio {f h : HChartSpace d → ℂ}
    (df : DifferentiableAt ℂ f x) (dh : DifferentiableAt ℂ h x)
    (nz : h x ≠ 0) (zero : f x = 0) (v : HChartSpace d) :
    fderiv ℂ (fun y => f y / h y) x v = (h x)⁻¹ * fderiv ℂ f x v := by
  simp only [div_eq_mul_inv]
  exact active_product df (dh.inv nz) zero v
set_option maxHeartbeats 750000 in
theorem IndependentAt.normalize (ind : IndependentAt σ g x)
    (ds : ∀ a, ContDiffAt ℂ 1 (fun y => σ y a) x)
    (dg : ∀ a j, ContDiffAt ℂ 1 (fun y => g y a j) x)
    (unit : ∀ a, g x a (J a) ≠ 0) :
    NormalAt (fun y => equations J (σ y) (g y)) x := by
  have dc (ij : Loc r d) : ContDiffAt ℂ 1 (fun y => equations J (σ y) (g y) ij) x := by
    rcases ij with ⟨a,j⟩
    by_cases hj : j = J a
    · simp only [equations,hj,ite_true]
      exact (ds a).mul (dg a (J a))
    simp only [equations,hj,↓reduceIte]
    exact (dg a j).div (dg a (J a)) (unit a)
  refine ⟨contDiffAt_pi.mpr dc,?_⟩
  intro A van w
  let F (i : A) := fun y => equations J (σ y) (g y) i
  let M := ContinuousLinearMap.pi (fun i : A => fderiv ℂ (F i) x)
  have dh : HasFDerivAt (fun y => fun i : A => F i y) M x :=
    hasFDerivAt_pi.mpr fun i => ((dc i).differentiableAt one_ne_zero).hasFDerivAt
  let a (ij : Loc r d) := if h : ij ∈ A then w ⟨ij,h⟩ else 0
  obtain ⟨v,s,t⟩ := ind (fun l => a (l,J l) / g x l (J l))
    (fun l j => g x l (J l) * a (l,j))
  have sf (l) := (ds l).differentiableAt one_ne_zero
  have gf (l j) := (dg l j).differentiableAt one_ne_zero
  change ∃ v, fderiv ℂ (fun y => fun i : A => F i y) x v = w
  rw [dh.fderiv]
  refine ⟨v,?_⟩
  funext i
  change fderiv ℂ (fun y => equations J (σ y) (g y) i) x v = w i
  rw [show w i = a i by simp [a,i.property]]
  obtain ⟨⟨l,j⟩,h⟩ := i
  have z := van _ h
  by_cases hj : j = J l
  · subst j
    simp only [equations,ite_true] at z ⊢
    have ze := (mul_eq_zero.mp z).resolve_right (unit l)
    rw [active_product (sf l) (gf l (J l)) ze v,s l ze,mul_div_cancel₀ _ (unit l)]
  simp only [equations,hj,↓reduceIte] at z ⊢
  have ze : g x l j = 0 := (div_eq_zero_iff.mp z).resolve_right (unit l)
  rw [active_ratio (gf l j) (gf l (J l)) (unit l) ze v,t l j ze,inv_mul_cancel_left₀ (unit l)]
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d c : ℕ} {B C : Set (HSpace n)} {P : LiftChart B d} {x : HChartSpace d}
  {σ : HChartSpace d → Fin r → ℂ} {g : HChartSpace d → Family r d}
  {M : ℕ → ℕ} {q : ∀ i, HSpace n → HSpace (M i)}
  {R : ∀ i, Row (M i)} {S : ℕ → Layers n}

def MarkedAt (P : LiftChart B d) (x : HChartSpace d) (C : Set (HSpace n))
    (σ : HChartSpace d → Fin r → ℂ) : Prop :=
  (∀ a, ContDiffAt ℂ 1 (fun y => σ y a) x) ∧
  (∀ b : Fin r → ℂ, ∃ v, ∀ a, σ x a = 0 → fderiv ℂ (fun y => σ y a) x v = b a) ∧
  (∀ a, σ x a = 0 → ∀ᶠ y in 𝓝 x, projPt (P.g y) ∈ C → σ y a = 0)
set_option maxHeartbeats 900000 in
theorem extend_marked (st : Staged q R S) (hc : (c,C) ∈ S 0)
    (sub : C ⊆ B) (hx : x ∈ P.U) (cx : projPt (P.g x) ∈ C) (mark : MarkedAt P x C σ)
    {h : ∀ i, HChartSpace d → HomVec (M i)} (lift : ∀ i, LiftGerm P (q i) x (h i))
    (tag : Loc r d → ℕ) (inj : Function.Injective tag)
    (eq : ∀ y a j, g y a j = R (tag (a,j)) (h (tag (a,j)) y)) :
    IndependentAt σ g x := by
  classical
  let U := {a : Fin r // σ x a = 0}
  let A : HChartSpace d →ₗ[ℂ] U → ℂ :=
    LinearMap.pi fun a : U => (fderiv ℂ (fun y => σ y a) x).toLinearMap
  have onto : Function.Surjective A := by
    intro w
    obtain ⟨v,hv⟩ := mark.2.1 (fun i => if a : σ x i = 0 then w ⟨i,a⟩ else 0)
    refine ⟨v,?_⟩
    funext a
    exact (hv a a.property).trans (dif_pos a.property)
  have old : ∀ v, Along P x C v → A v = 0 := by
    intro v tan
    funext a
    exact tan (fun y => σ y a) ((mark.1 a).differentiableAt one_ne_zero)
      (mark.2.2 a a.property)
  intro b w
  let V := Finset.univ.filter (fun ij : Loc r d => g x ij.1 ij.2 = 0)
  let T := V.image tag
  have van (i) (hi : i ∈ T) : R i (h i x) = 0 := by
    obtain ⟨⟨a,j⟩,hv,rfl⟩ := Finset.mem_image.mp hi
    exact (eq x a j).symm.trans (Finset.mem_filter.mp hv).2
  let value (i : ℕ) := if h : ∃ t, tag t = i then w h.choose.1 h.choose.2 else 0
  have value_eq (ij : Loc r d) : value (tag ij) = w ij.1 ij.2 := by
    have some : ∃ t, tag t = tag ij := ⟨ij,rfl⟩
    dsimp only [value]
    rw [dif_pos some,inj some.choose_spec]
  obtain ⟨v,ev,ew⟩ := st.complete_tangents hc sub hx cx (T := T) (g := h)
    (fun i _ => lift i) van A onto old (fun a : U => b a) value
  refine ⟨v,fun a ha => congrFun ev ⟨a,ha⟩,?_⟩
  intro a j zero
  have hit : tag (a,j) ∈ T :=
    Finset.mem_image.mpr ⟨(a,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero⟩,rfl⟩
  rw [show (fun y => g y a j) = R (tag (a,j)) ∘ h (tag (a,j)) from
      funext fun y => eq y a j,ew _ hit,value_eq]
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d : ℕ} [NeZero r] {M : Fin r → ℕ}

def key (r : ℕ) [NeZero r] (i : ℕ) : Fin r := ⟨i % r,Nat.mod_lt i (NeZero.pos r)⟩

def seq (a : Fin r) (i : ℕ) : ℕ := a.val + r * i

def slot (u : Loc r d) : ℕ := seq u.1 u.2.val

lemma seq_key (a : Fin r) (i : ℕ) : key r (seq a i) = a := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_left a.val r i).trans (Nat.mod_eq_of_lt a.isLt)

lemma seq_mono (a : Fin r) : StrictMono (seq a) :=
  fun _ _ h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (NeZero.pos r)) _

lemma slot_inj : Function.Injective (slot (r := r) (d := d)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  change seq a i.val = seq b j.val at eq
  have ab := congrArg (key r) eq
  rw [seq_key,seq_key] at ab
  subst b
  exact Prod.ext rfl (Fin.ext ((seq_mono a).injective eq))

def castRow {a b : Fin r} (h : a = b) (R : Row (M a)) : Row (M b) :=
  h ▸ R

lemma castRow_value {a b : Fin r} (h : a = b) (R : Row (M a)) (u : ∀ i, HomVec (M i)) :
    castRow (M := M) h R (u b) = R (u a) := by subst b; rfl
variable (R : ∀ i : ℕ, Row (M (key r i)))

def rows (d : ℕ) (a : Fin r) : HomVec (M a) →L[ℂ] HomVec d :=
  ContinuousLinearMap.pi fun j : Fin (d+1) =>
    castRow (M := M) (seq_key a j.val) (R (seq a j.val))

lemma rows_eq (u : ∀ a, HomVec (M a)) (a : Fin r) (j : Fin (d+1)) :
    rows R d a (u a) j = R (slot (a,j)) (u (key r (slot (a,j)))) :=
  castRow_value (M := M) (seq_key a j.val) (R (seq a j.val)) u
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m : ℕ} {B : Set (HSpace n)}

lemma lift_cont {f : HSpace n → HSpace m}
    (ok : ∀ p ∈ B, ∃ (P : LiftChart B d) (x : HChartSpace d) (h : HChartSpace d → HomVec m),
      x ∈ P.U ∧ projPt (P.g x) = p ∧ LiftGerm P f x h) :
    ContinuousOn f B := by
  intro p hp
  obtain ⟨P,x,h,hx,eq,good⟩ := ok p hp
  have pv : p ∈ P.V := (P.image.subset
    (show p ∈ (fun y => projPt (P.g y)) '' P.U from ⟨x,hx,eq⟩)).2
  have nx : P.h p = x := by rw [← eq,P.ret _ hx]
  have lim := (P.cont p ⟨hp,pv⟩).tendsto
  have inv : P.V ∈ 𝓝[B] p := mem_nhdsWithin_of_mem_nhds (P.op.mem_nhds pv)
  rw [nhdsWithin_inter_of_mem' inv,nx] at lim
  have atx := good.self_of_nhds
  have ch := (proj_smooth atx.2.1).continuousAt.tendsto.comp
    (atx.1.continuousAt.tendsto.comp lim)
  have right : projPt (h x) = f p := atx.2.2.trans (congrArg f eq)
  change Tendsto f (𝓝[B] p) (𝓝 (f p))
  rw [← right]
  apply ch.congr'
  filter_upwards [lim.eventually good,inv,self_mem_nhdsWithin] with q g vq mq
  exact g.2.2.trans (congrArg f (P.coordinate ⟨mq,vq⟩).2)
variable [NeZero r] {M : Fin r → ℕ}
  {q : ∀ a : Fin r, HSpace n → HSpace (M a)}
  {R : ∀ i : ℕ, Row (M (key r i))} {S : ℕ → Layers n}
  {P : LiftChart B d} {x : HChartSpace d}

def target (d : ℕ) (q : ∀ a : Fin r, HSpace n → HSpace (M a))
    (R : ∀ i : ℕ, Row (M (key r i))) (a : Fin r) (p : HSpace n) : HSpace d :=
  projPt (rows R d a (rep (q a p)))

lemma rows_nonzero (st : Staged (fun i => q (key r i)) R S) (top : (d,B) ∈ S 0)
    {p : HSpace n} (mp : p ∈ B) (a : Fin r) :
    rows R d a (rep (q a p)) ≠ 0 := by
  obtain ⟨i,hi,ne⟩ := st.no_common 0 top (seq a) (seq_mono a) (Nat.zero_le _) mp
  let j : Fin (d+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  intro z
  apply ne
  exact (rows_eq R (fun l => rep (q l p)) a j).symm.trans (congrFun z j)

theorem project_lift (st : Staged (fun i => q (key r i)) R S) (top : (d,B) ∈ S 0)
    (hx : x ∈ P.U) (a : Fin r) {h : HChartSpace d → HomVec (M a)}
    (lift : LiftGerm P (q a) x h) :
    LiftGerm P (target d q R a) x (fun y => rows R d a (h y)) := by
  unfold LiftGerm at lift ⊢
  filter_upwards [lift,P.lift.1.mem_nhds hx] with y l m
  have nz := rows_nonzero st top (P.lift.2.2 _ m).2 a
  let p := projPt (P.g y)
  have repq : rep (q a p) ≠ 0 ∧ projPt (rep (q a p)) = q a p := by
    rw [show q a p = projPt (h y) from l.2.2.symm]
    exact rep_proj l.2.1
  obtain ⟨t,nt,eq⟩ := Facts.exists_smul_of_projPt_eq l.2.1 repq.1
    (l.2.2.trans repq.2.symm)
  refine ⟨(rows R d a).differentiableAt.comp y l.1,?_,?_⟩
  · rw [eq,map_smul]
    exact smul_ne_zero nt nz
  rw [eq,map_smul,projPt_smul _ nt]
  rfl
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m e : ℕ} {M : Fin r → ℕ}

structure FrameSystem (n r d m e : ℕ) (M : Fin r → ℕ) where
  B : Set (HSpace n)
  Z : Layers n
  top : (d,B) ∈ Z
  ctrl : Controlled B Z
  hm : 0 < m
  he : 0 < e
  cp : IsCompact B
  F : ∀ a, HomVec n → HomVec (M a)
  cont : ∀ a, Continuous (F a)
  homog : ∀ a (t : ℂ) (z : HomVec n), t ≠ 0 → z ≠ 0 → projPt z ∈ B →
    F a (t • z) = t^(m*e) • F a z
  q : ∀ a, HSpace n → HSpace (M a)
  imm : ∀ a, Immersed B (q a)
  charts : ∀ p ∈ B, ∃ (P : LiftChart B d) (x : HChartSpace d) (c : ℕ) (C : Set (HSpace n))
    (σ : HChartSpace d → Fin r → ℂ) (h : ∀ a, HChartSpace d → HomVec (M a)),
    x ∈ P.U ∧ projPt (P.g x) = p ∧ (c,C) ∈ Z ∧ p ∈ C ∧ MarkedAt P x C σ ∧
    (∀ a, LiftGerm P (q a) x (h a)) ∧
    (∀ᶠ y in 𝓝 x, ∀ a, F a (P.g y) = σ y a • h a y)

lemma lift_c_one {B : Set (HSpace n)} {P : LiftChart B d} {x : HChartSpace d}
    {f : HSpace n → HSpace m} {h : HChartSpace d → HomVec m}
    (lift : LiftGerm P f x h) : ContDiffAt ℂ 1 h x := by
  obtain ⟨U,inc,op,hx⟩ := _root_.mem_nhds_iff.mp lift
  exact complex_c1 op (fun y hy => (inc hy).1.differentiableWithinAt) hx
variable [NeZero r] (G : FrameSystem n r d m e M)
  {R : ∀ i : ℕ, Row (M (key r i))} {S : ℕ → Layers n}

def FrameSystem.values (R : ∀ i : ℕ, Row (M (key r i))) (z : HomVec n) : Family r d :=
  fun a => rows R d a (G.F a z)

def FrameSystem.rays (R : ∀ i : ℕ, Row (M (key r i))) (p : HSpace n) (a : Fin r) :=
  target d G.q R a p

theorem FrameSystem.rays_cont (st : Staged (fun i => G.q (key r i)) R S)
    (start : S 0 = G.Z) : ContinuousOn (G.rays R) G.B := by
  have top : (d,G.B) ∈ S 0 := by rw [start]; exact G.top
  have cl (a : Fin r) : ContinuousOn (target d G.q R a) G.B := by
    apply lift_cont (d := d)
    intro p hp
    obtain ⟨P,x,_,_,_,h,hx,eq,_,_,_,l,_⟩ := G.charts _ hp
    exact ⟨P,x,_,hx,eq,project_lift st top hx a (l a)⟩
  intro p hp
  exact tendsto_pi_nhds.mpr fun a => (cl a p hp).tendsto

def FrameSystem.build (st : Staged (fun i => G.q (key r i)) R S) (start : S 0 = G.Z) :
    Data n r d m e where
  B := G.B
  s := G.values R
  f := G.rays R
  hm := G.hm
  he := G.he
  cp := G.cp
  chart := (G.ctrl.2 _ G.top).2
  cs := continuous_pi fun a => (rows R d a).continuous.comp (G.cont a)
  cf := G.rays_cont st start
  scale := by
    intro t z tn zn pz
    funext a
    change rows R d a (G.F a (t • z)) = t^(m*e) • rows R d a (G.F a z)
    rw [G.homog a t z tn zn pz,map_smul]
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m e : ℕ} [NeZero r] {M : Fin r → ℕ} (G : FrameSystem n r d m e M)
  {R : ∀ i : ℕ, Row (M (key r i))} {S : ℕ → Layers n}
set_option maxHeartbeats 1500000 in
theorem FrameSystem.ready (st : Staged (fun i => G.q (key r i)) R S) (start : S 0 = G.Z) :
    Ready (G.build st start) := by
  classical
  intro p hp
  obtain ⟨P,x,c,C,σ,h,hx,eq,inC,pc,mark,lifts,factor⟩ := G.charts p hp
  let g (y : HChartSpace d) : Family r d := fun a => rows R d a (h a y)
  have top : (d,G.B) ∈ S 0 := by rw [start]; exact G.top
  have hit : (c,C) ∈ S 0 := by rw [start]; exact inC
  have sub : C ⊆ G.B := (G.ctrl.2 _ inC).1
  have gl (a) : LiftGerm P (target d G.q R a) x (fun y => g y a) :=
    project_lift st top hx a (lifts a)
  have some (a) := Function.ne_iff.mp (gl a).self_of_nhds.2.1
  choose J cj using some
  have nz (a) : g x a (J a) ≠ 0 := cj a
  have sg (a j) : ContDiffAt ℂ 1 (fun y => g y a j) x :=
    contDiffAt_pi.mp (lift_c_one (gl a)) j
  have ind : IndependentAt σ g x := by
    refine extend_marked st hit sub hx (by rw [eq]; exact pc) mark
      (h := fun i => h (key r i)) (fun i => lifts (key r i)) slot slot_inj ?_
    intro y a j
    exact rows_eq R (fun l => h l y) a j
  refine ⟨P,x,J,σ,g,hx,eq,?_,ind.normalize mark.1 sg nz⟩
  have units : ∀ᶠ y in 𝓝 x, ∀ a, g y a (J a) ≠ 0 :=
    eventually_all.mpr fun a => (sg a _).continuousAt.eventually_ne (nz a)
  unfold LiftGerm at gl
  filter_upwards [P.lift.1.mem_nhds hx,units,eventually_all.mpr gl,factor] with y hy un pr ef
  refine ⟨(P.lift.2.2 y hy).1,(P.lift.2.2 y hy).2,un,fun a => (pr a).2.2,?_⟩
  intro a
  change rows R d a (G.F a (P.g y)) = σ y a • rows R d a (h a y)
  rw [ef,map_smul]

theorem FrameSystem.cover :
    ∃ D : Data n r d m e, D.B = G.B ∧ Ready D ∧
      (∀ z a, G.F a z = 0 → D.s z a = 0) := by
  have imm (i : ℕ) : Immersed G.B (G.q (key r i)) := G.imm (key r i)
  obtain ⟨R,S,start,_,st⟩ := select_rows (M := fun i => M (key r i))
    (q := fun i => G.q (key r i)) G.ctrl imm
  refine ⟨G.build st start,rfl,G.ready st start,?_⟩
  intro z a h
  change rows R d a (G.F a z) = 0
  rw [h,map_zero]
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m : ℕ} {B C Y : Set (HSpace n)}
  {P : LiftChart B (d+1)} {x : HChartSpace (d+1)}
  {σ : HChartSpace (d+1) → Fin r → ℂ}

lemma MarkedAt.reg (mark : MarkedAt P x C σ) (a : Fin r) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℂ 1 (fun v => σ v a) y ∧
      (σ y a = 0 → fderiv ℂ (fun v => σ v a) y ≠ 0) := by
  refine ((mark.1 a).eventually (by simp)).and ?_
  by_cases z : σ x a = 0
  · have ne : fderiv ℂ (fun v => σ v a) x ≠ 0 := by
      obtain ⟨v,hv⟩ := mark.2.1 (fun _ => 1)
      intro h
      have k := hv a z
      rw [h,ContinuousLinearMap.zero_apply] at k
      exact zero_ne_one k
    exact (((mark.1 a).continuousAt_fderiv one_ne_zero).eventually_ne ne).mono
      fun _ h _ => h
  exact ((mark.1 a).continuousAt.eventually_ne z).mono fun _ n h => (n h).elim

lemma patch_of_mark (hx : x ∈ P.U) (mark : MarkedAt P x C σ) (a : Fin r)
    (z : ∀ᶠ y in 𝓝 x, σ y a = 0 ↔ projPt (P.g y) ∈ Y) :
    Nonempty (DivisorPatch B Y d (projPt (P.g x))) := by
  obtain ⟨U,inc,op,mem⟩ := _root_.mem_nhds_iff.mp
    ((P.lift.1.eventually_mem hx).and ((mark.reg a).and z))
  have sub : U ⊆ P.U := fun _ h => (inc h).1
  obtain ⟨V,ov,img⟩ := P.relative_open op sub
  have sub' : B ∩ V ⊆ B ∩ P.V := by
    rw [← img,← P.image]
    exact image_mono sub
  have into : HolLiftInto B U P.g :=
    ⟨op,P.lift.2.1.mono sub,fun y h => P.lift.2.2 y (sub h)⟩
  let Q : LiftChart B (d+1) :=
    ⟨U,V,P.g,P.h,into,ov,img,P.cont.mono sub',fun y h => P.ret y (sub h),
      fun y h => P.inj y (sub h)⟩
  have hit := (img.subset (show projPt (P.g x) ∈ (fun y => projPt (P.g y)) '' U from
    ⟨x,mem,rfl⟩)).2
  refine ⟨⟨Q,hit,fun y => σ y a,fun _ h => (inc h).2.1.1.differentiableAt one_ne_zero,
    fun _ h => (inc h).2.2,fun _ h z0 => ⟨(inc h).2.1.1,(inc h).2.1.2 z0⟩⟩⟩

structure Crossings (n r d : ℕ) where
  B : Set (HSpace n)
  Y : Fin r → Set (HSpace n)
  cp : IsCompact B
  sm : ∀ a, SmoothProj n d (Y a)
  sub : ∀ a, Y a ⊆ B
  Z : Layers n
  top : (d+1,B) ∈ Z
  ctrl : Controlled B Z
  patches : ∀ p ∈ B, ∃ (P : LiftChart B (d+1)) (x : HChartSpace (d+1)) (c : ℕ)
    (C : Set (HSpace n)) (σ : HChartSpace (d+1) → Fin r → ℂ),
    x ∈ P.U ∧ projPt (P.g x) = p ∧ (c,C) ∈ Z ∧ p ∈ C ∧ MarkedAt P x C σ ∧
      ∀ a, ∀ᶠ y in 𝓝 x, σ y a = 0 ↔ projPt (P.g y) ∈ Y a

theorem Crossings.marked (T : Crossings n r d) (a) : Marked T.B (T.Y a) d := by
  refine ⟨T.sub a,?_⟩
  intro p hp
  obtain ⟨P,x,c,C,σ,hx,eq,_,_,mark,z⟩ := T.patches p hp
  rw [← eq]
  exact patch_of_mark hx mark a (z a)
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m : ℕ} {B C Y : Set (HSpace n)}
  {P : LiftChart B (d+1)} {x : HChartSpace (d+1)}
  {σ : HChartSpace (d+1) → Fin r → ℂ}

structure LinearSystem (B Y : Set (HSpace n)) (d : ℕ) where
  t : ℕ
  m : ℕ
  F : Fin (m+1) → ConePoly n
  f : HSpace n → HSpace m
  hom : ∀ i, (F i).IsHomogeneous t
  cut : CutBy Y F
  reg : RegularOn Y d F
  res : Residual B Y d F f

lemma system_exists (sm : SmoothProj n d Y) (mark : Marked B Y d) :
    Nonempty (LinearSystem B Y d) := by
  obtain ⟨k,c,F,_,hom,cut,reg⟩ := regular_equations sm (show 0 < 1 by decide)
  cases c with
  | zero =>
    obtain ⟨p,hp⟩ := sm.2.1.nonempty
    obtain ⟨D⟩ := mark.2 p (mark.1 hp)
    obtain ⟨hx,e⟩ := D.P.coordinate ⟨mark.1 hp,D.hit⟩
    obtain ⟨i,_⟩ := restricted_detect sm (F := F) reg (Nat.lt_succ_self _) D.P hx
      (by rw [e]; exact hp)
    exact Fin.elim0 i
  | succ m =>
    obtain ⟨f,hf⟩ := global_residual sm mark hom cut reg
    exact ⟨⟨_,m,F,f,hom,cut,reg,hf⟩⟩
variable (L : LinearSystem B Y d)

theorem LinearSystem.in_patch (sm : SmoothProj n d Y)
    (hx : x ∈ P.U) (mark : MarkedAt P x C σ) (a : Fin r)
    (z : ∀ᶠ y in 𝓝 x, σ y a = 0 ↔ projPt (P.g y) ∈ Y) :
    ∃ h : HChartSpace (d+1) → HomVec L.m, LiftGerm P L.f x h ∧
      ∀ᶠ y in 𝓝 x, projectTuple L.F (P.g y) = σ y a • h y := by
  obtain ⟨U,inc,op,mem⟩ := _root_.mem_nhds_iff.mp
    ((P.lift.1.eventually_mem hx).and ((mark.reg a).and z))
  have sub : U ⊆ P.U := fun _ h => (inc h).1
  obtain ⟨h,ev⟩ := local_divide (P := P) (σ := fun y => σ y a) sm L.cut L.reg op sub mem
    (fun _ m => (inc m).2.1.1.differentiableAt one_ne_zero) (fun _ m => (inc m).2.2)
    (fun bad => ⟨(inc mem).2.1.1,(inc mem).2.1.2 bad⟩)
  have ev' : ∀ᶠ y in 𝓝 x, LocallyDivides L.F P y (fun v => σ v a) h :=
    Eventually.eventually_nhds ev
  refine ⟨h,?_,?_⟩
  · unfold LiftGerm
    filter_upwards [ev',op.mem_nhds mem] with y hy my
    have yb := (P.lift.2.2 y (sub my)).2
    obtain ⟨D,g,hg,ag⟩ := L.res _ yb
    have e : ∀ᶠ v in 𝓝 y, σ v a = 0 ↔ projPt (P.g v) ∈ Y :=
      eventually_of_mem (op.mem_nhds my) fun _ t => (inc t).2.2
    have pr := residual_unique L.hom L.cut (sub my) D.hit (inc my).2.1.2 e hy hg
    refine ⟨hy.self_of_nhds.1,hy.self_of_nhds.2.1,pr.trans ?_⟩
    exact ag.self_of_nhds.trans (congrArg L.f (D.P.coordinate ⟨yb,D.hit⟩).2)
  unfold LocallyDivides at ev
  filter_upwards [ev] with y v
  exact funext fun i => (v.2.2 i).symm
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m : ℕ} {B C Y : Set (HSpace n)}
  {P : LiftChart B (d+1)} {x : HChartSpace (d+1)}
  {σ : HChartSpace (d+1) → Fin r → ℂ} (L : LinearSystem B Y d)

def LinearSystem.raise (l : ℕ) (z : HomVec n) : HomVec (frameSize n L.m) :=
  twist l z (projectTuple L.F z)

lemma LinearSystem.cont (l : ℕ) : Continuous (L.raise l) := by
  apply continuous_pi
  intro i
  let j := frameIdx n L.m i
  have left : Continuous (value (L.F j.1)) := (show Differentiable ℂ _ from
    diff_value (L.F j.1)).continuous
  exact (left.mul ((continuous_apply j.2.1).pow (l-1))).mul (continuous_apply j.2.2)

lemma LinearSystem.scale {l t : ℕ} (lt : L.t < t) (el : l = t - L.t)
    (b : ℂ) (z : HomVec n) :
    L.raise l (b • z) = b^t • L.raise l z := by
  have hom : projectTuple L.F (b • z) = b^L.t • projectTuple L.F z :=
    funext fun i => Facts.eval_smul (L.hom i) b z
  have pow : b^t = b^L.t * b^(l-1) * b := by
    rw [← pow_add,← pow_succ,show L.t + (l-1) + 1 = t by omega]
  unfold LinearSystem.raise
  rw [hom,pow]
  funext i
  simp only [twist,Pi.smul_apply,smul_eq_mul,mul_pow]
  ring

lemma LinearSystem.on_divisor {z : HomVec n} (nz : z ≠ 0) (hy : projPt z ∈ Y) (l : ℕ) :
    L.raise l z = 0 := by
  funext i
  simp only [LinearSystem.raise,twist,projectTuple,(L.cut z nz).mp hy,zero_mul,Pi.zero_apply]

theorem LinearSystem.amplified (l : ℕ) (sm : SmoothProj n d Y)
    (hx : x ∈ P.U) (mark : MarkedAt P x C σ) (a : Fin r)
    (z : ∀ᶠ y in 𝓝 x, σ y a = 0 ↔ projPt (P.g y) ∈ Y) :
    ∃ h : HChartSpace (d+1) → HomVec (frameSize n L.m),
      LiftGerm P (amplify l L.f) x h ∧
      ∀ᶠ y in 𝓝 x, L.raise l (P.g y) = σ y a • h y := by
  obtain ⟨u,gu,fac⟩ := L.in_patch sm hx mark a z
  refine ⟨fun y => twist l (P.g y) (u y),?_,?_⟩
  · unfold LiftGerm at gu ⊢
    filter_upwards [gu,P.lift.1.mem_nhds hx] with y hy my
    have dg := P.lift.2.1.differentiableAt (P.lift.1.mem_nhds my)
    exact ⟨twist_diff dg hy.1,twist_ne (P.lift.2.2 _ my).1 hy.2.1,
      amplify_eq (P.lift.2.2 _ my).1 hy.2.1 hy.2.2⟩
  filter_upwards [fac] with y hy
  rw [LinearSystem.raise,hy]
  funext i
  simp only [twist,Pi.smul_apply,smul_eq_mul]
  ring
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d e : ℕ} [NeZero r] (T : Crossings n r d)
set_option maxHeartbeats 1100000 in
theorem Crossings.kummer (he : 0 < e) :
    ∃ (m : ℕ) (D : Data n r (d+1) m e), D.B = T.B ∧ Ready D ∧
    ∀ z : HomVec n, z ≠ 0 → ∀ a, projPt z ∈ T.Y a → D.s z a = 0 := by
  classical
  let L (a) : LinearSystem T.B (T.Y a) d := Classical.choice (system_exists (T.sm a) (T.marked a))
  let m := Finset.univ.sup (fun a => (L a).t) + 1
  have pos : 0 < m := Nat.succ_pos _
  have lt (a) : (L a).t < m * e := by
    have hm : (L a).t < m := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun a => (L a).t) (Finset.mem_univ a))
    exact hm.trans_le (Nat.le_mul_of_pos_right m he)
  let l (a) := m*e - (L a).t
  let M (a) := frameSize n (L a).m
  let q (a) := amplify (l a) (L a).f
  let F (a) := (L a).raise (l a)
  have chart (p) (hp : p ∈ T.B) :
      ∃ (P : LiftChart T.B (d+1)) (x : HChartSpace (d+1)) (c : ℕ) (C : Set (HSpace n))
        (σ : HChartSpace (d+1) → Fin r → ℂ) (h : ∀ a, HChartSpace (d+1) → HomVec (M a)),
        x ∈ P.U ∧ projPt (P.g x) = p ∧ (c,C) ∈ T.Z ∧ p ∈ C ∧ MarkedAt P x C σ ∧
        (∀ a, LiftGerm P (q a) x (h a)) ∧
        (∀ᶠ y in 𝓝 x, ∀ a, F a (P.g y) = σ y a • h a y) := by
    obtain ⟨P,x,c,C,σ,hx,eq,mem,pc,mark,van⟩ := T.patches p hp
    choose h gh fh using fun a => (L a).amplified (l a) (T.sm a) hx mark a (van a)
    exact ⟨P,x,c,C,σ,h,hx,eq,mem,pc,mark,gh,eventually_all.mpr fh⟩
  let G : FrameSystem n r (d+1) m e M :=
    ⟨T.B,T.Z,T.top,T.ctrl,pos,he,T.cp,F,fun a => (L a).cont (l a),
      fun a t z _ _ _ => (L a).scale (lt a) rfl t z,
      q,fun a => (L a).res.immersed (l a),chart⟩
  obtain ⟨D,eq,good,zero⟩ := G.cover
  exact ⟨m,D,eq,good,fun z nz a y => zero z a ((L a).on_divisor nz y (l a))⟩
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Splitting
open scoped Topology
variable {n r d e : ℕ}

def PowerData (d e : ℕ) (D : ConePoly d) (Z : Set (HSpace n)) (f : HSpace n → HSpace d) : Prop :=
  ∀ p ∈ Z, ∃ (P : LiftChart Z d) (I : Finset (Fin d)) (g : HChartSpace d → HomVec d),
    0 ∈ P.U ∧ projPt (P.g 0) = p ∧
    (∀ᶠ u in 𝓝 0, DifferentiableAt ℂ g u ∧ g u ≠ 0 ∧ (off I u → value D (g u) ≠ 0)) ∧
    (∀ᶠ u in 𝓝 0, projPt (g (coverPow I e u)) = f (projPt (P.g u)))

def OffMarks (T : Crossings n r d) (D : ConePoly (d+1)) (f : HSpace n → HSpace (d+1)) : Prop :=
  ∀ b : HChartSpace (d+1) → HomVec n,
    (∀ᶠ y in 𝓝 0, DifferentiableAt ℂ b y ∧ b y ≠ 0 ∧ projPt (b y) ∈ T.B) →
    ∃ g : HChartSpace (d+1) → HomVec (d+1),
      ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ g y ∧ g y ≠ 0 ∧
        projPt (g y) = f (projPt (b y)) ∧
        ((∀ a, projPt (b y) ∉ T.Y a) → value D (g y) ≠ 0)

theorem OffMarks.power [NeZero r] {T : Crossings n r d} {D : ConePoly (d+1)}
    {f : HSpace n → HSpace (d+1)} (good : OffMarks T D f) (he : 0 < e) :
    ∃ (N : ℕ) (Z : Set (HSpace N)) (g : HSpace N → HSpace (d+1)),
      IsCompact Z ∧ HasCharts Z (d+1) ∧ g '' Z = f '' T.B ∧ PowerData (d+1) e D Z g := by
  obtain ⟨m,K,b,ok,van⟩ := T.kummer he
  obtain ⟨c,ch,im,all⟩ := ok.complete
  refine ⟨_,K.total,f ∘ base n r (d+1),c,ch,?_,?_⟩
  · rw [Set.image_comp,im,b]
  intro p hp
  obtain ⟨A,I,u,ha,atp,safe,map⟩ := all p hp
  have useU : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ u y ∧ u y ≠ 0 ∧ projPt (u y) ∈ T.B := by
    rw [← b]
    exact safe.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨g,lg⟩ := good u useU
  refine ⟨A,I,g,ha,atp,?_,?_⟩
  · filter_upwards [safe,lg] with y sy gy
    exact ⟨gy.1,gy.2.1,fun oy => gy.2.2.2 fun a h =>
      sy.2.2.2 oy a (van _ sy.2.1 a h)⟩
  have lim := ((coverPow_diff I e) 0).continuousAt.tendsto
  rw [power_zero I he] at lim
  filter_upwards [map,lim.eventually lg] with v eq gv
  exact gv.2.2.1.trans (congrArg f eq)
end SmallHodge.Normal.Kummer

namespace SupportDimension
open Set Filter Module OMA.S_wp_hodge_conjecture
open scoped ENNReal Topology
variable {n d : ℕ} {C : Set (HSpace n)}

abbrev HyperplaneRow (n : ℕ) := HyperRow (Fin (n+1) → ℂ)

def LiftChart.transverse (A : LiftChart C d) (L : HyperplaneRow n) : Prop :=
  ∀ u ∈ A.U, L (A.g u) = 0 → L.comp (fderiv ℂ A.g u) ≠ 0

theorem LiftChart.bad_dim (A : LiftChart C d) :
    dimH {L : HyperplaneRow n | ¬ A.transverse L} ≤ ((2*n : ℕ) : ℝ≥0∞) := by
  let D (u : HChartSpace d) := jetTest (A.g u) (fderiv ℂ A.g u)
  have sub : {L : HyperplaneRow n | ¬ A.transverse L} ⊆
      {L : HyperplaneRow n | ∃ u ∈ A.U, D u L = 0} := by
    intro L h
    by_contra no
    exact h (fun u hu zero van => no ⟨u,hu,(jet_zero _ _ _).mpr ⟨zero,van⟩⟩)
  refine (dimH_mono sub).trans (bad_parameters (D := D) (U := A.U) ?_ ?_)
  · intro u hu
    have l := complex_lip (complex_c1 A.lift.1 A.lift.2.1 hu)
    obtain ⟨r,hr,_,K,lip⟩ := complex_derivative_lipschitz A.lift.1 A.lift.2.1 hu
    have l' : LipschitzAt (fderiv ℂ A.g) u := ⟨K,_,Metric.closedBall_mem_nhds u hr,lip⟩
    exact jet_lip l l'
  intro u hu
  have h := augmented_injective (A.lift.2.2 u hu).1
    (A.lift.2.1.differentiableAt (A.lift.1.mem_nhds hu)) (A.inj _ hu)
  have eq := jet_kernel _ _ h
  rw [show finrank ℂ (Fin (n+1) → ℂ) = n+1 by rw [Module.finrank_pi,Fintype.card_fin]] at eq
  unfold D
  omega

def Transverse (C : Set (HSpace n)) (d : ℕ) (L : HyperplaneRow n) : Prop :=
  ∀ x ∈ C, ∃ A : LiftChart C d, x ∈ A.V ∧ A.transverse L

theorem HasCharts.bad_dim (atlas : HasCharts C d) :
    dimH {L : HyperplaneRow n | ¬ Transverse C d L} ≤ ((2*n : ℕ) : ℝ≥0∞) := by
  classical
  have local_data (x) (hx : x ∈ C) :
      ∃ (V : Set (HSpace n)) (B : Set (HyperplaneRow n)), V ∈ 𝓝[C] x ∧
        dimH B ≤ ((2*n : ℕ) : ℝ≥0∞) ∧ ∀ L ∉ B, ∀ y ∈ V,
          ∃ A : LiftChart C d, y ∈ A.V ∧ A.transverse L := by
    obtain ⟨A,m⟩ := atlas x hx
    exact ⟨A.V,_,mem_nhdsWithin_of_mem_nhds (A.op.mem_nhds m),A.bad_dim,
      fun _ good _ hy => ⟨A,hy,not_not.mp good⟩⟩
  choose! V B near low good using local_data
  obtain ⟨I,inc,ct,cov⟩ := TopologicalSpace.countable_cover_nhdsWithin near
  have sub : {L : HyperplaneRow n | ¬ Transverse C d L} ⊆ ⋃ i ∈ I, B i := by
    intro L bad
    by_contra out
    apply bad
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (cov hx)
    exact good i (inc hi) L (fun h => out (mem_iUnion₂.mpr ⟨i,hi,h⟩)) x hx'
  apply (dimH_mono sub).trans
  rw [dimH_bUnion ct]
  exact iSup₂_le fun i hi => low _ (inc hi)

theorem HasCharts.transverse_exists (atlas : HasCharts C d) :
    ∃ L : HyperplaneRow n, Transverse C d L := by
  by_contra! none
  have le := (dimH_mono (show (univ : Set (HyperplaneRow n)) ⊆
      {L : HyperplaneRow n | ¬ Transverse C d L} from fun x _ => none x)).trans atlas.bad_dim
  rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,hyper_finrank,
    Module.finrank_pi,Fintype.card_fin] at le
  have : 2*(n+1) ≤ 2*n := Nat.cast_le.mp le
  omega
end SupportDimension

namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {Y : Set (HSpace n)}

def coefficients (L : HyperRow (Fin (n+1) → ℂ)) (i : Fin (n+1)) : ℂ :=
  L (Pi.single i 1)

theorem hyper_sum (L : HyperRow (Fin (n+1) → ℂ)) (z : Fin (n+1) → ℂ) :
    ∑ i, coefficients L i * z i = L z := by
  have expand : ∑ i, z i • (Pi.single i 1 : Fin (n+1) → ℂ) = z := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne ne.symm]
    · simp
  calc
    _ = L (∑ i, z i • (Pi.single i 1 : Fin (n+1) → ℂ)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl)
    _ = _ := congrArg L expand

def equation (L : HyperRow (Fin (n+1) → ℂ)) := linearRow (coefficients L)

theorem eval_equation (L : HyperRow (Fin (n+1) → ℂ)) (z : Fin (n+1) → ℂ) :
    eval z (equation L) = L z :=
  (eval_linearRow _ _).trans (hyper_sum L z)

theorem homogeneous_equation (L : HyperRow (Fin (n+1) → ℂ)) :
    (equation L).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  exact fun i _ => (isHomogeneous_X ℂ i).C_mul _

def sectionOf (Y : Set (HSpace n)) (L : HyperRow (Fin (n+1) → ℂ)) :=
  cutSet Y (equation L)

theorem section_alg (alg : ProjAlg n Y) (L : HyperRow (Fin (n+1) → ℂ)) :
    ProjAlg n (sectionOf Y L) :=
  cutSet_alg alg (homogeneous_equation L)

theorem section_test {L : HyperRow (Fin (n+1) → ℂ)}
    {z : Fin (n+1) → ℂ} (hz : z ∈ coneOf Y) :
    projPt z ∈ sectionOf Y L ↔ L z = 0 := by
  rw [← eval_equation]
  exact ⟨fun h => cutSet_zero (S := Y) (homogeneous_equation L) z ⟨hz.1,h⟩,
    fun h => ⟨hz.2,z,hz.1,rfl,h⟩⟩

theorem section_nonempty (atlas : HasCharts Y (d+1)) (alg : ProjAlg n Y)
    (ne : Y.Nonempty) (L : HyperRow (Fin (n+1) → ℂ)) : (sectionOf Y L).Nonempty := by
  by_contra empty
  have small : SmallSupport n 0 Y := by
    refine ⟨alg,fun _ => coefficients L,?_⟩
    intro z hz hy
    exact ⟨0,fun h => empty ⟨projPt z,(section_test (Y := Y) ⟨hz,hy⟩).mpr
      ((hyper_sum L z).symm.trans h)⟩⟩
  have le : 2*(d+1) ≤ 2*0 := Nat.cast_le.mp ((atlas.dim_lower ne).trans (dim_of_small small))
  omega
end SupportDimension

namespace SupportDimension
open Set OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)} {L : HyperRow (Fin (n+1) → ℂ)}

theorem LiftChart.slice_at (A : LiftChart C (d+1)) {u} (hu : u ∈ A.U)
    (zero : L (A.g u) = 0) (nz : L.comp (fderiv ℂ A.g u) ≠ 0) :
    ∃ D : LiftChart (sectionOf C L) d, projPt (A.g u) ∈ D.V := by
  let F := L ∘ A.g
  have smooth : ContDiffAt ℂ 1 F u :=
    L.contDiff.contDiffAt.comp u (complex_c1 A.lift.1 A.lift.2.1 hu)
  have ne : fderiv ℂ F u ≠ 0 := by
    have e : fderiv ℂ F u = L.comp (fderiv ℂ A.g u) :=
      (L.hasFDerivAt.comp u (A.lift.2.1.differentiableAt (A.lift.1.mem_nhds hu)).hasFDerivAt).fderiv
    exact e ▸ nz
  obtain ⟨G⟩ := level_patch A.lift.1 hu (show F u = 0 from zero) smooth ne
  let f (v) := projPt (A.g v)
  obtain ⟨W,ow,eq⟩ := A.relative_open G.op G.sub
  have through : f u ∈ W :=
    (show f u ∈ C ∩ W by rw [← eq]; exact ⟨u,G.mem,rfl⟩).2
  have gw : MapsTo G.p G.I A.U := fun t ht => G.sub (G.hit _ ht).1
  have lift : HolLiftInto (sectionOf C L) G.I (A.g ∘ G.p) := by
    refine ⟨G.oi,A.lift.2.1.comp G.diff gw,?_⟩
    intro t ht
    have cone : A.g (G.p t) ∈ coneOf C := A.lift.2.2 _ (gw ht)
    exact ⟨cone.1,(section_test cone).mpr (G.hit t ht).2⟩
  have image : (fun t => f (G.p t)) '' G.I = sectionOf C L ∩ W := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨(lift.2.2 t ht).2,?_⟩
      exact (show f (G.p t) ∈ C ∩ W by
        rw [← eq]; exact ⟨_,(G.hit t ht).1,rfl⟩).2
    rintro ⟨hx,wx⟩
    obtain ⟨v,hv,rfl⟩ := (show x ∈ f '' G.B by rw [show f '' G.B = C ∩ W from eq]; exact ⟨hx.1,wx⟩)
    have z : F v = 0 := (section_test (Y := C) (A.lift.2.2 v (G.sub hv))).mp hx
    obtain ⟨hit,back⟩ := G.right v hv z
    exact ⟨_,hit,congrArg f back⟩
  have incl : sectionOf C L ∩ W ⊆ C ∩ A.V := by
    rw [← image,← A.image]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,gw ht,rfl⟩
  have co : ContinuousOn (G.P ∘ A.h) (sectionOf C L ∩ W) :=
    G.P.continuous.comp_continuousOn (A.cont.mono incl)
  refine ⟨⟨G.I,W,A.g ∘ G.p,G.P ∘ A.h,lift,ow,image,co,?_,?_⟩,through⟩
  · intro t ht
    change G.P (A.h (projPt (A.g (G.p t)))) = t
    rw [A.ret _ (gw ht),G.left _ ht]
  intro t ht
  have dg := ((G.diff.differentiableAt (G.oi.mem_nhds ht)).restrictScalars ℝ).hasFDerivAt
  have df := ((lift_c1 A.lift (gw ht)).differentiableAt one_ne_zero).hasFDerivAt
  change Function.Injective (fderiv ℝ (f ∘ G.p) t)
  have chain : fderiv ℝ (f ∘ G.p) t = (fderiv ℝ f (G.p t)).comp (fderiv ℝ G.p t) :=
    (df.comp t dg).fderiv
  rw [chain]
  exact (A.inj _ (gw ht)).comp (G.inj ht)
end SupportDimension

namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SupportLiftBase
open SupportDimension.Facts MvPolynomial
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HyperplaneRow n}

theorem Transverse.charts (good : Transverse Y (d+1) L) :
    HasCharts (sectionOf Y L) d := by
  intro x hx
  obtain ⟨A,mem,t⟩ := good _ hx.1
  obtain ⟨hu,eq⟩ := A.coordinate ⟨hx.1,mem⟩
  have zero := (section_test (L := L) (Y := Y) (A.lift.2.2 _ hu)).mp (eq.symm ▸ hx)
  obtain ⟨D,v⟩ := A.slice_at hu zero (t _ hu zero)
  exact ⟨D,eq ▸ v⟩
end SupportDimension

namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}

abbrev SegreIndex (r n m : ℕ) := Fin (r+1) × Fin (n+1) ≃ Fin (m+1)
variable (e : SegreIndex r n m)

def pairIndex : SegreIndex n r m := (Equiv.prodComm _ _).trans e

def tensor (x : HomVec r) (y : HomVec n) : HomVec m :=
  fun i => x (e.symm i).1 * y (e.symm i).2

lemma tensor_apply (x : HomVec r) (y : HomVec n) (l i) :
    tensor e x y (e (l,i)) = x l * y i := by simp [tensor]

lemma tensor_ne {x : HomVec r} {y : HomVec n} (hx : x ≠ 0) (hy : y ≠ 0) :
    tensor e x y ≠ 0 := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  intro h
  apply mul_ne_zero (show x l ≠ 0 from hl) (show y i ≠ 0 from hi)
  rw [← tensor_apply e,h,Pi.zero_apply]

def traceFn (P : HSpace m) : HSpace n :=
  fun ij => ∑ k, P (e (k,ij.1),e (k,ij.2))

lemma traceFn_smooth : ContDiff ℝ ∞ (traceFn e) := by
  apply contDiff_pi.mpr
  intro ij
  exact ContDiff.sum fun k _ =>
    (ContinuousLinearMap.proj (e (k,ij.1),e (k,ij.2)) : HSpace m →L[ℝ] ℂ).contDiff

def traceMatrix : C(HSpace m,HSpace n) := ⟨traceFn e,(traceFn_smooth e).continuous⟩

lemma trace_regular : ContDiff ℝ ∞ (traceMatrix e) := traceFn_smooth e

lemma tensor_norm_sum (x : HomVec r) (y : HomVec n) (a : HomVec m)
    (h : ∀ i j, a (e (i,j)) = x i * y j) :
    (∑ k, a k * star (a k)) = (∑ i, x i * star (x i)) * (∑ j, y j * star (y j)) := by
  rw [← Equiv.sum_comp e (fun k => a k * star (a k)),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h,star_mul']
  ring

lemma trace_point (x : HomVec r) (y : HomVec n) (a : HomVec m)
    (nx : x ≠ 0) (h : ∀ i j, a (e (i,j)) = x i * y j) :
    traceMatrix e (projPt a) = projPt y := by
  funext ij
  change (∑ i, a (e (i,ij.1)) * star (a (e (i,ij.2))) /
    (∑ k, a k * star (a k))) = y ij.1 * star (y ij.2) / (∑ j, y j * star (y j))
  have hn : (∑ i, a (e (i,ij.1)) * star (a (e (i,ij.2)))) =
      (∑ i, x i * star (x i)) * (y ij.1 * star (y ij.2)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [h,h,star_mul']
    ring
  rw [← Finset.sum_div,hn,tensor_norm_sum e x y a h,mul_div_mul_left _ _ (normSum_ne_zero' nx)]

lemma trace_inj (A : LiftChart X a) (f : HSpace m → HSpace r)
    (reg : ContDiff ℝ ∞ f) (T : HChartSpace q →L[ℂ] HChartSpace a)
    {g : HChartSpace q → HSpace m} {w} (hw : T w ∈ A.U) (dg : DifferentiableAt ℝ g w)
    (hg : (f ∘ g) =ᶠ[𝓝 w] ((fun t => projPt (A.g t)) ∘ T))
    {v u} (h : fderiv ℝ g w v = fderiv ℝ g w u) : T v = T u := by
  have dT := (T.hasFDerivAt (x := w)).restrictScalars ℝ
  have eq := hg.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp w (reg.differentiable (by simp) _) dg,
      fderiv_comp w ((A.smooth hw).differentiableAt (by simp)) dT.differentiableAt,
      dT.fderiv] at eq
  apply A.inj _ hw
  exact (DFunLike.congr_fun eq v).symm.trans
    ((congrArg (fderiv ℝ f (g w)) h).trans (DFunLike.congr_fun eq u))
end SmallHodge.Padding

-- ChowFunctions
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}

abbrev PR (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
abbrev Fn (n : ℕ) := Vec n → ℂ

def evaluate (n : ℕ) : PR n →+* Fn n where
  toFun p z := MvPolynomial.eval z p
  map_zero' := funext fun z => map_zero (MvPolynomial.eval z)
  map_one' := funext fun z => map_one (MvPolynomial.eval z)
  map_add' _ _ := funext fun z => map_add (MvPolynomial.eval z) _ _
  map_mul' _ _ := funext fun z => map_mul (MvPolynomial.eval z) _ _

scoped instance evalAlg (n : ℕ) : Algebra (PR n) (Fn n) := (evaluate n).toAlgebra

lemma smul_val (p : PR n) (f : Fn n) (z : Vec n) :
    (p • f) z = MvPolynomial.eval z p * f z := rfl

lemma smul_C (c : ℂ) (f : Fn n) : (MvPolynomial.C c : PR n) • f = c • f := by
  funext z
  rw [smul_val,MvPolynomial.eval_C]
  rfl
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}

lemma smul_cone (h : z ∈ coneOf S) {a : ℂ} (na : a ≠ 0) :
    a • z ∈ coneOf S :=
  ⟨smul_ne_zero na h.1,by rw [projPt_smul _ na]; exact h.2⟩

lemma cone_scale {a : ℂ} (na : a ≠ 0) : a • z ∈ coneOf S ↔ z ∈ coneOf S :=
  ⟨fun h => by simpa only [inv_smul_smul₀ na] using smul_cone h (inv_ne_zero na),
   fun h => smul_cone h na⟩

structure Section (S : Set (HSpace n)) (m : ℕ) (f : Fn n) : Prop where
  off : ∀ z, z ∉ coneOf S → f z = 0
  scale : ∀ a : ℂ, a ≠ 0 → ∀ z, f (a • z) = a^m * f z
  hol : ∀ {k : ℕ} {U : Set (HChartSpace k)} {u : HChartSpace k → Vec n},
    HolLiftInto S U u → DifferentiableOn ℂ (f ∘ u) U

def space (S : Set (HSpace n)) (m : ℕ) : Submodule ℂ (Fn n) where
  carrier := {f | Section S m f}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ _ => (mul_zero _).symm,
    fun _ => differentiableOn_const _⟩
  add_mem' := by
    intro f g hf hg
    change Section S m f at hf
    change Section S m g at hg
    refine ⟨fun z h => by rw [Pi.add_apply,hf.off _ h,hg.off _ h,zero_add],?_,
      fun h => (hf.hol h).add (hg.hol h)⟩
    intro a ha z
    rw [Pi.add_apply,Pi.add_apply,hf.scale _ ha,hg.scale _ ha,mul_add]
  smul_mem' := by
    intro c f hf
    change Section S m f at hf
    refine ⟨fun z h => by rw [Pi.smul_apply,hf.off _ h,smul_zero],?_,
      fun h => (hf.hol h).const_smul c⟩
    intro a ha z
    simp only [Pi.smul_apply,smul_eq_mul,hf.scale a ha]
    ring

lemma Section.poly {p : PR n} (h : Section S m f) (hp : p.IsHomogeneous j) :
    Section S (j+m) (p • f) := by
  refine ⟨fun z hz => by rw [smul_val,h.off z hz,mul_zero],?_,?_⟩
  · intro a ha z
    rw [smul_val,smul_val,Facts.eval_smul hp,h.scale a ha,pow_add]
    ring
  intro k U u hu
  exact (differentiable_eval hu.2.1 p).mul (h.hol hu)

lemma Section.mul (h : Section S m f) (q : Section S j g) : Section S (m+j) (f*g) := by
  refine ⟨fun z hz => by rw [Pi.mul_apply,h.off z hz,zero_mul],?_,fun u => (h.hol u).mul (q.hol u)⟩
  intro a ha z
  rw [Pi.mul_apply,Pi.mul_apply,h.scale a ha,q.scale a ha,pow_add]
  ring
end SmallHodge.Chow

-- ChowRestrict
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
open scoped Classical

def cut (S : Set (HSpace n)) : Fn n →ₗ[PR n] Fn n where
  toFun f := Set.indicator (coneOf S) f
  map_add' f g := by
    funext z
    by_cases h : z ∈ coneOf S <;> simp [h]
  map_smul' p f := by
    funext z
    by_cases h : z ∈ coneOf S <;> simp [h,smul_val]

lemma cut_mem (f : Fn n) (h : z ∈ coneOf S) : cut S f z = f z := indicator_of_mem h f

lemma cut_off (f : Fn n) (h : z ∉ coneOf S) : cut S f z = 0 := indicator_of_notMem h f

lemma cut_eq : cut S f = cut S g ↔ EqOn f g (coneOf S) := by
  refine ⟨fun e z h => (cut_mem f h).symm.trans ((congrFun e z).trans (cut_mem g h)),?_⟩
  intro h
  funext z
  by_cases hz : z ∈ coneOf S
  · rw [cut_mem _ hz,cut_mem _ hz,h hz]
  rw [cut_off _ hz,cut_off _ hz]

lemma cut_scale {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z ∈ coneOf S, f (a • z) = a^m * f z) :
    ∀ z, cut S f (a • z) = a^m * cut S f z := by
  intro z
  by_cases hz : z ∈ coneOf S
  · rw [cut_mem _ hz,cut_mem _ (smul_cone hz ha),h _ hz]
  rw [cut_off _ hz,cut_off _ (mt (cone_scale ha).mp hz),mul_zero]

lemma cut_hol {U : Set (HChartSpace k)} {u : HChartSpace k → Vec n}
    (h : HolLiftInto S U u) (hd : DifferentiableOn ℂ (f ∘ u) U) :
    DifferentiableOn ℂ ((cut S f) ∘ u) U :=
  hd.congr fun x hx => cut_mem f (h.2.2 _ hx)

lemma lift_incl {U : Set (HChartSpace k)} {u : HChartSpace k → Vec n}
    (inc : D ⊆ S) (h : HolLiftInto D U u) : HolLiftInto S U u :=
  ⟨h.1,h.2.1,fun x hx => ⟨(h.2.2 _ hx).1,inc (h.2.2 _ hx).2⟩⟩

lemma Section.restrict (h : Section S m f) (inc : D ⊆ S) :
    Section D m (cut D f) :=
  ⟨fun _ => cut_off _,fun a ha => cut_scale ha (fun z _ => h.scale a ha z),
   fun u => cut_hol u (h.hol (lift_incl inc u))⟩

def allSections (S : Set (HSpace n)) := {f | ∃ m, Section S m f}

def spanSections (S : Set (HSpace n)) : Submodule (PR n) (Fn n) :=
  Submodule.span (PR n) (allSections S)

lemma Section.mem (h : Section S m f) : f ∈ spanSections S := Submodule.subset_span ⟨m,h⟩
end SmallHodge.Chow

-- ChowWeights
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
open Module MvPolynomial

def dilation (n : ℕ) : Module.End ℂ (Fn n) where
  toFun f z := f ((2 : ℂ) • z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def others (n m : ℕ) : Submodule ℂ (Fn n) :=
  ⨆ (a : ℂ) (_ : a ≠ 2^m), (dilation n).eigenspace a

lemma Section.eigen (h : Section S m f) :
    f ∈ (dilation n).eigenspace ((2 : ℂ)^m) :=
  Module.End.mem_eigenspace_iff.mpr (funext (h.scale 2 (by norm_num)))

lemma Section.other (h : Section S j f) (ne : j ≠ m) : f ∈ others n m := by
  have neq : (2 : ℂ)^j ≠ 2^m := by
    intro e
    have p : (2 : ℕ)^j = 2^m := by exact_mod_cast e
    exact ne ((pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective p)
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem neq h.eigen)

lemma Section.zero_of_other (h : Section S m f) (a : f ∈ others n m) : f = 0 :=
  Submodule.disjoint_def.mp ((dilation n).eigenspaces_iSupIndep ((2 : ℂ)^m)) f h.eigen a
variable {N : Submodule (PR n) (Fn n)}

def LiftAt (S D : Set (HSpace n)) (m : ℕ) (N : Submodule (PR n) (Fn n)) (f : Fn n) : Prop :=
  ∃ b ∈ N, Section S m b ∧ cut D (f-b) ∈ others n m

lemma lift_zero (S D : Set (HSpace n)) (m : ℕ) (N : Submodule (PR n) (Fn n)) :
    LiftAt S D m N 0 := ⟨0,N.zero_mem,(space S m).zero_mem,by simp⟩

lemma LiftAt.add (h : LiftAt S D m N f) (q : LiftAt S D m N g) :
    LiftAt S D m N (f+g) := by
  obtain ⟨b,hb,sb,eb⟩ := h
  obtain ⟨c,hc,sc,ec⟩ := q
  refine ⟨b+c,N.add_mem hb hc,(space S m).add_mem sb sc,?_⟩
  rw [add_sub_add_comm,map_add]
  exact (others n m).add_mem eb ec

lemma lift_single (sub : D ⊆ S) (h : Section S j f) (a : f ∈ N) : LiftAt S D m N f := by
  by_cases e : j = m
  · subst j
    exact ⟨f,a,h,by simp⟩
  exact ⟨0,N.zero_mem,(space S m).zero_mem,by rw [sub_zero]; exact (h.restrict sub).other e⟩

lemma lift_multiple (sub : D ⊆ S) (h : Section S j f) (a : f ∈ N) (p : PR n) :
    LiftAt S D m N (p • f) := by
  suffices ∀ I : Finset ℕ, LiftAt S D m N ((∑ i ∈ I, homogeneousComponent i p) • f) by
    simpa only [sum_homogeneousComponent] using this (Finset.range (p.totalDegree+1))
  intro I
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty,zero_smul]; exact lift_zero _ _ _ _
  | @insert i J ne ih =>
    rw [Finset.sum_insert ne,add_smul]
    exact (lift_single sub (h.poly (homogeneousComponent_isHomogeneous _ _))
      (N.smul_mem _ a)).add ih

theorem homogeneous_lift {U : Set (Fn n)} (sub : D ⊆ S) (hu : U ⊆ allSections S)
    (h : f ∈ Submodule.span (PR n) U) (goal : Section D m (cut D f)) :
    ∃ b ∈ Submodule.span (PR n) U, Section S m b ∧ cut D f = cut D b := by
  let N := Submodule.span (PR n) U
  have gen : ∀ p : PR n, LiftAt S D m N (p • f) := by
    clear goal
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj⟩ := hu hx
      exact lift_multiple sub hj (Submodule.subset_span hx)
    | zero => intro p; rw [smul_zero]; exact lift_zero _ _ _ _
    | add x y _ _ a b => intro p; rw [smul_add]; exact (a p).add (b p)
    | smul c x _ a => intro p; rw [smul_smul]; exact a _
  have u := gen 1
  rw [one_smul] at u
  obtain ⟨b,hb,sb,e⟩ := u
  rw [map_sub] at e
  have a : Section D m (cut D f - cut D b) := (space D m).sub_mem goal (sb.restrict sub)
  exact ⟨b,hb,sb,sub_eq_zero.mp (a.zero_of_other e)⟩
end SmallHodge.Chow

-- ChowCollapse
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {w : Vec n} {D : Set (HSpace r)} {f g : Fn r}

structure Collapse (S : Set (HSpace n)) (w : Vec n) (r : ℕ) where
  y : Vec n → Vec r
  coord : Fin (r+1) → PR n
  hom : ∀ i, (coord i).IsHomogeneous 2
  value : ∀ z i, eval z (coord i) = y z i
  zero : y w = 0

namespace Collapse
variable (A : Collapse S w r)

def Seen (D : Set (HSpace r)) (k : ℕ) (f : Fn r) : Prop :=
  ∃ b : Fn r, Section D k b ∧ f - b ∈ others r k ∧
    ∃ p : PR n, p.IsHomogeneous (2*k) ∧ eval w p = 0 ∧
      ∀ z ∈ coneOf S, eval z p = b (A.y z)

lemma seen_zero (D : Set (HSpace r)) (k : ℕ) : A.Seen D k 0 :=
  ⟨0,(space D k).zero_mem,by simp,0,isHomogeneous_zero _ _ _,
    map_zero _,fun _ _ => map_zero _⟩

lemma seen_add (h : A.Seen D k f) (q : A.Seen D k g) : A.Seen D k (f+g) := by
  obtain ⟨a,ha,hb,p,hp,wp,ep⟩ := h
  obtain ⟨b,sa,sb,q,hq,wq,eq⟩ := q
  refine ⟨a+b,(space D k).add_mem ha sa,?_,p+q,hp.add hq,?_,?_⟩
  · rw [add_sub_add_comm]
    exact add_mem hb sb
  · rw [map_add,wp,wq,zero_add]
  intro z hz
  rw [map_add,ep _ hz,eq _ hz,Pi.add_apply]

lemma seen_degree (h : Section D m f) (e : m = k →
    ∃ p : PR n, p.IsHomogeneous (2*k) ∧ eval w p = 0 ∧
      ∀ z ∈ coneOf S, eval z p = f (A.y z)) : A.Seen D k f := by
  by_cases eq : m = k
  · exact ⟨f,eq ▸ h,by simp,e eq⟩
  exact ⟨0,(space D k).zero_mem,by rw [sub_zero]; exact h.other eq,0,
    isHomogeneous_zero _ _ _,map_zero _,fun _ _ => map_zero _⟩

theorem seen_poly (q : PR r) (h : Section D m f) (p : PR n) (hp : p.IsHomogeneous (2*m))
    (wp : m = k → eval w p = 0) (ep : ∀ z ∈ coneOf S, eval z p = f (A.y z)) :
    A.Seen D k (q • f) := by
  induction q using MvPolynomial.induction_on generalizing m f p with
  | C c =>
    rw [smul_C]
    apply A.seen_degree (show Section D m (c • f) from (space D m).smul_mem c h)
    intro e
    refine ⟨C c * p,by rw [← e]; exact hp.C_mul c,?_,?_⟩
    · rw [map_mul,wp e,mul_zero]
    intro z hz
    rw [map_mul,eval_C,ep _ hz]
    rfl
  | add a b ia ib =>
    rw [add_smul]
    exact A.seen_add (ia h p hp wp ep) (ib h p hp wp ep)
  | mul_X q i ih =>
    rw [mul_smul]
    apply ih (h.poly (isHomogeneous_X ℂ i)) (A.coord i * p)
    · rw [mul_add,mul_one]
      exact (A.hom i).mul hp
    · intro _
      rw [map_mul,A.value,A.zero,Pi.zero_apply,zero_mul]
    intro z hz
    rw [map_mul,A.value,ep _ hz,smul_val,eval_X]
end Collapse
end SmallHodge.Chow

-- ChowBalls
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
open Metric

structure Ball (S : Set (HSpace n)) (d : ℕ) where
  A : LiftChart S d
  y : HChartSpace d
  r : ℝ
  pos : 0 < r
  sub : closedBall y r ⊆ A.U
  W : Set (HSpace n)
  op : IsOpen W
  image : (fun u => projPt (A.g u)) '' ball y r = S ∩ W

lemma small_ball (h : HasCharts S d) (x : ↥S) : ∃ B : Ball S d, x.val ∈ B.W := by
  obtain ⟨A,mem⟩ := h x.val x.property
  obtain ⟨hu,eq⟩ := A.coordinate ⟨x.property,mem⟩
  obtain ⟨r,pos,sub⟩ := nhds_basis_closedBall.mem_iff.mp (A.lift.1.mem_nhds hu)
  obtain ⟨W,op,e⟩ := A.relative_open (isOpen_ball (x := A.h x.val) (ε := r))
    (ball_subset_closedBall.trans sub)
  have hx : x.val ∈ S ∩ W := by rw [← e]; exact ⟨_,mem_ball_self pos,eq⟩
  exact ⟨⟨A,_,r,pos,sub,W,op,e⟩,hx.2⟩

structure Balls (S : Set (HSpace n)) (d : ℕ) where
  I : Type
  finite : Finite I
  B : I → Ball S d
  cover : ∀ x ∈ S, ∃ i, x ∈ (B i).W

theorem cover_balls (h : HasCharts S d) (comp : IsCompact S) : Nonempty (Balls S d) := by
  choose B hb using small_ball h
  obtain ⟨t,cov⟩ := comp.elim_finite_subcover (fun x => (B x).W) (fun x => (B x).op)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hb _⟩)
  refine ⟨⟨↥t,inferInstance,fun i => B i.val,?_⟩⟩
  intro x hx
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (cov hx)
  exact ⟨⟨i,hi⟩,mem⟩
variable (P : Balls S d)

lemma Section.same (h : Section S 0 f) {w} (hz : z ≠ 0) (hw : w ≠ 0)
    (e : projPt z = projPt w) : f z = f w := by
  obtain ⟨c,nc,rfl⟩ := Facts.exists_smul_of_projPt_eq hz hw e
  rw [h.scale c nc,pow_zero,one_mul]

lemma Balls.in_chart (hz : z ∈ coneOf S) :
    ∃ i, ∃ u ∈ ball (P.B i).y (P.B i).r, projPt ((P.B i).A.g u) = projPt z := by
  obtain ⟨i,mem⟩ := P.cover _ hz.2
  exact ⟨i,show projPt z ∈ (fun u => projPt ((P.B i).A.g u)) '' ball (P.B i).y (P.B i).r
    by rw [(P.B i).image]; exact ⟨hz.2,mem⟩⟩
include P in
theorem Balls.compact_values (h : Section S 0 f) : IsCompact (f '' coneOf S) := by
  let _ := P.finite
  have eq : f '' coneOf S = ⋃ i, (f ∘ (P.B i).A.g) '' closedBall (P.B i).y (P.B i).r := by
    ext a
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨i,u,hu,e⟩ := P.in_chart hz
      have b := ball_subset_closedBall hu
      exact mem_iUnion.mpr ⟨i,u,b,h.same ((P.B i).A.lift.2.2 u ((P.B i).sub b)).1 hz.1 e⟩
    intro ha
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp ha
    exact ⟨_,(P.B i).A.lift.2.2 u ((P.B i).sub hu),rfl⟩
  rw [eq]
  exact isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    ((h.hol (P.B i).A.lift).continuousOn.mono (P.B i).sub)
end SmallHodge.Chow

-- ChowSamples
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
open Metric
variable (P : Balls S d)

def Balls.sample : space S 0 →ₗ[ℂ] (P.I → ℂ) where
  toFun f i := f.val ((P.B i).A.g (P.B i).y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Balls.sample_injective : Function.Injective P.sample := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a zero
  let f := a.val
  have h : Section S 0 f := a.property
  apply Subtype.ext
  funext z
  change f z = 0
  by_cases hz : z ∈ coneOf S
  · obtain ⟨v,⟨w,hw,rfl⟩,mx⟩ := (P.compact_values h).exists_isMaxOn
      ⟨_,z,hz,rfl⟩ continuous_norm.continuousOn
    obtain ⟨i,u,hu,e⟩ := P.in_chart hw
    let B := P.B i
    have inc : ball B.y B.r ⊆ B.A.U := ball_subset_closedBall.trans B.sub
    have eu : (f ∘ B.A.g) u = f w :=
      h.same (B.A.lift.2.2 u (inc hu)).1 hw.1 e
    have high : IsMaxOn (norm ∘ (f ∘ B.A.g)) (ball B.y B.r) u := by
      intro y hy
      simp only [Function.comp_apply]
      rw [show f (B.A.g u) = f w from eu]
      exact mx ⟨B.A.g y,B.A.lift.2.2 _ (inc hy),rfl⟩
    have abs := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_ball B.y B.r).isPreconnected isOpen_ball
      ((h.hol B.A.lift).mono inc) hu high (mem_ball_self B.pos)
    change ‖f (B.A.g B.y)‖ = ‖f (B.A.g u)‖ at abs
    have vanish : f (B.A.g B.y) = 0 := congrFun zero i
    rw [vanish,norm_zero,show f (B.A.g u) = f w from eu] at abs
    exact norm_le_zero_iff.mp ((show ‖f z‖ ≤ ‖f w‖ from mx ⟨z,hz,rfl⟩).trans_eq abs.symm)
  exact h.off z hz

theorem zero_fg (h : HasCharts S d) (comp : IsCompact S) :
    (Submodule.span (PR n) (↑(space S 0) : Set (Fn n))).FG := by
  obtain ⟨B⟩ := cover_balls h comp
  let _ := B.finite
  have fin : FiniteDimensional ℂ (space S 0) :=
    FiniteDimensional.of_injective B.sample B.sample_injective
  obtain ⟨U,fU,e⟩ := Submodule.fg_def.mp (Submodule.FG.of_finite (N := space S 0))
  refine Submodule.fg_def.mpr ⟨U,fU,?_⟩
  apply le_antisymm
  · exact Submodule.span_mono (fun _ hu => e ▸ Submodule.subset_span hu)
  apply Submodule.span_le.mpr
  intro a ha
  have hx : a ∈ Submodule.span ℂ U := e.symm ▸ (show a ∈ space S 0 from ha)
  clear ha
  induction hx using Submodule.span_induction with
  | mem a h => exact Submodule.subset_span h
  | zero => exact zero_mem _
  | add a b _ _ x y => exact add_mem x y
  | smul c x _ ih =>
    rw [← smul_C]
    exact Submodule.smul_mem _ _ ih
end SmallHodge.Chow

-- ChowPoints
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

lemma nonzero_on_points (t : Transverse S 0 L) (hz : z ∈ coneOf S) : L z ≠ 0 := by
  obtain ⟨A,mem,tr⟩ := t _ hz.2
  obtain ⟨hu,eu⟩ := A.coordinate ⟨hz.2,mem⟩
  obtain ⟨a,na,e⟩ := Facts.exists_smul_of_projPt_eq hz.1 (A.lift.2.2 _ hu).1 eu.symm
  intro h
  rw [e,map_smul,smul_eq_mul] at h
  apply tr _ hu ((mul_eq_zero.mp h).resolve_left na)
  ext v
  rw [Subsingleton.elim v 0,map_zero,map_zero]

lemma point_divide (t : Transverse S 0 L) (h : Section S (m+1) f) :
    ∃ g, Section S m g ∧ equation L • g = f := by
  let g (w : Vec n) := f w / L w
  refine ⟨g,⟨fun w hw => by simp [g,h.off w hw],?_,?_⟩,?_⟩
  · intro a ha w
    simp only [g,h.scale a ha,map_smul,smul_eq_mul,pow_succ]
    by_cases e : L w = 0
    · simp [e]
    field_simp
  · intro k U u hu
    have dl := L.differentiable.comp_differentiableOn hu.2.1
    have nz (v) (hv : v ∈ U) : (L ∘ u) v ≠ 0 := nonzero_on_points t (hu.2.2 _ hv)
    simp only [Function.comp_def,g,div_eq_mul_inv]
    exact (h.hol hu).mul (dl.inv nz)
  funext w
  rw [smul_val,eval_equation]
  by_cases hw : w ∈ coneOf S
  · exact mul_div_cancel₀ _ (nonzero_on_points t hw)
  simp [g,h.off w hw]

lemma points_fg (ch : HasCharts S 0) (comp : IsCompact S) : (spanSections S).FG := by
  obtain ⟨L,t⟩ := ch.transverse_exists
  let N := Submodule.span (PR n) (↑(space S 0) : Set (Fn n))
  suffices spanSections S = N from this.symm ▸ zero_fg ch comp
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨m,h⟩
    change f ∈ N
    induction m generalizing f with
    | zero => exact Submodule.subset_span h
    | succ m ih =>
      obtain ⟨g,hg,rfl⟩ := point_divide t h
      exact N.smul_mem _ (ih hg)
  exact Submodule.span_mono fun _ hf => ⟨0,hf⟩

lemma compact_cut (L : HyperplaneRow n) (comp : IsCompact S) : IsCompact (sectionOf S L) := by
  let H := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ MvPolynomial.eval z (equation L) = 0}
  have alg : ProjAlg n H := by
    refine ⟨{equation L},?_,?_⟩
    · rintro p hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact ⟨1,homogeneous_equation L⟩
    intro x
    simp [H]
  exact comp.inter_right (SmallNerve.isCompact_of_projAlg alg).isClosed
end SmallHodge.Chow

-- ChowCancel
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

def Along (S : Set (HSpace n)) (f : Fn n) (z : Vec n) : Prop :=
  ∀ {k : ℕ} {U : Set (HChartSpace k)} {u : HChartSpace k → Vec n}
    {x : HChartSpace k}, HolLiftInto S U u → x ∈ U → u x = z →
      DifferentiableAt ℂ (f ∘ u) x

lemma lift_scale (h : HolLiftInto S U u) {a : ℂ} (na : a ≠ 0) :
    HolLiftInto S U (fun t => a • u t) :=
  ⟨h.1,h.2.1.const_smul a,fun t ht => smul_cone (h.2.2 t ht) na⟩

lemma cancel (t : Transverse S d L) (hz : z ∈ coneOf S)
    (hf : Along S f z) (hg : Along S g z)
    (eq : ∀ᶠ w in 𝓝 z, w ∈ coneOf S → L w * f w = L w * g w) :
    f z = g z := by
  obtain ⟨A,mem,tr⟩ := t _ hz.2
  obtain ⟨hu,eu⟩ := A.coordinate ⟨hz.2,mem⟩
  obtain ⟨a,na,e⟩ := Facts.exists_smul_of_projPt_eq hz.1 (A.lift.2.2 _ hu).1 eu.symm
  let h := lift_scale A.lift na
  let v (x) := a • A.g x
  let y := A.h (projPt z)
  have lim : Tendsto v (𝓝 y) (𝓝 z) := by
    conv_rhs => rw [e]
    exact h.2.1.continuousOn.continuousAt (h.1.mem_nhds hu)
  by_contra miss
  have fun_ne {F G : HChartSpace d → ℂ} (cf : ContinuousAt F y) (cg : ContinuousAt G y)
      (ne : F y ≠ G y) : ∀ᶠ x in 𝓝 y, F x ≠ G x := by
    simpa only [Pi.sub_apply,ne_eq,sub_eq_zero] using
      (cf.sub cg).eventually_ne (sub_ne_zero.mpr ne)
  have no : ∀ᶠ x in 𝓝 y, f (v x) ≠ g (v x) :=
    fun_ne (hf h hu e.symm).continuousAt (hg h hu e.symm).continuousAt
      (show f (v y) ≠ g (v y) by rw [show v y = z from e.symm]; exact miss)
  have zero : ∀ᶠ x in 𝓝 y, L (A.g x) = 0 := by
    filter_upwards [lim.eventually eq,h.1.mem_nhds hu,no] with x he hx hn
    have p : L (a • A.g x) = 0 := by
      by_contra ne
      exact hn (mul_left_cancel₀ ne (he (h.2.2 _ hx)))
    rw [map_smul,smul_eq_mul] at p
    exact (mul_eq_zero.mp p).resolve_left na
  apply tr y hu zero.self_of_nhds
  have left := L.hasFDerivAt.comp y (A.lift.2.1.differentiableAt (A.lift.1.mem_nhds hu)).hasFDerivAt
  have right : HasFDerivAt (L ∘ A.g) (0 : HChartSpace d →L[ℂ] ℂ) y :=
    (hasFDerivAt_const _ _).congr_of_eventuallyEq zero
  exact left.unique right
end SmallHodge.Chow

-- ChowLocal
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

def par (A : LiftChart S d) (z : Vec n) := A.h (projPt z)

lemma par_lim (A : LiftChart S d) (hz : z ∈ coneOf S) (mem : projPt z ∈ A.V) :
    Tendsto (par A) (𝓝[coneOf S] z) (𝓝 (par A z)) := by
  have l : Tendsto projPt (𝓝[coneOf S] z) (𝓝 (projPt z)) :=
    (proj_smooth hz.1).continuousAt.continuousWithinAt
  have t : Tendsto projPt (𝓝[coneOf S] z) (𝓝[S ∩ A.V] (projPt z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨l,?_⟩
    filter_upwards [self_mem_nhdsWithin,l.eventually (A.op.eventually_mem mem)] with w hw h
    exact ⟨hw.2,h⟩
  exact (A.cont _ ⟨hz.2,mem⟩).tendsto.comp t

def rescale (A : LiftChart S d) (i : Fin (n+1)) (m : ℕ) (q : HChartSpace d → ℂ) (z : Vec n) :=
  (z i / A.g (par A z) i)^m * q (par A z)

lemma rescale_along (A : LiftChart S d) {i : Fin (n+1)} {q : HChartSpace d → ℂ}
    (m : ℕ) (hz : z ∈ coneOf S) (hw : projPt z ∈ A.V)
    (hi : A.g (par A z) i ≠ 0) (dq : DifferentiableAt ℂ q (par A z)) :
    Along S (rescale A i m q) z := by
  intro k U u x h hx eq
  subst z
  have dp := A.transition h hx hw
  have du := h.2.1.differentiableAt (h.1.mem_nhds hx)
  have hu := (A.coordinate ⟨hz.2,hw⟩).1
  have da := A.lift.2.1.differentiableAt (A.lift.1.mem_nhds hu)
  have b := (differentiableAt_pi.mp da i).comp x dp
  change DifferentiableAt ℂ (fun t => A.g (A.h (projPt (u t))) i) x at b
  have c : DifferentiableAt ℂ (fun t => u t i / A.g (par A (u t)) i) x := by
    simp only [div_eq_mul_inv]
    exact (differentiableAt_pi.mp du i).mul (b.inv hi)
  have bq := dq.comp x dp
  exact (c.pow m).mul bq

lemma rescale_mul (A : LiftChart S d) {i : Fin (n+1)} {q : HChartSpace d → ℂ}
    (h : Section S (m+1) f) (hz : z ∈ coneOf S) (hw : projPt z ∈ A.V)
    (hi : A.g (par A z) i ≠ 0)
    (e : L (A.g (par A z)) * q (par A z) = f (A.g (par A z))) :
    L z * rescale A i m q z = f z := by
  obtain ⟨hu,eq⟩ := A.coordinate ⟨hz.2,hw⟩
  obtain ⟨c,nc,ec⟩ := Facts.exists_smul_of_projPt_eq hz.1 (A.lift.2.2 _ hu).1 eq.symm
  have r : z i / A.g (par A z) i = c := (div_eq_iff hi).mpr (congrFun ec i)
  have x : f z = c^(m+1) * f (A.g (par A z)) := (congrArg f ec).trans (h.scale c nc _)
  have y : L z = c * L (A.g (par A z)) := (congrArg L ec).trans (map_smul L c _)
  rw [rescale,r,x,y,← e,pow_succ]
  ring
end SmallHodge.Chow

-- ChowGerm
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

def DividesAt (S : Set (HSpace n)) (L : HyperplaneRow n) (f g : Fn n) (z : Vec n) : Prop :=
  ∀ᶠ w in 𝓝[coneOf S] z, Along S g w ∧ L w * g w = f w

lemma DividesAt.value (h : DividesAt S L f g z) (hz : z ∈ coneOf S) :
    Along S g z ∧ L z * g z = f z := h.self_of_nhdsWithin hz

lemma DividesAt.unique {b : Fn n} (h : DividesAt S L f g z) (p : DividesAt S L f b z)
    (t : Transverse S d L) (hz : z ∈ coneOf S) : g z = b z := by
  apply cancel t hz (h.value hz).1 (p.value hz).1
  exact eventually_nhdsWithin_iff.mp ((h.and p).mono fun _ a => a.1.2.trans a.2.2.symm)

theorem local_divide (t : Transverse S (d+1) L) (h : Section S (m+1) f)
    (van : ∀ w ∈ coneOf S, L w = 0 → f w = 0) (hz : z ∈ coneOf S) :
    ∃ g, DividesAt S L f g z := by
  obtain ⟨A,mem,tr⟩ := t _ hz.2
  have hu : par A z ∈ A.U := (A.coordinate ⟨hz.2,mem⟩).1
  have du (y) (hy : y ∈ A.U) :=
    A.lift.2.1.differentiableAt (A.lift.1.mem_nhds hy)
  have σ (y) (hy : y ∈ A.U) : DifferentiableAt ℂ (L ∘ A.g) y :=
    L.differentiableAt.comp y (du y hy)
  have reg (zero : (L ∘ A.g) (par A z) = 0) :
      ContDiffAt ℂ 1 (L ∘ A.g) (par A z) ∧ fderiv ℂ (L ∘ A.g) (par A z) ≠ 0 := by
    refine ⟨L.contDiff.contDiffAt.comp _ (complex_c1 A.lift.1 A.lift.2.1 hu),?_⟩
    rw [(L.hasFDerivAt.comp _ (du _ hu).hasFDerivAt).fderiv]
    exact tr _ hu zero
  obtain ⟨q,hq⟩ := transverse_division (f := f ∘ A.g) A.lift.1 hu σ reg
    (fun _ hy => (h.hol A.lift).differentiableAt (A.lift.1.mem_nhds hy))
    (fun _ hy => van _ (A.lift.2.2 _ hy))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (A.lift.2.2 _ hu).1
  have near : ∀ᶠ v in 𝓝 (par A z), A.g v i ≠ 0 :=
    (differentiableAt_pi.mp (du _ hu) i).continuousAt.eventually_ne hi
  have lp := par_lim A hz mem
  have lv : ∀ᶠ w in 𝓝[coneOf S] z, projPt w ∈ A.V :=
    (proj_smooth hz.1).continuousAt.continuousWithinAt.tendsto.eventually (A.op.eventually_mem mem)
  refine ⟨rescale A i m q,?_⟩
  unfold DividesAt
  filter_upwards [self_mem_nhdsWithin,lv,lp.eventually hq,lp.eventually near] with w hw hv e ne
  exact ⟨rescale_along A m hw hv ne e.1,rescale_mul A h hw hv ne e.2⟩
end SmallHodge.Chow

-- ChowDivide
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

theorem patch (t : Transverse S d L)
    (data : ∀ z ∈ coneOf S, ∃ g, DividesAt S L f g z) :
    ∃ b : Fn n, ∀ z ∈ coneOf S, Along S b z ∧ L z * b z = f z := by
  have all (z) : ∃ g, z ∈ coneOf S → DividesAt S L f g z := by
    by_cases hz : z ∈ coneOf S
    · obtain ⟨g,hg⟩ := data z hz
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun h => (hz h).elim⟩
  choose G hG using all
  let b (z) := G z z
  refine ⟨b,fun z hz => ⟨?_,((hG z hz).value hz).2⟩⟩
  intro k U u x h hx eq
  have near : ∀ᶠ w in 𝓝[coneOf S] z, DividesAt S L f (G z) w :=
    eventually_eventually_nhdsWithin.mpr (hG z hz)
  have lim : Tendsto u (𝓝 x) (𝓝 z) :=
    eq ▸ (h.2.1.continuousOn.continuousAt (h.1.mem_nhds hx))
  apply (((hG z hz).value hz).1 h hx eq).congr_of_eventuallyEq
  filter_upwards [h.1.mem_nhds hx,lim.eventually (eventually_nhdsWithin_iff.mp near)] with y hy hnear
  have hw : u y ∈ coneOf S := h.2.2 _ hy
  exact (hG _ hw).unique (hnear hw) t hw

lemma scale_divide (t : Transverse S d L) (h : Section S (m+1) f)
    (b : Fn n) (hb : ∀ z ∈ coneOf S, Along S b z ∧ L z * b z = f z)
    {a : ℂ} (ha : a ≠ 0) (hz : z ∈ coneOf S) :
    b (a • z) = a^m * b z := by
  let g (v : Vec n) := b (a • v)
  let r (v : Vec n) := a^m * b v
  have hg : Along S g z := by
    intro k U u x hu hx eq
    exact (hb _ (smul_cone hz ha)).1 (lift_scale hu ha) hx (congrArg (a • ·) eq)
  have hr : Along S r z := by
    intro k U u x hu hx eq
    exact ((hb _ hz).1 hu hx eq).const_mul _
  apply cancel t hz hg hr
  refine Eventually.of_forall fun w hw => mul_left_cancel₀ ha ?_
  have e := (hb _ (smul_cone hw ha)).2.trans (h.scale a ha _)
  rw [map_smul,smul_eq_mul,← (hb w hw).2,pow_succ] at e
  unfold g r
  linear_combination e

theorem divide (t : Transverse S (d+1) L) (h : Section S (m+1) f)
    (van : ∀ w ∈ coneOf S, L w = 0 → f w = 0) :
    ∃ g, Section S m g ∧ equation L • g = f := by
  obtain ⟨b,hb⟩ := patch t (fun _ hz => local_divide t h van hz)
  refine ⟨cut S b,⟨fun _ => cut_off _,fun a ha => cut_scale ha
    (fun _ hz => scale_divide t h b hb ha hz),?_⟩,?_⟩
  · intro k U u hu
    exact cut_hol hu (fun _ hx => ((hb _ (hu.2.2 _ hx)).1 hu hx rfl).differentiableWithinAt)
  funext z
  rw [smul_val,eval_equation]
  by_cases hz : z ∈ coneOf S
  · rw [cut_mem _ hz]
    exact (hb _ hz).2
  rw [cut_off _ hz,mul_zero,h.off _ hz]
end SmallHodge.Chow

-- ChowTrace
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}

lemma finite_trace (sub : D ⊆ S) (fg : (spanSections D).FG) :
    ∃ U : Set (Fn n), U ⊆ allSections S ∧ U.Finite ∧
      ∀ m (f : Fn n), Section S m f → ∃ b ∈ Submodule.span (PR n) U,
        Section S m b ∧ cut D f = cut D b := by
  let E := cut D '' allSections S
  have inc : Submodule.span (PR n) E ≤ spanSections D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,⟨n,h⟩,rfl⟩
    exact (h.restrict sub).mem
  have no := isNoetherian_of_fg_of_noetherian (spanSections D) fg
  have finite := isNoetherian_submodule.mp no _ inc
  obtain ⟨F,hF,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp finite
  choose v hv ev using fun a : (↑F : Set (Fn n)) => hF a.property
  have subV : range v ⊆ allSections S := by
    rintro _ ⟨x,rfl⟩
    exact hv x
  refine ⟨range v,subV,finite_range v,?_⟩
  intro m f g
  have w : cut D f ∈ Submodule.span (PR n) E :=
    Submodule.subset_span ⟨f,⟨m,g⟩,rfl⟩
  have part : (F : Set (Fn n)) ⊆ cut D '' range v :=
    fun a ha => ⟨_,mem_range_self (f := v) ⟨a,ha⟩,ev ⟨a,ha⟩⟩
  rw [e] at w
  have a := Submodule.span_mono (R := PR n) part w
  rw [Submodule.span_image] at a
  obtain ⟨x,hx,eq⟩ := a
  have h : Section D m (cut D x) := eq.symm ▸ g.restrict sub
  obtain ⟨b,hb,sb,z⟩ := homogeneous_lift sub subV hx h
  exact ⟨b,hb,sb,eq.symm.trans z⟩
end SmallHodge.Chow

-- ChowFinite
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {L : HyperplaneRow n} {u : HChartSpace k → Vec n} {U : Set (HChartSpace k)}
    {x : HChartSpace k}

lemma fg_step (t : Transverse S (d+1) L) (ch : HasCharts S (d+1)) (comp : IsCompact S)
    (prev : (spanSections (sectionOf S L)).FG) : (spanSections S).FG := by
  have sub : sectionOf S L ⊆ S := fun _ h => h.1
  obtain ⟨U,su,fin,trace⟩ := finite_trace sub prev
  let Z := (↑(space S 0) : Set (Fn n))
  let N := Submodule.span (PR n) U ⊔ Submodule.span (PR n) Z
  have fg : N.FG := (Submodule.fg_span fin).sup (zero_fg ch comp)
  have lower : N ≤ spanSections S := sup_le (Submodule.span_mono su)
    (Submodule.span_mono fun _ h => ⟨0,h⟩)
  have upper : spanSections S ≤ N := by
    apply Submodule.span_le.mpr
    rintro f ⟨m,h⟩
    change f ∈ N
    induction m generalizing f with
    | zero =>
      exact (show Submodule.span (PR n) Z ≤ N from le_sup_right) (Submodule.subset_span h)
    | succ m ih =>
      obtain ⟨b,hb,sb,eq⟩ := trace _ _ h
      have v : ∀ z ∈ coneOf S, L z = 0 → (f-b) z = 0 := by
        intro z hz e
        exact sub_eq_zero.mpr (cut_eq.mp eq ⟨hz.1,(section_test hz).mpr e⟩)
      have diff : Section S (m+1) (f-b) := (space S (m+1)).sub_mem h sb
      obtain ⟨u,hu,eu⟩ := divide t diff v
      have mem : b ∈ N := (show Submodule.span (PR n) U ≤ N from le_sup_left) hb
      have mem' : f-b ∈ N := eu ▸ N.smul_mem (equation L) (ih hu)
      simpa only [sub_add_cancel] using N.add_mem mem' mem
  rw [le_antisymm upper lower]
  exact fg

theorem finite_sections (ch : HasCharts S d) (comp : IsCompact S) : (spanSections S).FG := by
  induction d generalizing S with
  | zero => exact points_fg ch comp
  | succ d ih =>
    obtain ⟨L,t⟩ := ch.transverse_exists
    exact fg_step t ch comp (ih t.charts (compact_cut L comp))
end SmallHodge.Chow

-- ChowPowers
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}

lemma Section.powers (h : Section S 1 f) (k : ℕ) :
    Section S (k+1) (f^(k+1)) := by
  induction k with
  | zero => simpa only [zero_add,pow_one] using h
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma bounded_family {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (g : ℕ → M) (fg : (Submodule.span R (range g)).FG) :
    ∃ k, g k ∈ Submodule.span R {x | ∃ i < k, g i = x} := by
  classical
  obtain ⟨F,hF,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range g)).mp fg
  choose j hj using fun a : (↑F : Set M) => hF a.property
  let k := Finset.univ.sup j + 1
  have inc : (F : Set M) ⊆ {x | ∃ i < k, g i = x} := by
    intro a ha
    let z : (↑F : Set M) := ⟨a,ha⟩
    exact ⟨j z,Nat.lt_succ_of_le (Finset.le_sup (f := j) (Finset.mem_univ z)),hj z⟩
  refine ⟨k,Submodule.span_mono inc ?_⟩
  rw [← e]
  exact Submodule.subset_span (mem_range_self _)

lemma dependence (h : Section S 1 f) (fg : (spanSections S).FG) :
    ∃ k, f^(k+1) ∈ Submodule.span (PR n) {x | ∃ i < k, f^(i+1) = x} := by
  let g (k : ℕ) := f^(k+1)
  have sub : Submodule.span (PR n) (range g) ≤ spanSections S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact (h.powers k).mem
  have no := isNoetherian_of_fg_of_noetherian (spanSections S) fg
  exact bounded_family g (isNoetherian_submodule.mp no _ sub)
end SmallHodge.Chow

-- ChowSeparator
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {w : Vec n} {D : Set (HSpace r)} {f : Fn r}

def Separated (S : Set (HSpace n)) (w : Vec n) : Prop :=
  ∃ p : PR n, (∃ j, p.IsHomogeneous j) ∧ eval w p ≠ 0 ∧ ∀ z ∈ coneOf S, eval z p = 0

namespace Collapse
variable (A : Collapse S w r)

theorem separate (h : Section D 1 f) (fg : (spanSections D).FG)
    (p : PR n) (hp : p.IsHomogeneous 2) (ne : eval w p ≠ 0)
    (eq : ∀ z ∈ coneOf S, eval z p = f (A.y z)) : Separated S w := by
  obtain ⟨k,dep⟩ := dependence h fg
  have poly (g) (hg : g ∈ Submodule.span (PR r) {x | ∃ i < k, f^(i+1) = x}) :
      ∀ q : PR r, A.Seen D (k+1) (q • g) := by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,lt,rfl⟩ := hx
      intro q
      apply A.seen_poly q (h.powers i) (p^(i+1)) (hp.pow _)
      · intro bad
        omega
      intro z hz
      rw [map_pow,eq z hz,Pi.pow_apply]
    | zero => intro q; rw [smul_zero]; exact A.seen_zero _ _
    | add x y _ _ a b => intro q; rw [smul_add]; exact A.seen_add (a q) (b q)
    | smul c x _ a => intro q; rw [smul_smul]; exact a _
  have s := poly _ dep 1
  rw [one_smul] at s
  obtain ⟨b,sb,off,q,hq,nq,eqb⟩ := s
  have diff : Section D (k+1) (f^(k+1) - b) := (space D (k+1)).sub_mem (h.powers k) sb
  have eb := sub_eq_zero.mp (diff.zero_of_other off)
  refine ⟨p^(k+1) - q,⟨2*(k+1),(hp.pow _).sub hq⟩,?_,?_⟩
  · rw [map_sub,nq,sub_zero,map_pow]
    exact pow_ne_zero _ ne
  intro z hz
  rw [map_sub,map_pow,eq z hz,eqb z hz,← eb,Pi.pow_apply,sub_self]
end Collapse
end SmallHodge.Chow

-- ChowQuadratic
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open Padding MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {z v : Vec n} {y : Vec r}

structure Away (S : Set (HSpace n)) where
  w : Vec n
  i : Fin (n+1)
  ne : w i ≠ 0
  miss : projPt w ∉ S

namespace Away
variable (E : Away S) (e : SegreIndex n n r)

def M (z : Vec n) : Vec n := E.w E.i • z - z E.i • E.w

lemma M_scale (z : Vec n) (c : ℂ) : E.M (c • z) = c • E.M z := by
  funext j
  simp only [M,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma M_ne (hz : z ∈ coneOf S) : E.M z ≠ 0 := by
  intro h
  have e : E.w E.i • z = z E.i • E.w := sub_eq_zero.mp h
  have ne : z E.i ≠ 0 := fun a => smul_ne_zero E.ne hz.1 (by rw [e,a,zero_smul])
  apply E.miss
  rw [← projPt_smul E.w ne,← e,projPt_smul z E.ne]
  exact hz.2

lemma M_diff : Differentiable ℂ E.M :=
  (differentiable_id.const_smul (E.w E.i)).sub
    ((differentiable_apply E.i).smul_const E.w)

def Y (z : Vec n) := tensor e (E.M z) z

lemma Y_ne (hz : z ∈ coneOf S) : E.Y e z ≠ 0 :=
  tensor_ne e (E.M_ne hz) hz.1

lemma Y_val (z : Vec n) (j i) : E.Y e z (e (j,i)) = E.M z j * z i :=
  tensor_apply e _ _ _ _

lemma Y_diff : Differentiable ℂ (E.Y e) := by
  apply differentiable_pi.mpr
  intro i
  exact (differentiable_pi.mp E.M_diff (e.symm i).1).mul (differentiable_apply (e.symm i).2)

lemma Y_scale (z : Vec n) (c : ℂ) : E.Y e (c • z) = c^2 • E.Y e z := by
  funext a
  obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective a
  rw [Y_val,M_scale,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Y_val]
  simp only [smul_eq_mul]
  ring

lemma Y_same (hz : z ≠ 0) (hv : v ≠ 0) (h : projPt z = projPt v) :
    projPt (E.Y e z) = projPt (E.Y e v) := by
  obtain ⟨a,ha,rfl⟩ := Facts.exists_smul_of_projPt_eq hz hv h
  rw [Y_scale,projPt_smul _ (pow_ne_zero _ ha)]

lemma read_Y (hz : z ∈ coneOf S) : traceMatrix e (projPt (E.Y e z)) = projPt z :=
  trace_point e _ _ _ (E.M_ne hz) (E.Y_val e z)

def graph : Set (HSpace r) := (fun z => projPt (E.Y e z)) '' coneOf S

lemma into_graph (hz : z ∈ coneOf S) : E.Y e z ∈ coneOf (E.graph e) :=
  ⟨E.Y_ne e hz,z,hz,rfl⟩

lemma on_graph (hy : y ∈ coneOf (E.graph e)) :
    ∃ z ∈ coneOf S, ∃ a : ℂ, a ≠ 0 ∧ y = a • E.Y e z := by
  obtain ⟨ny,z,hz,eq⟩ := hy
  exact ⟨z,hz,Facts.exists_smul_of_projPt_eq ny (E.Y_ne e hz) eq.symm⟩

def collapse : Collapse S E.w r where
  y := E.Y e
  coord a := (C (E.w E.i) * X (e.symm a).1 - C (E.w (e.symm a).1) * X E.i) * X (e.symm a).2
  hom _ := (((isHomogeneous_X ℂ _).C_mul _).sub ((isHomogeneous_X ℂ _).C_mul _)).mul
    (isHomogeneous_X ℂ _)
  value := by
    intro z i
    simp only [map_mul,map_sub,eval_C,eval_X,Y,tensor,M,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  zero := by
    funext a
    simp [Y,M,tensor]
end Away
end SmallHodge.Chow

-- ChowGraph
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open Padding MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {z v : Vec n} {y : Vec r}

namespace Away
variable (E : Away S) (e : SegreIndex n n r)
variable (A : LiftChart S d)

lemma lifted : HolLiftInto (E.graph e) A.U (E.Y e ∘ A.g) :=
  ⟨A.lift.1,(E.Y_diff e).comp_differentiableOn A.lift.2.1,
    fun _ ht => E.into_graph e (A.lift.2.2 _ ht)⟩

lemma projected : MapsTo (traceMatrix e) (E.graph e) S := by
  rintro _ ⟨z,hz,rfl⟩
  rw [E.read_Y e hz]
  exact hz.2

def chart : LiftChart (E.graph e) d where
  U := A.U
  V := traceMatrix e ⁻¹' A.V
  g := E.Y e ∘ A.g
  h := A.h ∘ traceMatrix e
  lift := E.lifted e A
  op := A.op.preimage (traceMatrix e).continuous
  image := by
    ext p
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨((E.lifted e A).2.2 u hu).2,?_⟩
      change traceMatrix e (projPt (E.Y e (A.g u))) ∈ A.V
      rw [E.read_Y e (A.lift.2.2 _ hu)]
      exact (show projPt (A.g u) ∈ S ∩ A.V from A.image ▸ mem_image_of_mem _ hu).2
    rintro ⟨⟨z,hz,rfl⟩,mem⟩
    rw [mem_preimage,E.read_Y e hz] at mem
    obtain ⟨hu,eq⟩ := A.coordinate ⟨hz.2,mem⟩
    exact ⟨_,hu,E.Y_same e (A.lift.2.2 _ hu).1 hz.1 eq⟩
  cont := A.cont.comp (traceMatrix e).continuous.continuousOn
    (fun _ hx => ⟨E.projected e hx.1,hx.2⟩)
  ret := by
    intro u hu
    simp only [Function.comp_apply,E.read_Y e (A.lift.2.2 _ hu),A.ret u hu]
  inj := by
    intro u hu v w eq
    have dg := (lift_c1 (E.lifted e A) hu).differentiableAt one_ne_zero
    exact trace_inj A _ (trace_regular e) (ContinuousLinearMap.id ℂ _) hu dg
      ((A.lift.1.eventually_mem hu).mono fun _ h => E.read_Y e (A.lift.2.2 _ h)) eq

theorem charts (h : HasCharts S d) : HasCharts (E.graph e) d := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨A,mem⟩ := h _ hz.2
  refine ⟨E.chart e A,?_⟩
  change traceMatrix e (projPt (E.Y e z)) ∈ A.V
  rwa [E.read_Y e hz]

theorem compact (h : HasCharts S d) (c : IsCompact S) : IsCompact (E.graph e) := by
  obtain ⟨P⟩ := cover_balls h c
  let _ := P.finite
  let q (i : P.I) (u) := projPt (E.Y e ((P.B i).A.g u))
  have eq : E.graph e = ⋃ i, q i '' Metric.closedBall (P.B i).y (P.B i).r := by
    ext a
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨i,u,hu,ev⟩ := P.in_chart hz
      have b := Metric.ball_subset_closedBall hu
      exact mem_iUnion.mpr ⟨i,u,b,E.Y_same e ((P.B i).A.lift.2.2 u ((P.B i).sub b)).1 hz.1 ev⟩
    intro ha
    obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp ha
    exact ⟨_,(P.B i).A.lift.2.2 u ((P.B i).sub hu),rfl⟩
  rw [eq]
  exact isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    ((lift_continuous (E.lifted e (P.B i).A)).mono (P.B i).sub)
end Away
end SmallHodge.Chow

-- ChowRatio
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open Padding MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {z v : Vec n} {y : Vec r}

namespace Away
open scoped Classical
variable (E : Away S) (e : SegreIndex n n r)

def row (y : Vec r) (j : Fin (n+1)) : Vec n := fun i => y (e (j,i))

def den (j : Fin (n+1)) (y : Vec r) := E.M (row e y j) j

def ratio (j : Fin (n+1)) (y : Vec r) := (row e y j E.i)^2 / E.den e j y

def chooseRow (y : Vec r) : Fin (n+1) :=
  if h : ∃ j, E.den e j y ≠ 0 then h.choose else 0

def value (y : Vec r) := E.ratio e (E.chooseRow e y) y

lemma row_formula (c : ℂ) (z : Vec n) (j) :
    row e (c • E.Y e z) j = (c * E.M z j) • z := by
  funext i
  rw [row,Pi.smul_apply,Y_val,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

lemma den_formula (c : ℂ) (z : Vec n) (j) :
    E.den e j (c • E.Y e z) = c * (E.M z j)^2 := by
  rw [den,row_formula,M_scale,Pi.smul_apply,smul_eq_mul,pow_two,mul_assoc]

lemma ratio_formula {c : ℂ} {j} (h : E.den e j (c • E.Y e z) ≠ 0) :
    E.ratio e j (c • E.Y e z) = c * (z E.i)^2 := by
  rw [den_formula] at h
  rw [ratio,row_formula,den_formula,Pi.smul_apply,smul_eq_mul,div_eq_iff h]
  ring

lemma denom (hy : y ∈ coneOf (E.graph e)) : ∃ j, E.den e j y ≠ 0 := by
  obtain ⟨z,hz,c,nc,rfl⟩ := E.on_graph e hy
  obtain ⟨j,ne⟩ := Function.ne_iff.mp (E.M_ne hz)
  exact ⟨j,by rw [den_formula]; exact mul_ne_zero nc (pow_ne_zero _ ne)⟩

lemma choose_ne (hy : y ∈ coneOf (E.graph e)) :
    E.den e (E.chooseRow e y) y ≠ 0 := by
  rw [chooseRow,dif_pos (E.denom e hy)]
  exact (E.denom e hy).choose_spec

lemma value_scale (hz : z ∈ coneOf S) {c : ℂ} (nc : c ≠ 0) :
    E.value e (c • E.Y e z) = c * (z E.i)^2 :=
  E.ratio_formula e (E.choose_ne e (smul_cone (E.into_graph e hz) nc))

lemma value_at (hz : z ∈ coneOf S) : E.value e (E.Y e z) = (z E.i)^2 := by
  simpa using E.value_scale e hz (one_ne_zero : (1 : ℂ) ≠ 0)

lemma value_formula (hy : y ∈ coneOf (E.graph e)) {j} (h : E.den e j y ≠ 0) :
    E.value e y = E.ratio e j y := by
  obtain ⟨z,hz,c,nc,rfl⟩ := E.on_graph e hy
  exact (E.value_scale e hz nc).trans (E.ratio_formula e h).symm
end Away
end SmallHodge.Chow

-- ChowAnalytic
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
open Padding MvPolynomial
variable {r : ℕ} {S : Set (HSpace n)} {z v : Vec n} {y : Vec r}

namespace Away
variable (E : Away S) (e : SegreIndex n n r)

lemma row_diff (j : Fin (n+1)) :
    Differentiable ℂ (fun y => row e y j) :=
  differentiable_pi.mpr fun _ => differentiable_apply _

lemma den_diff (j : Fin (n+1)) : Differentiable ℂ (E.den e j) :=
  differentiable_pi.mp (E.M_diff.comp (row_diff e j)) j

lemma ratio_diff {j} (h : E.den e j y ≠ 0) : DifferentiableAt ℂ (E.ratio e j) y := by
  unfold ratio
  simp only [div_eq_mul_inv]
  exact (((differentiable_pi.mp (row_diff e j) E.i) y).pow 2).mul
    (((E.den_diff e j) y).inv h)

lemma value_hol {U : Set (HChartSpace k)} {g : HChartSpace k → Vec r}
    (h : HolLiftInto (E.graph e) U g) :
    DifferentiableOn ℂ (E.value e ∘ g) U := by
  intro x hx
  obtain ⟨j,hj⟩ := E.denom e (h.2.2 x hx)
  have dg := h.2.1.differentiableAt (h.1.mem_nhds hx)
  have ne := (((E.den_diff e j) _).comp x dg).continuousAt.eventually_ne hj
  apply DifferentiableAt.differentiableWithinAt
  apply ((E.ratio_diff e hj).comp x dg).congr_of_eventuallyEq
  filter_upwards [h.1.mem_nhds hx,ne] with t ht nt
  exact E.value_formula e (h.2.2 _ ht) nt

lemma analytic : Section (E.graph e) 1 (cut (E.graph e) (E.value e)) := by
  refine ⟨fun _ => cut_off _,fun a ha => cut_scale ha ?_,fun h => cut_hol h (E.value_hol e h)⟩
  intro y hy
  obtain ⟨z,hz,c,nc,rfl⟩ := E.on_graph e hy
  rw [smul_smul,E.value_scale e hz (mul_ne_zero ha nc),E.value_scale e hz nc,pow_one,mul_assoc]

theorem separate (ch : HasCharts S d) (comp : IsCompact S) : Separated S E.w := by
  let N := (n+1)*(n+1)-1
  let t : SegreIndex n n N := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin]
    unfold N
    exact (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).symm)
  have fg := finite_sections (E.charts t ch) (E.compact t ch comp)
  refine (E.collapse t).separate (E.analytic t) fg (X E.i ^ 2)
    (by simpa only [one_mul] using (isHomogeneous_X ℂ E.i).pow 2) ?_ ?_
  · rw [map_pow,eval_X]
    exact pow_ne_zero _ E.ne
  intro z hz
  change eval z (X E.i ^ 2) = cut (E.graph t) (E.value t) (E.Y t z)
  rw [map_pow,eval_X,cut_mem _ (E.into_graph t hz),E.value_at t hz]
end Away
end SmallHodge.Chow

-- ChowSmooth
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
open MvPolynomial

theorem separated_outside (h : HasCharts S d) (c : IsCompact S)
    (nz : z ≠ 0) (miss : projPt z ∉ S) : Separated S z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  exact (Away.separate (S := S) ⟨z,i,hi,miss⟩ h c)

theorem algebraic (h : HasCharts S d) (c : IsCompact S) : ProjAlg n S := by
  let F : Set (PR n) := {p | (∃ m, p.IsHomogeneous m) ∧ ∀ z ∈ coneOf S, eval z p = 0}
  refine ⟨F,fun _ hp => hp.1,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨A,mem⟩ := h x hx
    obtain ⟨hu,eq⟩ := A.coordinate ⟨hx,mem⟩
    exact ⟨_,(A.lift.2.2 _ hu).1,eq,fun _ hp => hp.2 _ (A.lift.2.2 _ hu)⟩
  rintro ⟨z,nz,rfl,van⟩
  by_contra miss
  obtain ⟨p,hp,ne,zero⟩ := separated_outside h c nz miss
  exact ne (van p ⟨hp,zero⟩)
end SmallHodge.Chow

namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {x y : HSpace n}

lemma Ball.connected (B : Ball S d) : IsPreconnected (S ∩ B.W) := by
  rw [← B.image]
  exact (convex_ball B.y B.r).isPreconnected.image _
    ((lift_continuous B.A.lift).mono (Metric.ball_subset_closedBall.trans B.sub))

lemma ball_inside (h : HasCharts S d) (hy : y ∈ connectedComponentIn S x) :
    ∃ B : Ball S d, y ∈ B.W ∧ S ∩ B.W ⊆ connectedComponentIn S x := by
  have ys := connectedComponentIn_subset S x hy
  obtain ⟨B,mem⟩ := small_ball h ⟨y,ys⟩
  refine ⟨B,mem,?_⟩
  rw [connectedComponentIn_eq hy]
  exact B.connected.subset_connectedComponentIn ⟨ys,mem⟩ inter_subset_left

lemma connected_charts (h : HasCharts S d) (x : HSpace n) :
    HasCharts (connectedComponentIn S x) d := by
  intro y hy
  obtain ⟨B,mem,inc⟩ := ball_inside h hy
  let U := Metric.ball B.y B.r
  have sub : U ⊆ B.A.U := Metric.ball_subset_closedBall.trans B.sub
  have inW (v) (hv : v ∈ U) : projPt (B.A.g v) ∈ S ∩ B.W := by
    rw [← B.image]
    exact ⟨v,hv,rfl⟩
  have iv : connectedComponentIn S x ∩ B.W ⊆ S ∩ B.A.V := by
    intro z hz
    have a := connectedComponentIn_subset _ _ hz.1
    obtain ⟨v,hv,rfl⟩ := (show z ∈ (fun v => projPt (B.A.g v)) '' U by
      rw [show (fun v => projPt (B.A.g v)) '' U = S ∩ B.W from B.image]; exact ⟨a,hz.2⟩)
    rw [← B.A.image]
    exact ⟨v,sub hv,rfl⟩
  refine ⟨⟨U,B.W,B.A.g,B.A.h,
    ⟨Metric.isOpen_ball,B.A.lift.2.1.mono sub,
      fun v hv => ⟨(B.A.lift.2.2 v (sub hv)).1,inc (inW v hv)⟩⟩,B.op,?_,
    B.A.cont.mono iv,fun v hv => B.A.ret v (sub hv),fun v hv => B.A.inj v (sub hv)⟩,mem⟩
  exact B.image.trans (Subset.antisymm (fun _ a => ⟨inc a,a.2⟩)
    (fun _ a => ⟨connectedComponentIn_subset _ _ a.1,a.2⟩))

lemma connected_sep (h : HasCharts S d) (c : IsCompact S) (hx : x ∈ S) :
    connectedComponentIn S x ⊆ S ∧ IsClosed (connectedComponentIn S x) ∧
      IsClosed (S \ connectedComponentIn S x) := by
  refine ⟨connectedComponentIn_subset _ _,closure_subset_iff_isClosed.mp ?_,
    closure_subset_iff_isClosed.mp ?_⟩
  · exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset _ _) c.isClosed)
  intro y hy
  refine ⟨closure_minimal sdiff_subset c.isClosed hy,?_⟩
  intro mem
  obtain ⟨B,hb,sub⟩ := ball_inside h mem
  obtain ⟨z,hz,hzS,miss⟩ := mem_closure_iff.mp hy B.W B.op hb
  exact miss (sub ⟨hzS,hz⟩)

lemma smooth_of_charts (ch : HasCharts S d) (c : IsCompact S) (h : IsConnected S) :
    SmoothProj n d S := by
  refine ⟨algebraic ch c,h,?_⟩
  intro p hp
  obtain ⟨P,mem⟩ := ch p hp
  exact ⟨P.U,P.V,P.g,P.h,P.lift,P.op,mem,P.image,P.cont,P.ret,P.inj⟩

theorem smooth_piece (ch : HasCharts S d) (c : IsCompact S) (hx : x ∈ S) :
    SmoothProj n d (connectedComponentIn S x) := by
  obtain ⟨sub,cl,_⟩ := connected_sep ch c hx
  exact smooth_of_charts (connected_charts ch x) (c.of_isClosed_subset cl sub)
    (isConnected_connectedComponentIn_iff.mpr hx)

theorem components_finite (ch : HasCharts S d) (c : IsCompact S) :
    Set.Finite (connectedComponentIn S '' S) := by
  classical
  obtain ⟨F⟩ := cover_balls ch c
  let _ := F.finite
  let a (i : F.I) := projPt ((F.B i).A.g (F.B i).y)
  have hit (i : F.I) : a i ∈ S ∩ (F.B i).W := by
    rw [← (F.B i).image]
    exact ⟨_,Metric.mem_ball_self (F.B i).pos,rfl⟩
  apply (Set.finite_range (fun i => connectedComponentIn S (a i))).subset
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨i,hi⟩ := F.cover p hp
  have mem : p ∈ connectedComponentIn S (a i) :=
    (F.B i).connected.subset_connectedComponentIn (hit i) inter_subset_left ⟨hp,hi⟩
  exact ⟨i,connectedComponentIn_eq mem⟩
end SmallHodge.Chow

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n k d : ℕ} {B C : Set (HSpace n)} {P : LiftChart B d}
set_option maxHeartbeats 750000 in
theorem chart_on_subspace (sub : C ⊆ B) (hx : 0 ∈ P.U)
    (L : HChartSpace k →L[ℂ] HChartSpace d) (R : HChartSpace d →L[ℂ] HChartSpace k)
    (inv : ∀ v, R (L v) = v)
    (test : ∀ᶠ y in 𝓝 0, projPt (P.g y) ∈ C ↔ L (R y) = y) :
    ∃ A : LiftChart C k, 0 ∈ A.U ∧ projPt (A.g 0) = projPt (P.g 0) := by
  obtain ⟨H,base,back,front⟩ := local_chart_inverse P hx
  let g := P.g ∘ L
  let f := R ∘ H
  have g0 : g 0 = P.g 0 := by simp only [g,Function.comp_apply,map_zero]
  have dl : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (L.continuous.tendsto 0)
  have forw : ∀ᶠ v in 𝓝 0, DifferentiableAt ℂ g v ∧ g v ≠ 0 ∧
      projPt (g v) ∈ C ∧ f (projPt (g v)) = v := by
    filter_upwards [dl.eventually test,dl.eventually front,
      dl.eventually (P.lift.1.eventually_mem hx)] with v hit left mem
    have dh := P.lift.2.1.differentiableAt (P.lift.1.mem_nhds mem)
    exact ⟨dh.comp v L.differentiableAt,(P.lift.2.2 _ mem).1,
      hit.mpr (congrArg L (inv v)),(congrArg R left).trans (inv v)⟩
  have invr : ∀ᶠ p in 𝓝 (projPt (g 0)), DifferentiableAt ℝ f p ∧
      (p ∈ C → projPt (g (f p)) = p) := by
    rw [g0]
    have tr := back.self_of_nhds.1.continuousAt.tendsto
    rw [base] at tr
    filter_upwards [back,tr.eventually test] with p h t
    refine ⟨(R.differentiableAt.restrictScalars ℝ).comp p h.1,?_⟩
    intro hp
    have r := h.2 (sub hp)
    have y := t.mp (r.symm ▸ hp)
    change projPt (P.g (L (R (H p)))) = p
    rw [y,r]
  obtain ⟨A,mem,eq⟩ := realize forw invr
  refine ⟨A,mem,?_⟩
  rw [eq,g0]

theorem chart_kernel {ι : Type} [Fintype ι] (sub : C ⊆ B) (hx : 0 ∈ P.U)
    (Q : HChartSpace d →L[ℂ] (ι → ℂ)) (surj : Function.Surjective Q)
    (test : ∀ᶠ y in 𝓝 0, projPt (P.g y) ∈ C ↔ Q y = 0) :
    ∃ A : LiftChart C (d - Fintype.card ι), 0 ∈ A.U ∧ projPt (A.g 0) = projPt (P.g 0) := by
  obtain ⟨k,R,T,eq,dim⟩ := split_surjective Q surj
  let L : HChartSpace k →L[ℂ] HChartSpace d :=
    (T.symm : _ →L[ℂ] _).comp (ContinuousLinearMap.inr ℂ (ι → ℂ) (HChartSpace k))
  have read (v) : T v = (Q v,R v) := DFunLike.congr_fun eq v
  have put (v) : T (L v) = (0,v) := T.apply_symm_apply (0,v)
  have inv (v) : R (L v) = v :=
    congrArg Prod.snd ((read (L v)).symm.trans (put v))
  rw [show d - Fintype.card ι = k by omega]
  apply chart_on_subspace sub hx L R inv
  filter_upwards [test] with y h
  rw [h]
  constructor
  · intro z
    apply T.injective
    rw [put,read y,z]
  intro h
  exact (congrArg Prod.fst ((read y).symm.trans
    ((congrArg T h.symm).trans (put (R y)))))
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d : ℕ} {B : Set (HSpace n)} {Y : Fin r → Set (HSpace n)} {p : HSpace n}

structure Axial (B : Set (HSpace n)) (Y : Fin r → Set (HSpace n)) (d : ℕ) (p : HSpace n) where
  P : LiftChart B d
  mem : 0 ∈ P.U
  atp : projPt (P.g 0) = p
  A : Finset (Fin r)
  pos : A ↪ Fin d
  criterion : ∀ᶠ y in 𝓝 0, ∀ a,
    projPt (P.g y) ∈ Y a ↔ ∃ i : A, i.val = a ∧ y (pos i) = 0

def layer (B : Set (HSpace n)) (Y : Fin r → Set (HSpace n)) (J : Finset (Fin r)) :=
  {p | p ∈ B ∧ ∀ i ∈ J, p ∈ Y i}

namespace Axial
variable (E : Axial B Y d p)

theorem active (a : Fin r) : a ∈ E.A ↔ p ∈ Y a := by
  have e := E.criterion.self_of_nhds a
  rw [E.atp] at e
  rw [e]
  constructor
  · intro h
    exact ⟨⟨a,h⟩,rfl,rfl⟩
  rintro ⟨i,rfl,_⟩
  exact i.property

def coord (u : HChartSpace d) (a : Fin r) :=
  if ha : a ∈ E.A then u (E.pos ⟨a,ha⟩) else (1 : ℂ)

lemma coord_zero (a : Fin r) : E.coord 0 a = 0 ↔ a ∈ E.A := by
  by_cases h : a ∈ E.A <;> simp [coord,h]

lemma equation (a : Fin r) :
    ∀ᶠ y in 𝓝 0, E.coord y a = 0 ↔ projPt (E.P.g y) ∈ Y a := by
  filter_upwards [E.criterion] with y eq
  rw [eq a]
  constructor
  · intro h
    by_cases ha : a ∈ E.A
    · exact ⟨⟨a,ha⟩,rfl,by simpa only [coord,dif_pos ha] using h⟩
    simp [coord,ha] at h
  rintro ⟨i,rfl,zero⟩
  simpa only [coord,dif_pos i.property] using zero

lemma marked : MarkedAt E.P 0 (layer B Y E.A) E.coord := by
  refine ⟨?_,?_,?_⟩
  · intro a
    by_cases h : a ∈ E.A
    · simp only [coord,dif_pos h]
      exact (ContinuousLinearMap.proj (E.pos ⟨a,h⟩) :
        HChartSpace d →L[ℂ] ℂ).contDiff.contDiffAt
    simp only [coord,dif_neg h]
    exact contDiffAt_const
  · intro b
    let w (i : E.A) := b i.val
    let v := Function.extend E.pos w (0 : HChartSpace d)
    refine ⟨v,?_⟩
    intro a z
    have ha := (E.coord_zero a).mp z
    simp only [coord,dif_pos ha]
    let pr : HChartSpace d →L[ℂ] ℂ := ContinuousLinearMap.proj (E.pos ⟨a,ha⟩)
    change fderiv ℂ pr 0 v = b a
    rw [pr.hasFDerivAt.fderiv]
    exact E.pos.injective.extend_apply w 0 ⟨a,ha⟩
  intro a z
  filter_upwards [E.equation a] with y h
  exact fun hy => h.mpr (hy.2 a ((E.coord_zero a).mp z))

theorem slice (E : Axial B Y d p) {J : Finset (Fin r)} (hit : p ∈ layer B Y J) :
    ∃ A : LiftChart (layer B Y J) (d-J.card), p ∈ A.V := by
  have sub : J ⊆ E.A := fun a h => (E.active a).mpr (hit.2 a h)
  let j (i : J) := E.pos ⟨i.val,sub i.property⟩
  have inj : Function.Injective j := by
    intro a b eq
    exact Subtype.ext (congrArg (fun i : E.A => i.val) (E.pos.injective eq))
  let Q : HChartSpace d →L[ℂ] (J → ℂ) :=
    ContinuousLinearMap.pi fun i : J => ContinuousLinearMap.proj (j i)
  have onto : Function.Surjective Q := by
    intro w
    refine ⟨Function.extend j w 0,?_⟩
    funext i
    exact inj.extend_apply w 0 i
  have test : ∀ᶠ y in 𝓝 0, projPt (E.P.g y) ∈ layer B Y J ↔ Q y = 0 := by
    filter_upwards [E.P.lift.1.mem_nhds E.mem,eventually_all.mpr E.equation] with y hy eq
    constructor
    · intro h
      funext i
      have a := (eq i.val).mpr (h.2 i.val i.property)
      change y (E.pos ⟨i.val,sub i.property⟩) = 0
      simpa only [coord,dif_pos (sub i.property)] using a
    intro q
    refine ⟨(E.P.lift.2.2 _ hy).2,?_⟩
    intro a ha
    apply (eq a).mp
    rw [coord,dif_pos (sub ha)]
    exact congrFun q ⟨a,ha⟩
  have s : layer B Y J ⊆ B := fun _ h => h.1
  have got := chart_kernel s E.mem Q onto test
  rw [Fintype.card_coe] at got
  obtain ⟨A,h,z⟩ := got
  refine ⟨A,?_⟩
  exact (A.image.subset (show p ∈ (fun y => projPt (A.g y)) '' A.U from
    ⟨_,h,z.trans E.atp⟩)).2
end Axial
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m : ℕ}

structure Arrangement (n r d : ℕ) where
  B : Set (HSpace n)
  Y : Fin r → Set (HSpace n)
  cp : IsCompact B
  sub : ∀ a, Y a ⊆ B
  cl : ∀ a, IsClosed (Y a)
  atlas : ∀ p ∈ B, Nonempty (Axial B Y (d+1) p)

namespace Arrangement
variable (T : Arrangement n r d)

def Z : Layers n :=
  Set.range (fun J : Finset (Fin r) => (d+1-J.card,layer T.B T.Y J))

lemma full : (d+1,T.B) ∈ T.Z := by
  refine ⟨∅,?_⟩
  simp [layer]

lemma layers : Controlled T.B T.Z := by
  refine ⟨Set.countable_range _,?_⟩
  rintro _ ⟨J,rfl⟩
  refine ⟨fun _ h => h.1,?_⟩
  intro p hp
  obtain ⟨A⟩ := T.atlas _ hp.1
  exact A.slice hp

lemma charts (a : Fin r) : HasCharts (T.Y a) d := by
  have h : HasCharts (layer T.B T.Y {a}) (d+1-({a} : Finset (Fin r)).card) :=
    (T.layers.2 _ ⟨{a},rfl⟩).2
  have t : layer T.B T.Y {a} = T.Y a := by
    ext p
    simp only [layer,Set.mem_setOf_eq,Finset.mem_singleton,forall_eq]
    exact ⟨And.right,fun z => ⟨T.sub a z,z⟩⟩
  simpa only [t,Finset.card_singleton,Nat.add_sub_cancel] using h

lemma compact (a : Fin r) : IsCompact (T.Y a) :=
  T.cp.of_isClosed_subset (T.cl a) (T.sub a)

abbrev Pieces := Σ a : Fin r, ↥(connectedComponentIn (T.Y a) '' T.Y a)

theorem pieces_finite : Finite T.Pieces := by
  letI (a : Fin r) : Finite ↥(connectedComponentIn (T.Y a) '' T.Y a) :=
    (SmallHodge.Chow.components_finite (T.charts a) (T.compact a)).to_subtype
  unfold Pieces
  infer_instance

lemma part_smooth (a : T.Pieces) : SmoothProj n d a.2.val := by
  obtain ⟨i,s,⟨p,hp,rfl⟩⟩ := a
  exact SmallHodge.Chow.smooth_piece (T.charts i) (T.compact i) hp

lemma part_contains (a : T.Pieces) : a.2.val ⊆ T.Y a.1 := by
  obtain ⟨i,s,⟨p,hp,rfl⟩⟩ := a
  exact connectedComponentIn_subset _ _

lemma part_near (a : T.Pieces) {p : HSpace n} (hp : p ∈ a.2.val) :
    ∀ᶠ y in 𝓝 p, y ∈ T.Y a.1 → y ∈ a.2.val := by
  obtain ⟨i,s,⟨v,hv,rfl⟩⟩ := a
  obtain ⟨B,hB,sub⟩ := SmallHodge.Chow.ball_inside (T.charts i) hp
  exact eventually_of_mem (B.op.mem_nhds hB) fun _ h y => sub ⟨y,h⟩

lemma part_unique {a b : T.Pieces} {p : HSpace n}
    (ha : p ∈ a.2.val) (hb : p ∈ b.2.val) (key : a.1 = b.1) : a = b := by
  obtain ⟨i,s,⟨v,hv,rfl⟩⟩ := a
  obtain ⟨j,t,⟨u,hu,rfl⟩⟩ := b
  change i = j at key
  subst j
  apply congrArg (Sigma.mk i)
  exact Subtype.ext ((connectedComponentIn_eq ha).trans (connectedComponentIn_eq hb).symm)
end Arrangement
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m : ℕ}

namespace Arrangement
variable (T : Arrangement n r d)

lemma part_closed (a : T.Pieces) : IsClosed a.2.val := by
  obtain ⟨i,s,⟨v,hv,rfl⟩⟩ := a
  exact (SmallHodge.Chow.connected_sep (T.charts i) (T.compact i) hv).2.1

lemma avoid (e : Fin m ≃ T.Pieces) (p : HSpace n) :
    (∀ i, p ∉ (e i).2.val) ↔ ∀ a, p ∉ T.Y a := by
  constructor
  · intro h a ha
    let v : T.Pieces := ⟨a, connectedComponentIn (T.Y a) p, p,ha,rfl⟩
    obtain ⟨i,hi⟩ := e.surjective v
    apply h i
    rw [hi]
    exact mem_connectedComponentIn ha
  exact fun h i hi => h (e i).1 (T.part_contains _ hi)
set_option maxHeartbeats 680000 in
theorem refine_axes (e : Fin m ≃ T.Pieces) {p : HSpace n} (hp : p ∈ T.B) :
    Nonempty (Axial T.B (fun i => (e i).2.val) (d+1) p) := by
  classical
  obtain ⟨E⟩ := T.atlas p hp
  let A := Finset.univ.filter fun i => p ∈ (e i).2.val
  have mem (i) : i ∈ A ↔ p ∈ (e i).2.val := by simp [A]
  let ι (i : A) : E.A :=
    ⟨(e i.val).1,(E.active _).mpr (T.part_contains _ ((mem i.val).mp i.property))⟩
  have inj : Function.Injective ι := by
    intro i j eq
    apply Subtype.ext
    apply e.injective
    exact T.part_unique ((mem _).mp i.property) ((mem _).mp j.property)
      (congrArg Subtype.val eq)
  have lim : Tendsto (fun y => projPt (E.P.g y)) (𝓝 0) (𝓝 p) := by
    have h : Tendsto (fun y => projPt (E.P.g y)) (𝓝 0) (𝓝 (projPt (E.P.g 0))) :=
      (proj_smooth (E.P.lift.2.2 _ E.mem).1).continuousAt.tendsto.comp
        (E.P.lift.2.1.continuousOn.continuousAt (E.P.lift.1.mem_nhds E.mem)).tendsto
    rwa [E.atp] at h
  have germ : ∀ i, ∀ᶠ y in 𝓝 0, projPt (E.P.g y) ∈ (e i).2.val ↔
      ∃ a : A, a.val = i ∧ y (E.pos (ι a)) = 0 := by
    intro i
    by_cases h : i ∈ A
    · filter_upwards [lim.eventually (T.part_near _ ((mem i).mp h)),E.equation (e i).1] with y near eq
      have active : (e i).1 ∈ E.A := (ι ⟨i,h⟩).property
      rw [Axial.coord,dif_pos active] at eq
      constructor
      · exact fun hi => ⟨⟨i,h⟩,rfl,eq.mpr (T.part_contains _ hi)⟩
      rintro ⟨j,rfl,hj⟩
      exact near (eq.mp hj)
    have np : p ∉ (e i).2.val := mt (mem i).mpr h
    filter_upwards [lim.eventually ((T.part_closed (e i)).isOpen_compl.eventually_mem np)] with y ny
    refine ⟨fun hi => False.elim (ny hi),?_⟩
    rintro ⟨j,rfl,_⟩
    exact False.elim (h j.property)
  exact ⟨E.P,E.mem,E.atp,A,⟨fun i => E.pos (ι i),E.pos.injective.comp inj⟩,
    eventually_all.mpr germ⟩

def refineBy (e : Fin m ≃ T.Pieces) : Arrangement n m d where
  B := T.B
  Y i := (e i).2.val
  cp := T.cp
  sub i := (T.part_contains (e i)).trans (T.sub _)
  cl i := T.part_closed (e i)
  atlas _ h := T.refine_axes e h

def components (e : Fin m ≃ T.Pieces) : Crossings n m d where
  B := T.B
  Y i := (e i).2.val
  cp := T.cp
  sm i := T.part_smooth (e i)
  sub := (T.refineBy e).sub
  Z := (T.refineBy e).Z
  top := (T.refineBy e).full
  ctrl := (T.refineBy e).layers
  patches p hp := by
    obtain ⟨E⟩ := (T.refineBy e).atlas _ hp
    exact ⟨E.P,0,_,_,E.coord,E.mem,E.atp,⟨E.A,rfl⟩,
      ⟨hp,fun a ha => (E.active a).mp ha⟩,E.marked,E.equation⟩
end Arrangement
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent
open scoped Topology
variable {n r d e : ℕ} {D : ConePoly (d+1)} {f : HSpace n → HSpace (d+1)}

namespace Arrangement

def Admissible (T : Arrangement n r d) (D : ConePoly (d+1))
    (f : HSpace n → HSpace (d+1)) : Prop :=
  ∀ b : HChartSpace (d+1) → HomVec n,
    (∀ᶠ y in 𝓝 0, DifferentiableAt ℂ b y ∧ b y ≠ 0 ∧ projPt (b y) ∈ T.B) →
    ∃ g : HChartSpace (d+1) → HomVec (d+1),
      ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ g y ∧ g y ≠ 0 ∧
        projPt (g y) = f (projPt (b y)) ∧
        ((∀ a, projPt (b y) ∉ T.Y a) → value D (g y) ≠ 0)
variable {T : Arrangement n r d}

lemma Admissible.refine {m : ℕ} (h : T.Admissible D f) (ι : Fin m ≃ T.Pieces) :
    OffMarks (T.components ι) D f := by
  intro b hb
  obtain ⟨g,hg⟩ := h b hb
  exact ⟨g,hg.mono fun _ z => ⟨z.1,z.2.1,z.2.2.1,fun a => z.2.2.2 ((T.avoid ι _).mp a)⟩⟩

lemma Admissible.clear (h : T.Admissible D f) (empty : IsEmpty T.Pieces) :
    PowerData (d+1) e D T.B f := by
  intro p hp
  obtain ⟨E⟩ := T.atlas p hp
  have b : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ E.P.g y ∧ E.P.g y ≠ 0 ∧
      projPt (E.P.g y) ∈ T.B := by
    filter_upwards [E.P.lift.1.eventually_mem E.mem] with y hy
    exact ⟨E.P.lift.2.1.differentiableAt (E.P.lift.1.mem_nhds hy),E.P.lift.2.2 _ hy⟩
  obtain ⟨g,hg⟩ := h _ b
  refine ⟨E.P,∅,g,E.mem,E.atp,?_,?_⟩
  · filter_upwards [hg] with y h
    refine ⟨h.1,h.2.1,fun _ => h.2.2.2 ?_⟩
    intro a ha
    exact empty.false ⟨a,_,_,ha,rfl⟩
  filter_upwards [hg] with y h
  rw [show coverPow ∅ e y = y by funext i; simp [coverPow]]
  exact h.2.2.1

theorem Admissible.power (h : T.Admissible D f) (he : 0 < e) :
    ∃ (A : Obj) (g : A.Space → HSpace (d+1)),
      g '' A.S = f '' T.B ∧ PowerData (d+1) e D A.S g := by
  classical
  cases isEmpty_or_nonempty T.Pieces with
  | inl emp =>
    have atlas : HasCharts T.B (d+1) := (T.layers.2 _ T.full).2
    exact ⟨⟨n,T.B,SmallHodge.Chow.algebraic atlas T.cp⟩,f,rfl,h.clear emp⟩
  | inr live =>
    letI : Finite T.Pieces := T.pieces_finite
    letI : Fintype T.Pieces := Fintype.ofFinite _
    let q := Fintype.card T.Pieces
    letI : NeZero q := ⟨(Fintype.card_pos_iff.mpr live).ne'⟩
    let ι : Fin q ≃ T.Pieces := (Fintype.equivFin _).symm
    obtain ⟨N,Z,g,cp,ch,im,pw⟩ := (h.refine ι).power he
    exact ⟨⟨N,Z,SmallHodge.Chow.algebraic ch cp⟩,g,im,pw⟩
end Arrangement

def MarkedModel (D : ConePoly (d+1)) : Prop :=
  ∃ (n r : ℕ) (T : Arrangement n r d) (f : HSpace n → HSpace (d+1)),
    (Branch.ambient (d+1)).S ⊆ f '' T.B ∧ T.Admissible D f

theorem MarkedModel.power (h : MarkedModel D) (he : 0 < e) :
    ∃ (A : Obj) (g : A.Space → HSpace (d+1)),
      (Branch.ambient (d+1)).S ⊆ g '' A.S ∧ PowerData (d+1) e D A.S g := by
  obtain ⟨n,r,T,f,hit,h⟩ := h
  obtain ⟨A,g,im,pw⟩ := h.power he
  exact ⟨A,g,im.symm ▸ hit,pw⟩
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Module SmallHodge.Splitting
open scoped Topology
variable {ι : Type} [Fintype ι] {d k e : ℕ}
  {x : HChartSpace d} {w : ι → ℂ} {Q : HChartSpace d → (ι → ℂ)}
set_option maxHeartbeats 1200000 in
theorem local_root_axes [DecidableEq ι] (he : 0 < e) (A : Finset ι)
    (eq : ∀ i, w i ^ e = Q x i) (van : ∀ i, i ∈ A ↔ w i = 0)
    (diff : ContDiffAt ℂ 1 Q x)
    (surj : Function.Surjective (fderiv ℂ (fun y => fun i : A => Q y i) x)) :
    ∃ (R : RootPatch Q e x w) (j : A ↪ Fin d),
      ∀ v, ∀ i : A, R.roots v i.val = v (j i) := by
  let F : HChartSpace d → A → ℂ := fun y i => Q y i
  have zero : F x = 0 := by
    funext i
    change Q x i = 0
    rw [← eq,(van i).mp i.property,zero_pow he.ne']
  have sm : ContDiffAt ℂ 1 F x := contDiffAt_pi.mpr fun i => contDiffAt_pi.mp diff i
  obtain ⟨k,E,P,G,origin,dG,left,right⟩ := frame sm zero surj
  let I := axes E
  let π := coverPow I e
  let B (u) := G (π u)
  have p0 : π 0 = 0 := power_zero I he
  have b0 : B 0 = x := by rw [show B 0 = G (π 0) from rfl,p0,origin]
  have dπ : ContDiffAt ℂ 1 π 0 := power_smooth _ _
  have dB : ContDiffAt ℂ 1 B 0 :=
    (show ContDiffAt ℂ 1 G (π 0) from p0.symm ▸ dG).comp 0 dπ
  have dx : Tendsto G (𝓝 0) (𝓝 x) := by rw [← origin]; exact dG.continuousAt
  have dy : Tendsto B (𝓝 0) (𝓝 x) := by rw [← b0]; exact dB.continuousAt
  have dp : Tendsto π (𝓝 0) (𝓝 0) := by
    simpa only [p0] using dπ.continuousAt.tendsto
  have inv (i) : ∃ R : ℂ → ℂ, i ∉ A → R (Q x i) = w i ∧ ContDiffAt ℂ 1 R (Q x i) ∧
      (∀ᶠ t in 𝓝 (Q x i), (R t)^e = t) ∧ (∀ᶠ z in 𝓝 (w i), R (z^e) = z) := by
    by_cases a : i ∈ A
    · exact ⟨0,fun h => absurd a h⟩
    rw [← eq i]
    obtain ⟨R,t⟩ := root_inverse he (fun h => a ((van i).mpr h))
    exact ⟨R,fun _ => t⟩
  choose R hR using inv
  let roots (u : HChartSpace d) (i : ι) :=
    if a : i ∈ A then (order E u).1 ⟨i,a⟩ else R i (Q (B u) i)
  let read (v : HChartSpace d × (ι → ℂ)) :=
    (order E).symm (fun i : A => v.2 i,P (v.1-x))
  have active (u : HChartSpace d) (i : A) : roots u i = (order E u).1 i :=
    dif_pos i.property
  have inactive (u : HChartSpace d) {i : ι} (a : i ∉ A) :
      roots u i = R i (Q (B u) i) := dif_neg a
  have r0 : roots 0 = w := by
    funext i
    by_cases a : i ∈ A
    · rw [show roots 0 i = _ from active 0 ⟨i,a⟩,map_zero,(van i).mp a]
      rfl
    rw [inactive _ a,b0,(hR _ a).1]
  have read0 : read (x,w) = 0 := by
    have z : (fun i : A => w i) = 0 := funext fun i => (van i).mp i.property
    unfold read
    simp only [z,sub_self,map_zero]
    exact (order E).symm.map_zero
  have ds : ContDiffAt ℂ 1 read (x,w) := by
    unfold read
    apply (order E).symm.contDiff.contDiffAt.comp
    have dc : ContDiffAt ℂ 1 (fun v : HChartSpace d × (ι → ℂ) => fun i : A => v.2 i) (x,w) := by
      have c : ContDiffAt ℂ 1 (Prod.snd : HChartSpace d × (ι → ℂ) → (ι → ℂ)) (x,w) := contDiffAt_snd
      exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mp c i
    exact dc.prodMk (P.contDiff.contDiffAt.comp _ (contDiffAt_fst.sub contDiffAt_const))
  have qbit (i : ι) : ContDiffAt ℂ 1 (fun y => Q y i) x := contDiffAt_pi.mp diff i
  have dr : ContDiffAt ℂ 1 roots 0 := by
    apply contDiffAt_pi.mpr
    intro i
    by_cases a : i ∈ A
    · simp only [roots,dif_pos a]
      exact contDiffAt_pi.mp ((order E).contDiff.contDiffAt.fst) ⟨i,a⟩
    simp only [roots,dif_neg a]
    have f : ContDiffAt ℂ 1 (fun y => Q y i) (B 0) := by rw [b0]; exact qbit i
    exact (show ContDiffAt ℂ 1 (R i) (Q (B 0) i) by rw [b0]; exact (hR i a).2.1).comp 0
      (f.comp 0 dB)
  have front : ∀ᶠ u in 𝓝 0, (F (B u),P (B u-x)) =
      (fun i => ((order E u).1 i)^e,(order E u).2) := by
    filter_upwards [dp.eventually left] with u hu
    exact hu.trans (order_power E u)
  refine ⟨⟨I,G,roots,read,origin,r0,read0,dG,dr,ds,?_,?_,?_,?_⟩,
    ⟨fun a => E (Sum.inl a),fun a b eq => Sum.inl.inj (E.injective eq)⟩,active⟩
  · have extra (i : ι) : ∀ᶠ u in 𝓝 0, i ∉ A → Q (G u) i ≠ 0 := by
      by_cases a : i ∈ A
      · exact Eventually.of_forall fun u h => absurd a h
      have nz : Q x i ≠ 0 := (eq i) ▸ pow_ne_zero e (fun h => a ((van i).mpr h))
      exact (dx.eventually ((qbit i).continuousAt.eventually_ne nz)).mono fun _ n _ => n
    filter_upwards [left,eventually_all.mpr extra] with u hu ex
    intro offu i
    by_cases a : i ∈ A
    · have ec : F (G u) ⟨i,a⟩ = (order E u).1 ⟨i,a⟩ := congrFun (congrArg Prod.fst hu) ⟨i,a⟩
      exact fun hz => order_off E u offu ⟨i,a⟩ (ec.symm.trans hz)
    exact ex i a
  · apply eventually_all.mpr
    intro i
    by_cases a : i ∈ A
    · filter_upwards [front] with u hu
      exact (congrArg (fun z : ℂ => z^e) (active u ⟨i,a⟩)).trans
        (congrFun (congrArg Prod.fst hu) ⟨i,a⟩).symm
    filter_upwards [dy.eventually ((qbit i).continuousAt.eventually (hR i a).2.2.1)] with u hu
    rw [inactive u a]
    exact hu
  · filter_upwards [front] with u hu
    apply (order E).injective
    unfold read
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have e2 : P (B u-x) = (order E u).2 := congrArg Prod.snd hu
    exact Prod.ext (funext (active u)) e2
  have extra (i : ι) : ∀ᶠ v in 𝓝 (x,w), i ∉ A → R i (v.2 i ^ e) = v.2 i := by
    by_cases a : i ∈ A
    · exact Eventually.of_forall fun _ h => absurd a h
    have cv : ContinuousAt (fun v : HChartSpace d × (ι → ℂ) => v.2 i) (x,w) :=
      (continuous_apply i).continuousAt.comp continuousAt_snd
    exact (cv.eventually (hR i a).2.2.2).mono fun _ hy _ => hy
  filter_upwards [continuousAt_fst.eventually right,eventually_all.mpr extra] with v hv ev
  intro sol
  have Eread : order E (read v) = (fun i : A => v.2 i,P (v.1-x)) :=
    (order E).apply_symm_apply _
  have ec : π (read v) = (order E).symm (F v.1,P (v.1-x)) := by
    apply (order E).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,show order E (π (read v)) = _ from
      order_power (e := e) E (read v),Eread]
    exact Prod.ext (funext fun i => sol i) rfl
  have eb : B (read v) = v.1 := by unfold B; rw [ec]; exact hv
  refine Prod.ext eb ?_
  funext i
  change roots (read v) i = v.2 i
  by_cases a : i ∈ A
  · exact (active (read v) ⟨i,a⟩).trans (congrFun (congrArg Prod.fst Eread) ⟨i,a⟩)
  rw [inactive _ a,eb,← sol i]
  exact ev i a
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped Topology
variable {n r d m e : ℕ} {z t : HomVec n} {p : HSpace (size n r d)}

namespace Data
variable (D : Data n r d m e)

def divisor (a : Fin r) : Set (HSpace (size n r d)) :=
  point m '' {u ∈ D.units | D.s u.1 a = 0}

lemma divisor_sub (a : Fin r) : D.divisor a ⊆ D.total := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,hu.1.1,rfl⟩

lemma divisor_closed (a : Fin r) : IsClosed (D.divisor a) := by
  have co : Continuous (fun v : Triple n r d => D.s v.1 a) :=
    (continuous_apply a).comp (D.cs.comp continuous_fst)
  have cp : IsCompact {u ∈ D.units | D.s u.1 a = 0} :=
    D.compact_units.inter_right (isClosed_eq co continuous_const)
  apply IsCompact.isClosed
  apply cp.image_of_continuousOn
  intro t ht
  have dv : DifferentiableAt ℂ (fun v : Triple n r d => vector m v.1 v.2.1 v.2.2) t :=
    vector_diff differentiableAt_fst differentiableAt_snd.fst differentiableAt_snd.snd
  exact ((proj_smooth (vector_ne D.hm ht.1.1.1 ht.1.1.2.2.1)).continuousAt.comp
    (f := fun v : Triple n r d => vector m v.1 v.2.1 v.2.2) dv.continuousAt).continuousWithinAt

lemma equal_zero (a : Fin r) (nz : z ≠ 0) (nt : t ≠ 0) (ht : projPt t ∈ D.B)
    (eq : projPt z = projPt t) : D.s z a = 0 ↔ D.s t a = 0 := by
  obtain ⟨c,hc,rfl⟩ := Facts.exists_smul_of_projPt_eq nz nt eq
  rw [D.scale c t hc nt ht, Pi.smul_apply,smul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hc)

lemma mem_divisor {D : Data n r d m e} (a : Fin r) (hp : p ∈ D.total)
    (nz : z ≠ 0) (eq : base n r d p = projPt z) : p ∈ D.divisor a ↔ D.s z a = 0 := by
  have rel (u : Triple n r d) (hu : u ∈ D.units) (ep : point m u = p) :
      D.s z a = 0 ↔ D.s u.1 a = 0 := by
    apply D.equal_zero a nz hu.1.1 hu.1.2.1
    rw [← eq, ← ep]
    exact base_eq D.hm hu.1.1 hu.1.2.2.1
  constructor
  · rintro ⟨u,h,e⟩
    exact (rel u h.1 e).mpr h.2
  intro h
  rw [D.unit_total] at hp
  obtain ⟨u,hu,ep⟩ := hp
  exact ⟨u,⟨hu,(rel u hu ep).mp h⟩,ep⟩
end Data
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Splitting
open scoped Topology
variable {n r d m e : ℕ} {J : Pick r d} {D : Data n r d m e} {i : Fin (n+1)}
  {p : HSpace (size n r d)} {P : LiftChart D.B d} {x : HChartSpace d}
  {σ : HChartSpace d → Fin r → ℂ} {g : HChartSpace d → Family r d}

lemma At.sol_zero {z : HomVec n} {s : Fin r → ℂ} {h : Family r d} {w : Root r d}
    (a : At D z s h J) (t : Solves e J s h w) (i : Fin r) :
    D.s z i = 0 ↔ w (i,J i) = 0 := by
  have eq : (w (i,J i))^e = s i * h i (J i) := by
    simpa only [equations,ite_true] using t (i,J i)
  rw [a.sec i]
  constructor
  · intro c
    by_contra bad
    exact pow_ne_zero e bad (eq.trans (congrFun c (J i)))
  intro c
  rw [c,zero_pow D.he.ne'] at eq
  rw [(mul_eq_zero.mp eq.symm).resolve_right (a.unit i),zero_smul]
set_option maxHeartbeats 1200000 in
theorem view_of_patch (hx : x ∈ P.U)
    (reg : ∀ᶠ y in 𝓝 x, At D (P.g y) (σ y) (g y) J)
    (hi : P.g x i ≠ 0) (mp : p ∈ D.total) (bp : base n r d p = projPt (P.g x))
    (R : RootPatch (fun y => equations J (σ y) (g y)) e x (extract m i J (P.g x) p)) :
    ∃ A : LiftChart D.total d, 0 ∈ A.U ∧ projPt (A.g 0) = p ∧
      ∀ᶠ v in 𝓝 0, ∀ a, projPt (A.g v) ∈ D.divisor a ↔ R.roots v (a,J a) = 0 := by
  obtain ⟨L,cL,back,front⟩ := unpack hx reg hi mp bp
  have loc := near_base_axis hx hi
  let T := coverPow R.I e
  have t0 : T 0 = 0 := power_zero R.I D.he
  have dT : Differentiable ℂ T := coverPow_diff _ _
  have tt : Tendsto T (𝓝 0) (𝓝 0) := by
    have h := (dT 0).continuousAt.tendsto
    rw [t0] at h
    exact h
  have tb : Tendsto R.base (𝓝 0) (𝓝 x) := by
    have h := R.base_reg.continuousAt.tendsto
    rw [R.atBase] at h
    exact h
  have tc := tb.comp tt
  let b (v) := P.g (R.base v)
  let F (v) := display m (b (T v)) J (R.roots v)
  let read (K) := R.read (L K)
  have f0 : projPt (F 0) = p := by
    simp only [F,b,t0,R.atBase,R.atRoots]
    exact (reg.self_of_nhds.recover hi mp bp).2.2
  have db : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ b u := by
    filter_upwards [tb.eventually loc,R.base_reg.eventually (by simp)] with u a d
    exact a.1.comp u (d.differentiableAt one_ne_zero)
  have forward : ∀ᶠ v in 𝓝 0, DifferentiableAt ℂ F v ∧ F v ≠ 0 ∧
      projPt (F v) ∈ D.total ∧ read (projPt (F v)) = v ∧
      projPt (b (T v)) = base n r d (projPt (F v)) := by
    filter_upwards [tt.eventually db,tc.eventually reg,tc.eventually front,R.power,
      R.roots_reg.eventually (by simp),R.left] with v d a h s z l
    have dp : DifferentiableAt ℂ (fun u => b (T u)) v := d.comp v (dT v)
    have val := display_data a (u := R.roots v) s
    refine ⟨display_diff dp (z.differentiableAt one_ne_zero),val.1,val.2.1,?_,val.2.2.symm⟩
    change R.read (L (projPt (display m (P.g ((R.base ∘ T) v)) J (R.roots v)))) = v
    rw [h]
    exact l
  have inverse : ∀ᶠ K in 𝓝 (projPt (F 0)), DifferentiableAt ℝ read K ∧
      (K ∈ D.total → projPt (F (read K)) = K) := by
    rw [f0]
    have tl : Tendsto L (𝓝 p) (𝓝 (x,extract m i J (P.g x) p)) := by
      rw [← cL]
      exact back.self_of_nhds.1.continuousAt.tendsto
    filter_upwards [back,tl.eventually R.right,tl.eventually (R.read_reg.eventually (by simp))]
      with K bk inv dr
    refine ⟨((dr.differentiableAt one_ne_zero).restrictScalars ℝ).comp K bk.1,?_⟩
    intro h
    obtain ⟨sol,pnt⟩ := bk.2 h
    have eq := inv sol
    exact (congrArg (fun y : HChartSpace d × Root r d =>
      projPt (display m (P.g y.1) J y.2)) eq).trans pnt
  obtain ⟨A,ha,ga⟩ := realize (f := read) (g := F) (B := D.total)
    (forward.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩) inverse
  refine ⟨A,ha,by rw [ga]; exact f0,?_⟩
  rw [ga]
  filter_upwards [forward,tc.eventually reg,R.power] with v h a t
  intro j
  exact (Data.mem_divisor j h.2.2.1 a.nz h.2.2.2.2.symm).trans (a.sol_zero t j)
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Splitting
open scoped Topology
variable {n r d m e : ℕ} {D : Data n r d m e} {p : HSpace (size n r d)}
set_option maxHeartbeats 900000 in
theorem axial_of_ready (ok : Ready D) (mp : p ∈ D.total) :
    Nonempty (Axial D.total D.divisor d p) := by
  classical
  have bm : base n r d p ∈ D.B := by
    obtain ⟨⟨z,w,c⟩,v,rfl⟩ := mp
    have val : D.Valid (z,w,c) := v
    rw [base_eq D.hm val.1 val.2.2.1]
    exact val.2.1
  obtain ⟨P,x,J,σ,g,hx,bp,reg,diff,all⟩ := ok _ bm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp reg.self_of_nhds.nz
  let u := extract m i J (P.g x) p
  have sol : Solves e J (σ x) (g x) u := (reg.self_of_nhds.recover hi mp bp.symm).2.1
  let A := Finset.univ.filter (fun j => u j = 0)
  have van (j) : j ∈ A ↔ u j = 0 := by simp [A]
  have zero (j) (hj : j ∈ A) : equations J (σ x) (g x) j = 0 := by
    rw [← sol j,(van j).mp hj,zero_pow D.he.ne']
  obtain ⟨R,j,active⟩ := local_root_axes (w := u) (x := x)
    (Q := fun y => equations J (σ y) (g y)) D.he A sol van diff (all A zero)
  obtain ⟨C,hc,ep,view⟩ := view_of_patch hx reg hi mp bp.symm R
  let S := Finset.univ.filter (fun a => (a,J a) ∈ A)
  have mem (a) : a ∈ S ↔ (a,J a) ∈ A := by simp [S]
  let ι (a : S) : A := ⟨(a.val,J a.val),(mem _).mp a.property⟩
  have inject : Function.Injective ι := by
    intro a b eq
    apply Subtype.ext
    exact congrArg (fun t : A => t.val.1) eq
  have nz : ∀ a, ∀ᶠ v in 𝓝 0, a ∉ S → R.roots v (a,J a) ≠ 0 := by
    intro a
    by_cases h : a ∈ S
    · exact Eventually.of_forall fun _ neg => absurd h neg
    have n0 : R.roots 0 (a,J a) ≠ 0 := by
      rw [R.atRoots]
      exact fun bad => h ((mem a).mpr ((van _).mpr bad))
    have co : ContinuousAt (fun v => R.roots v (a,J a)) 0 :=
      (continuous_apply _).continuousAt.comp R.roots_reg.continuousAt
    exact (co.eventually_ne n0).mono fun _ h _ => h
  refine ⟨C,hc,ep,S,⟨fun i => j (ι i),j.injective.comp inject⟩,?_⟩
  filter_upwards [view,eventually_all.mpr nz] with y hy ne
  intro a
  rw [hy]
  constructor
  · intro zero
    have hs : a ∈ S := Classical.byContradiction fun h => ne a h zero
    exact ⟨⟨a,hs⟩,rfl,(active y (ι ⟨a,hs⟩)).symm.trans zero⟩
  rintro ⟨i,rfl,zero⟩
  exact (active y (ι i)).trans zero

def Ready.arrangement {D : Data n r (d+1) m e} (h : Ready D) :
    Arrangement (size n r (d+1)) r d where
  B := D.total
  Y := D.divisor
  cp := D.compact_total
  sub := D.divisor_sub
  cl := D.divisor_closed
  atlas _ hp := axial_of_ready h hp
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Splitting SmallHodge.Descent
open scoped Topology
variable {n r d m e k : ℕ} {D : Data n r d m e}

def block (i : Fin (n+1)) (J : Pick r d) :
    HomVec (size n r d) →L[ℂ] HomVec n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (label n r d (Sum.inl (i,j),J))

theorem block_base {z : HomVec (size n r d)} (nz : z ≠ 0) (hz : projPt z ∈ D.total)
    {i : Fin (n+1)} {J : Pick r d} (hitp : hit (projPt z) i J) :
    block i J z ≠ 0 ∧ projPt (block i J z) ∈ D.B ∧
      base n r d (projPt z) = projPt (block i J z) := by
  have hi : z (axis i J) ≠ 0 := (diagonal_iff z nz _).mp hitp
  have read : baseRead i J (projPt z) = (z (axis i J))⁻¹ • block i J z := by
    funext j
    rw [baseRead,ratio_value hi,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rfl
  have eq := base_local hz hitp
  rw [read,projPt_smul _ (inv_ne_zero hi)] at eq
  refine ⟨fun zero => hi (congrFun zero i),?_,eq⟩
  rw [← eq]
  exact D.maps hz

theorem block_germ {b : HChartSpace k → HomVec (size n r d)}
    (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ b y ∧ b y ≠ 0 ∧ projPt (b y) ∈ D.total) :
    ∃ l : HChartSpace k → HomVec n, ∀ᶠ y in 𝓝 0,
      DifferentiableAt ℂ l y ∧ l y ≠ 0 ∧ projPt (l y) ∈ D.B ∧
      base n r d (projPt (b y)) = projPt (l y) := by
  have p := h.self_of_nhds
  have live : ∃ (i : Fin (n+1)) (J : Pick r d), hit (projPt (b 0)) i J := by
    obtain ⟨⟨z,w,c⟩,v,eq⟩ := p.2.2
    have t : D.Valid (z,w,c) := v
    obtain ⟨i,hi⟩ := Function.ne_iff.mp t.1
    obtain ⟨J,hJ⟩ := exists_pick t.2.2.1
    rw [← eq]
    exact ⟨i,J,(hit_iff D.hm t.1 t.2.2.1).mpr ⟨hi,hJ⟩⟩
  obtain ⟨i,J,hp⟩ := live
  have lim := (proj_smooth p.2.1).continuousAt.tendsto.comp p.1.continuousAt.tendsto
  refine ⟨block i J ∘ b,?_⟩
  filter_upwards [h,lim.eventually (near_hit hp)] with y hy hi
  exact ⟨(block i J).differentiableAt.comp _ hy.1,block_base hy.2.1 hy.2.2 hi⟩
variable {P : ConePoly (d+1)} {f : HSpace n → HSpace (d+1)}
  {T : Crossings n r d} {K : Data n r (d+1) m e}

theorem OffMarks.recover (good : OffMarks T P f) (ok : Ready K) (b : K.B = T.B)
    (van : ∀ z : HomVec n, z ≠ 0 → ∀ a, projPt z ∈ T.Y a → K.s z a = 0) :
    ok.arrangement.Admissible P (f ∘ base n r (d+1)) := by
  intro v hv
  obtain ⟨l,hl⟩ := block_germ (D := K) hv
  have c : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ l y ∧ l y ≠ 0 ∧ projPt (l y) ∈ T.B := by
    rw [← b]
    exact hl.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨g,hg⟩ := good l c
  refine ⟨g,?_⟩
  filter_upwards [hl,hg,hv] with y h q v
  refine ⟨q.1,q.2.1,q.2.2.1.trans (congrArg f h.2.2.2.symm),?_⟩
  intro avoid
  exact q.2.2.2 fun a ha => avoid a
    ((Data.mem_divisor (D := K) a v.2.2 h.2.1 h.2.2.2).mpr (van _ h.2.1 a ha))
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Splitting SmallHodge.Descent
open scoped Topology
variable {n r d e : ℕ}

theorem OffMarks.keep [NeZero r] {T : Crossings n r d} {D : ConePoly (d+1)}
    {f : HSpace n → HSpace (d+1)} (good : OffMarks T D f) (he : 0 < e) :
    ∃ (N : ℕ) (U : Arrangement N r d) (g : HSpace N → HSpace (d+1)),
      g '' U.B = f '' T.B ∧ U.Admissible D g ∧ PowerData (d+1) e D U.B g := by
  obtain ⟨m,K,b,ok,van⟩ := T.kummer he
  obtain ⟨c,ch,im,all⟩ := ok.complete
  refine ⟨_,ok.arrangement,f ∘ base n r (d+1),?_,good.recover ok b van,?_⟩
  · change (f ∘ base n r (d+1)) '' K.total = f '' T.B
    rw [Set.image_comp,im,b]
  intro p hp
  obtain ⟨A,I,u,ha,atp,safe,map⟩ := all p hp
  have useU : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ u y ∧ u y ≠ 0 ∧ projPt (u y) ∈ T.B := by
    rw [← b]
    exact safe.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨g,lg⟩ := good u useU
  refine ⟨A,I,g,ha,atp,?_,?_⟩
  · filter_upwards [safe,lg] with y sy gy
    exact ⟨gy.1,gy.2.1,fun oy => gy.2.2.2 fun a h =>
      sy.2.2.2 oy a (van _ sy.2.1 a h)⟩
  have lim := ((coverPow_diff I e) 0).continuousAt.tendsto
  rw [power_zero I he] at lim
  filter_upwards [map,lim.eventually lg] with v eq gv
  exact gv.2.2.1.trans (congrArg f eq)

theorem Arrangement.Admissible.keep {T : Arrangement n r d} {D : ConePoly (d+1)}
    {f : HSpace n → HSpace (d+1)} (h : T.Admissible D f) (he : 0 < e) :
    ∃ (N l : ℕ) (U : Arrangement N l d) (g : HSpace N → HSpace (d+1)),
      g '' U.B = f '' T.B ∧ U.Admissible D g ∧ PowerData (d+1) e D U.B g := by
  classical
  cases isEmpty_or_nonempty T.Pieces with
  | inl emp => exact ⟨n,r,T,f,rfl,h,h.clear emp⟩
  | inr live =>
    letI : Finite T.Pieces := T.pieces_finite
    letI : Fintype T.Pieces := Fintype.ofFinite _
    let q := Fintype.card T.Pieces
    letI : NeZero q := ⟨(Fintype.card_pos_iff.mpr live).ne'⟩
    let ι : Fin q ≃ T.Pieces := (Fintype.equivFin _).symm
    obtain ⟨N,U,g,im,ad,pw⟩ := (h.refine ι).keep he
    exact ⟨N,q,U,g,im,ad,pw⟩
end SmallHodge.Normal.Kummer

namespace SmallHodge.Normal.Ordered
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open SmallHodge.Splitting SmallHodge.Branch
open scoped Topology
variable {n m k d : ℕ} {p : ConePoly (k+1)}

def Splits (p : ConePoly (k+1)) (z : HomVec k) (h : Fin m → ℂ) : Prop :=
  ∀ t, Splitting.equation p (z,t) = ∏ i, (t-h i)

lemma roots_list (h : Fin m → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (h i))).roots = Finset.univ.val.map h := by
  have a := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map h)
  rw [Multiset.map_map] at a
  exact a

lemma roots_perm {u v : Fin m → ℂ} (eq : ∀ t : ℂ, (∏ i, (t-u i)) = ∏ i, (t-v i)) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, u i = v (e i) := by
  classical
  have p : (∏ i, (Polynomial.X - Polynomial.C (u i))) =
      (∏ i, (Polynomial.X - Polynomial.C (v i))) := by
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
      using eq t
  have lists : Finset.univ.val.map u = Finset.univ.val.map v :=
    (roots_list u).symm.trans ((congrArg Polynomial.roots p).trans (roots_list v))
  have counts (f : Fin m → ℂ) (c : ℂ) :
      Fintype.card {i // f i = c} = (Finset.univ.val.map f).count c := by
    rw [Fintype.card_subtype,Multiset.count_map]
    simp only [eq_comm (a := c)]
    rfl
  let a (c) : {i // u i = c} ≃ {i // v i = c} :=
    Fintype.equivOfCardEq (by rw [counts,counts,lists])
  exact ⟨Equiv.ofFiberEquiv a,fun i => (Equiv.ofFiberEquiv_map a i).symm⟩

lemma Splits.perm {z : HomVec k} {u v : Fin m → ℂ}
    (a : Splits p z u) (b : Splits p z v) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, u i = v (e i) :=
  roots_perm fun t => (a t).symm.trans (b t)

lemma Splits.scale (hp : Good p) {z : HomVec k} {h : Fin p.totalDegree → ℂ}
    (a : Splits p z h) {c : ℂ} (hc : c ≠ 0) :
    Splits p (c • z) (c • h) := by
  intro x
  obtain ⟨t,rfl⟩ : ∃ t : ℂ, x = c*t := ⟨x / c,(mul_div_cancel₀ _ hc).symm⟩
  rw [Splitting.equation,front_scale,Facts.eval_smul hp.1]
  change c ^ p.totalDegree * Splitting.equation p (z,t) = _
  rw [a t]
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
end SmallHodge.Normal.Ordered

-- QuotientDisk
namespace SmallHodge.QuotientExtension
open Set Filter Metric Complex
open scoped Topology Real
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {r M : ℝ}
variable {F G : ℂ → ℂ} {a : ℂ} {S : Set ℂ}

def filled (F : ℂ → ℂ) (z : ℂ) := limUnder (𝓝[≠] z) F

lemma filled_eq (c : ContinuousAt F a) : filled F a = F a :=
  (continuousAt_iff_punctured_nhds.mp c).limUnder_eq

lemma fill (hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ F z)
    (bound : ∀ᶠ z in 𝓝[≠] a, ‖F z‖ ≤ M) : DifferentiableAt ℂ (filled F) a := by
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] a) (fun z => ‖F z - F a‖) := by
    refine ⟨M + ‖F a‖,?_⟩
    change ∀ᶠ z in 𝓝[≠] a, ‖F z - F a‖ ≤ M + ‖F a‖
    filter_upwards [bound] with z hz
    exact (norm_sub_le _ _).trans (add_le_add_left hz _)
  have ht := tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb
  have eg : F =ᶠ[𝓝[≠] a] filled F := hd.mono fun z h => (filled_eq h.continuousAt).symm
  have hc : ContinuousAt (filled F) a := continuousAt_iff_punctured_nhds.mpr (ht.congr' eg)
  apply AnalyticAt.differentiableAt
  apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
  filter_upwards [hd,eventually_eventually_nhdsWithin.mpr eg,self_mem_nhdsWithin] with z h e ne
  exact h.congr_of_eventuallyEq (Filter.EventuallyEq.symm (e.filter_mono
    (le_of_eq (nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds ne)).symm)))

lemma isolated (op : IsOpen S) (con : IsPreconnected S) (ha : a ∈ S)
    (hg : ∀ z ∈ S, DifferentiableAt ℂ G z) (ne : ∃ z ∈ S, G z ≠ 0) :
    ∀ᶠ z in 𝓝[≠] a, G z ≠ 0 := by
  have h : AnalyticOnNhd ℂ G S :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hg z hz).differentiableWithinAt) op
  obtain ⟨z,hz,nz⟩ := ne
  by_contra bad
  exact nz (h.eqOn_zero_of_preconnected_of_frequently_eq_zero con ha bad hz)

lemma filled_at (op : IsOpen S) (con : IsPreconnected S) (ha : a ∈ S)
    (hf : ∀ z ∈ S, DifferentiableAt ℂ F z) (hg : ∀ z ∈ S, DifferentiableAt ℂ G z)
    (ne : ∃ z ∈ S, G z ≠ 0) (bd : ∀ z ∈ S, ‖F z / G z‖ ≤ M) :
    DifferentiableAt ℂ (filled (fun z => F z / G z)) a := by
  have hs : ∀ᶠ z in 𝓝[≠] a, z ∈ S := mem_nhdsWithin_of_mem_nhds (op.mem_nhds ha)
  refine fill ?_ (M := M) (hs.mono fun z hz => bd z hz)
  filter_upwards [hs,isolated op con ha hg ne] with z hz nz
  exact (hf z hz).div (hg z hz) nz
end SmallHodge.QuotientExtension

-- QuotientCircle
namespace SmallHodge.QuotientExtension
open Set Filter Metric Complex
open scoped Topology Real
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {r M : ℝ}
variable {F G : ℂ → ℂ}

lemma center (pos : 0 < r) (lt : r < 2)
    (hf : ∀ z ∈ ball (0 : ℂ) 2, DifferentiableAt ℂ F z)
    (hg : ∀ z ∈ ball (0 : ℂ) 2, DifferentiableAt ℂ G z)
    (bd : ∀ z ∈ ball (0 : ℂ) 2, ‖F z / G z‖ ≤ M)
    (circle : ∀ z ∈ sphere (0 : ℂ) r, G z ≠ 0) (ne : G 0 ≠ 0) :
    ((2 * π * I : ℂ)⁻¹ • ∮ z in C(0,r), z⁻¹ • (F z / G z)) = F 0 / G 0 := by
  let q := fun z => F z / G z
  have x : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  have h : ∀ z ∈ ball (0 : ℂ) 2, DifferentiableAt ℂ (filled q) z :=
    fun _ hz => filled_at isOpen_ball (convex_ball (0 : ℂ) 2).isPreconnected hz hf hg
      ⟨0,x,ne⟩ bd
  have inc : closedBall (0 : ℂ) r ⊆ ball 0 2 := closedBall_subset_ball lt
  have reg (z) (hz : z ∈ ball (0 : ℂ) 2) (nz : G z ≠ 0) : filled q z = F z / G z :=
    filled_eq ((hf z hz).div (hg z hz) nz).continuousAt
  rw [← reg 0 x ne,
    ← two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty (mem_ball_self pos)
      (show ContinuousOn (filled q) (closedBall (0 : ℂ) r) from fun _ hz =>
        (h _ (inc hz)).continuousAt.continuousWithinAt)
      (fun _ hz => h _ (inc (ball_subset_closedBall hz.1)))]
  congr 1
  apply circleIntegral.integral_congr pos.le
  intro z hz
  simp only [sub_zero,reg z (inc (sphere_subset_closedBall hz)) (circle z hz)]

lemma choose_radius (hg : ∀ z ∈ ball (0 : ℂ) 2, DifferentiableAt ℂ G z)
    (ne : G 1 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 2 ∧ ∀ z ∈ sphere (0 : ℂ) r, G z ≠ 0 := by
  have h := isolated isOpen_ball (convex_ball (0 : ℂ) 2).isPreconnected
    (mem_ball_self (by norm_num : (0 : ℝ) < 2)) hg ⟨1,by simp [mem_ball],ne⟩
  obtain ⟨s,hs,hit⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨r,hr,lt⟩ := exists_between (lt_min hs (by norm_num : (0 : ℝ) < 2))
  refine ⟨r,hr,(lt_min_iff.mp lt).2,?_⟩
  intro z hz
  refine hit ⟨mem_ball.mpr ((mem_sphere.mp hz).trans_lt (lt_min_iff.mp lt).1),?_⟩
  exact sphere_disjoint_ball.ne_of_mem hz (mem_ball_self hr)
end SmallHodge.QuotientExtension

-- QuotientSlice
namespace SmallHodge.QuotientExtension
open Set Filter Metric Complex
open scoped Topology Real
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {r M : ℝ}
variable {F G : (Fin d → ℂ) → ℂ}

structure Slice (U : Set (Fin d → ℂ)) (G : (Fin d → ℂ) → ℂ) (x : Fin d → ℂ) where
  v : Fin d → ℂ
  r : ℝ
  pos : 0 < r
  lt : r < 2
  V : Set (Fin d → ℂ)
  op : IsOpen V
  base : x ∈ V
  inside : ∀ y ∈ V, ∀ t ∈ ball (0 : ℂ) 2, y + t • v ∈ U
  circle : ∀ y ∈ V, ∀ t ∈ sphere (0 : ℂ) r, G (y + t • v) ≠ 0

lemma line_diff {v y : Fin d → ℂ} {s : ℂ}
    (df : DifferentiableAt ℂ F (y + s • v)) :
    DifferentiableAt ℂ (fun t : ℂ => F (y + t • v)) s := by
  exact df.comp s (show DifferentiableAt ℂ (fun t : ℂ => y + t • v) s by fun_prop)

lemma slice_exists (op : IsOpen U) (hx : x ∈ U)
    (dg : ∀ y ∈ U, DifferentiableAt ℂ G y)
    (cl : x ∈ closure {y | G y ≠ 0}) : Nonempty (Slice U G x) := by
  obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  have pos : 0 < b/4 := by positivity
  obtain ⟨w,hw,nw⟩ := mem_closure_iff.mp cl _ isOpen_ball (mem_ball_self pos)
  let v := w - x
  have hv : ‖v‖ < b/4 := by simpa only [v,← dist_eq_norm] using mem_ball.mp hw
  have into : ∀ y ∈ ball x (b/4), ∀ t ∈ ball (0 : ℂ) 2, y + t • v ∈ U := by
    intro y hy t ht
    apply sub
    have nt : ‖t‖ < 2 := by simpa using mem_ball.mp ht
    have yy := mem_ball.mp hy
    rw [mem_ball,dist_eq_norm,add_sub_right_comm]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul,← dist_eq_norm]
    linarith [mul_le_mul_of_nonneg_right nt.le (norm_nonneg v)]
  have xmem : x ∈ ball x (b/4) := mem_ball_self pos
  obtain ⟨r,hr,lt,c⟩ := choose_radius (G := fun t => G (x + t • v))
    (fun t ht => line_diff (dg _ (into _ xmem t ht))) (by simpa [v] using nw)
  let D := {y ∈ U | G y ≠ 0}
  have od : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (op.mem_nhds hy.1) ((dg _ hy.1).continuousAt.eventually_ne hy.2)
  let L := fun q : ℂ × (Fin d → ℂ) => q.2 + q.1 • v
  have con : Continuous L := by unfold L; fun_prop
  have hit : sphere (0 : ℂ) r ×ˢ {x} ⊆ L ⁻¹' D := by
    rintro ⟨t,y⟩ ⟨ht,e⟩
    change y = x at e
    subst y
    exact ⟨into _ xmem _ (closedBall_subset_ball lt (sphere_subset_closedBall ht)),c t ht⟩
  obtain ⟨A,V,_,ov,sa,xv,h⟩ := generalized_tube_lemma (isCompact_sphere _ _)
    isCompact_singleton (od.preimage con) hit
  exact ⟨v,r,hr,lt,V ∩ ball x (b/4),ov.inter isOpen_ball,⟨xv rfl,xmem⟩,
    fun y hy => into _ hy.2,fun y hy t ht => (h (a := (t,y)) ⟨sa ht,hy.1⟩).2⟩
end SmallHodge.QuotientExtension

-- QuotientDense
namespace SmallHodge.QuotientExtension
open Set Filter Metric Complex
open scoped Topology Real
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {r M : ℝ}
variable {F G : (Fin d → ℂ) → ℂ}
variable (s : Slice U G x)

lemma Slice.sub : s.V ⊆ U := by
  intro y hy
  simpa using s.inside _ hy 0 (mem_ball_self (by norm_num))

lemma Slice.freq (dg : ∀ y ∈ U, DifferentiableAt ℂ G y) {y} (hy : y ∈ s.V) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), G (y + t • s.v) ≠ 0 := by
  have h : (s.r : ℂ) ∈ sphere (0 : ℂ) s.r := by
    rw [mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg s.pos.le]
  exact isolated (G := fun t => G (y + t • s.v)) isOpen_ball
    (convex_ball (0 : ℂ) 2).isPreconnected (mem_ball_self (by norm_num))
    (fun t ht => line_diff (dg _ (s.inside _ hy _ ht)))
    ⟨s.r,closedBall_subset_ball s.lt (sphere_subset_closedBall h),s.circle _ hy _ h⟩

lemma Slice.dense (dg : ∀ y ∈ U, DifferentiableAt ℂ G y) :
    s.V ⊆ closure {z ∈ s.V | G z ≠ 0} := by
  intro y hy
  have h : Tendsto (fun t : ℂ => y + t • s.v) (𝓝[≠] (0 : ℂ)) (𝓝 y) := by
    have c : Continuous (fun t : ℂ => y + t • s.v) := by fun_prop
    simpa using (c.continuousAt (x := 0)).continuousWithinAt (s := {0}ᶜ) |>.tendsto
  apply _root_.mem_closure_iff.mpr
  intro W op hw
  obtain ⟨t,tW,tV,ne⟩ := ((h.eventually (op.eventually_mem hw)).and
    ((h.eventually (s.op.eventually_mem hy)).and (s.freq dg hy))).exists
  exact ⟨_,tW,tV,ne⟩
end SmallHodge.QuotientExtension

-- QuotientExtend
namespace SmallHodge.QuotientExtension
open Set Filter Metric Complex
open scoped Topology Real
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {r M : ℝ}
variable {F G : (Fin d → ℂ) → ℂ}
variable (s : Slice U G x)

def Slice.integrand (F : (Fin d → ℂ) → ℂ) (t : ℂ) (y : Fin d → ℂ) :=
  t⁻¹ • (F (y + t • s.v) / G (y + t • s.v))

def Slice.extend (F : (Fin d → ℂ) → ℂ) (y : Fin d → ℂ) :=
  (2 * π * I : ℂ)⁻¹ • ∮ t in C(0,s.r), s.integrand F t y

lemma Slice.agree (df : ∀ y ∈ U, DifferentiableAt ℂ F y)
    (dg : ∀ y ∈ U, DifferentiableAt ℂ G y) (bd : ∀ y ∈ U, ‖F y / G y‖ ≤ M)
    {y} (hy : y ∈ s.V) (ny : G y ≠ 0) : s.extend F y = F y / G y := by
  have h := center (F := fun t => F (y + t • s.v)) (G := fun t => G (y + t • s.v))
    s.pos s.lt (fun t ht => line_diff (df _ (s.inside y hy t ht)))
    (fun t ht => line_diff (dg _ (s.inside y hy t ht)))
    (fun t ht => bd _ (s.inside y hy t ht)) (s.circle y hy) (by simpa)
  simpa only [Slice.extend,Slice.integrand,zero_smul,add_zero] using h

lemma Slice.diff (df : ∀ y ∈ U, DifferentiableAt ℂ F y)
    (dg : ∀ y ∈ U, DifferentiableAt ℂ G y) {y} (hy : y ∈ s.V) :
    DifferentiableAt ℂ (s.extend F) y := by
  refine (differentiableAt_const ((2 * π * I : ℂ)⁻¹)).smul
    (analytic_circle (s.integrand F) s.op hy s.pos.le ?_ ?_)
  · intro t ht z hz
    let L := fun q : ℂ × (Fin d → ℂ) => q.2 + q.1 • s.v
    have hin : L (t,z) ∈ U := s.inside _ hz _ (closedBall_subset_ball s.lt
      (sphere_subset_closedBall ht))
    have ne : t ≠ 0 := sphere_disjoint_ball.ne_of_mem ht (mem_ball_self s.pos)
    have c : Continuous L := by unfold L; fun_prop
    have ci : ContinuousAt (fun p : ℂ × (Fin d → ℂ) => p.1⁻¹) (t,z) :=
      continuousAt_fst.inv₀ ne
    exact ci.smul (((df _ hin).continuousAt.comp c.continuousAt).div
      ((dg _ hin).continuousAt.comp c.continuousAt) (s.circle z hz t ht))
  intro t ht z hz
  have hin := s.inside _ hz _ (closedBall_subset_ball s.lt (sphere_subset_closedBall ht))
  have h : DifferentiableAt ℂ (fun a => a + t • s.v) z := by fun_prop
  have hF : DifferentiableAt ℂ (fun a => F (a + t • s.v)) z := (df _ hin).comp z h
  have hG : DifferentiableAt ℂ (fun a => G (a + t • s.v)) z := (dg _ hin).comp z h
  have nz : (fun a => G (a + t • s.v)) z ≠ 0 := s.circle z hz t ht
  have q := hF.mul (hG.inv nz)
  change DifferentiableAt ℂ (fun a => t⁻¹ • (F (a + t • s.v) / G (a + t • s.v))) z
  simp only [div_eq_mul_inv]
  exact (differentiableAt_const t⁻¹).smul q
end SmallHodge.QuotientExtension

-- AJLog
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {I : Finset (Fin d)} {ρ : ℝ} {e : ℕ} {u v : HChartSpace d}

def coverExp (I : Finset (Fin d)) (u : HChartSpace d) : HChartSpace d :=
  fun i => if i ∈ I then Complex.exp (u i) else u i

def coverLog (I : Finset (Fin d)) (u : HChartSpace d) : HChartSpace d :=
  fun i => if i ∈ I then Complex.log (u i) else u i

def expand (I : Finset (Fin d)) (e : ℕ) (u : HChartSpace d) : HChartSpace d :=
  fun i => if i ∈ I then e • u i else u i

lemma coverExp_off (I : Finset (Fin d)) (u : HChartSpace d) : off I (coverExp I u) :=
  fun i hi => by simp [coverExp,hi,Complex.exp_ne_zero]

lemma coverExp_log (h : off I u) : coverExp I (coverLog I u) = u := by
  funext i
  by_cases hi : i ∈ I
  · simp [coverExp,coverLog,hi,Complex.exp_log (h i hi)]
  simp [coverExp,coverLog,hi]

lemma coverExp_expand (I : Finset (Fin d)) (e : ℕ) (u : HChartSpace d) :
    coverExp I (expand I e u) = coverPow I e (coverExp I u) := by
  funext i
  by_cases hi : i ∈ I <;> simp [coverExp,coverPow,expand,hi,Complex.exp_nat_mul]

lemma coverExp_diff (I : Finset (Fin d)) : Differentiable ℂ (coverExp I) := by
  apply differentiable_pi.mpr
  intro i
  by_cases hi : i ∈ I <;> simp only [coverExp,hi,↓reduceIte] <;> fun_prop

lemma expand_diff (I : Finset (Fin d)) (e : ℕ) : Differentiable ℂ (expand I e) := by
  apply differentiable_pi.mpr
  intro i
  by_cases hi : i ∈ I <;> simp only [expand,hi,↓reduceIte,nsmul_eq_mul] <;> fun_prop

lemma ball_iff (hρ : 0 < ρ) : u ∈ ball (0 : HChartSpace d) ρ ↔ ∀ i, ‖u i‖ < ρ := by
  rw [mem_ball,dist_zero_right,pi_norm_lt_iff hρ]

lemma coverPow_small (I : Finset (Fin d)) (pos : 0 < e) (hρ : 0 < ρ) (le : ρ ≤ 1) :
    MapsTo (coverPow I e) (ball 0 ρ) (ball 0 ρ) := by
  intro y hy
  apply (ball_iff hρ).mpr
  intro i
  have hi := (ball_iff hρ).mp hy i
  by_cases h : i ∈ I
  · rw [coverPow,if_pos h,norm_pow]
    exact lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg _) (hi.le.trans le) pos.ne') hi
  rwa [coverPow,if_neg h]
end SmallHodge.Splitting

-- AJDomain
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {I : Finset (Fin d)} {ρ : ℝ} {e : ℕ} {u v : HChartSpace d}

def logarithms (I : Finset (Fin d)) (ρ : ℝ) :=
  coverExp I ⁻¹' ball 0 ρ

lemma logs_open (I : Finset (Fin d)) (ρ : ℝ) : IsOpen (logarithms I ρ) :=
  isOpen_ball.preimage (coverExp_diff I).continuous

lemma logs_convex (I : Finset (Fin d)) (hρ : 0 < ρ) : Convex ℝ (logarithms I ρ) := by
  intro x hx y hy a b ha hb sum
  apply (ball_iff (u := coverExp I (a • x + b • y)) hρ).mpr
  intro i
  have ex := (ball_iff hρ).mp (show coverExp I x ∈ ball 0 ρ from hx) i
  have ey := (ball_iff hρ).mp (show coverExp I y ∈ ball 0 ρ from hy) i
  by_cases hi : i ∈ I
  · simp only [coverExp,hi,↓reduceIte,Complex.norm_exp,← Real.lt_log_iff_exp_lt hρ,
      Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re] at ex ey ⊢
    exact convex_Iio (Real.log ρ) ex ey ha hb sum
  simp only [coverExp,hi,↓reduceIte,Pi.add_apply,Pi.smul_apply] at ex ey ⊢
  rw [← dist_zero_right,← mem_ball]
  exact convex_ball (0 : ℂ) ρ (by simpa [mem_ball] using ex)
    (by simpa [mem_ball] using ey) ha hb sum

lemma off_around (I : Finset (Fin d)) (hρ : 0 < ρ) :
    ∃ u ∈ ball (0 : HChartSpace d) ρ, off I u := by
  let t : ℂ := (↑(ρ/2) : ℂ)
  refine ⟨fun _ => t,(ball_iff hρ).mpr (fun i => ?_),fun _ _ => ?_⟩
  · simpa [t,abs_of_pos hρ] using half_lt_self hρ
  exact Complex.ofReal_ne_zero.mpr (half_pos hρ).ne'

lemma logs_nonempty (I : Finset (Fin d)) (hρ : 0 < ρ) : (logarithms I ρ).Nonempty := by
  obtain ⟨y,hy,ny⟩ := off_around I hρ
  exact ⟨coverLog I y,by rw [logarithms,mem_preimage,coverExp_log ny]; exact hy⟩

lemma expand_into (I : Finset (Fin d)) (pos : 0 < e) (hρ : 0 < ρ) (le : ρ ≤ 1) :
    MapsTo (expand I e) (logarithms I ρ) (logarithms I ρ) := by
  intro x hx
  rw [logarithms,mem_preimage,coverExp_expand]
  exact coverPow_small I pos hρ le hx
end SmallHodge.Splitting

-- AJLocalLog
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {I : Finset (Fin d)} {ρ : ℝ} {e : ℕ} {u v : HChartSpace d}

def localLog (I : Finset (Fin d)) (x y : HChartSpace d) : HChartSpace d :=
  fun i => if i ∈ I then Complex.log (x i) + Complex.log (y i / x i) else y i

lemma off_event (h : off I x) : ∀ᶠ y in 𝓝 x, off I y := by
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ I
  · exact ((continuous_apply i).continuousAt.eventually_ne (h i hi)).mono (fun _ ne _ => ne)
  exact Eventually.of_forall fun _ e => (hi e).elim

lemma localLog_right (h : off I x) (hy : off I u) :
    coverExp I (localLog I x u) = u := by
  funext i
  by_cases hi : i ∈ I
  · simp only [coverExp,localLog,hi,↓reduceIte,Complex.exp_add,Complex.exp_log (h i hi),
      Complex.exp_log (div_ne_zero (hy i hi) (h i hi)),mul_div_cancel₀ _ (h i hi)]
  simp [coverExp,localLog,hi]

lemma localLog_diff (h : off I x) :
    DifferentiableAt ℂ (localLog I x) x := by
  apply differentiableAt_pi.mpr
  intro i
  have di : DifferentiableAt ℂ (fun y : HChartSpace d => y i) x :=
    (ContinuousLinearMap.proj i : HChartSpace d →L[ℂ] ℂ).differentiableAt
  by_cases hi : i ∈ I
  · simp only [localLog,hi,↓reduceIte]
    have dh : DifferentiableAt ℂ (fun y : HChartSpace d => y i / x i) x :=
      by simp only [div_eq_mul_inv]; exact di.mul (differentiableAt_const _)
    have ne : x i / x i ∈ Complex.slitPlane := by
      rw [div_self (h i hi)]
      exact Complex.one_mem_slitPlane
    have dl := DifferentiableAt.comp x (g := Complex.log) (f := fun y : HChartSpace d => y i / x i)
      (Complex.differentiableAt_log ne) dh
    exact (differentiableAt_const (Complex.log (x i))).add dl
  simpa only [localLog,hi,↓reduceIte] using di

lemma exp_shift (eq : coverExp I u = coverExp I v) (w : HChartSpace d) :
    coverExp I (w + (v-u)) = coverExp I w := by
  funext i
  have e := congrFun eq i
  by_cases hi : i ∈ I
  · simp only [coverExp,hi,↓reduceIte,Pi.add_apply,Pi.sub_apply,Complex.exp_add,Complex.exp_sub]
      at e ⊢
    rw [e,div_self (Complex.exp_ne_zero _),mul_one]
  simp only [coverExp,hi,↓reduceIte,Pi.add_apply,Pi.sub_apply] at e ⊢
  rw [e,sub_self,add_zero]

lemma shift_many (eq : coverExp I u = coverExp I v) (e : ℕ) :
    (fun w => w + (v-u))^[e] (expand I e u) = expand I e v := by
  have it (a b : HChartSpace d) (n : ℕ) : (fun w => w+b)^[n] a = a + n • b := by
    induction n with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',ih,succ_nsmul,add_assoc]
  rw [it]
  funext i
  by_cases hi : i ∈ I
  · simp only [expand,hi,↓reduceIte,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_sub]
    abel
  have e := congrFun eq i
  simp only [coverExp,expand,hi,↓reduceIte,Pi.add_apply,Pi.smul_apply,Pi.sub_apply] at e ⊢
  rw [e,sub_self,smul_zero,add_zero]
end SmallHodge.Splitting

-- AJPatch
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {I : Finset (Fin d)} {ρ : ℝ} {e : ℕ} {u v : HChartSpace d}
variable {g : HChartSpace d → HomVec k}

structure Patch (p : ConePoly (k+1)) (g : HChartSpace d → HomVec k)
    (I : Finset (Fin d)) (ρ : ℝ) : Prop where
  good : Good p
  pos : 0 < ρ
  small : ρ ≤ 1
  diff : DifferentiableOn ℂ g (ball 0 ρ)
  cont : ContinuousOn g (closedBall 0 ρ)
  regular : ∀ x ∈ ball 0 ρ, off I x → eval (g x) (discriminant p) ≠ 0
variable (a : Patch p g I ρ)
include a

lemma Patch.ne (hx : x ∈ logarithms I ρ) :
    eval ((g ∘ coverExp I) x) (discriminant p) ≠ 0 :=
  a.regular _ hx (coverExp_off _ _)

lemma Patch.der :
    DifferentiableOn ℂ (g ∘ coverExp I) (logarithms I ρ) :=
  a.diff.comp (coverExp_diff I).differentiableOn (fun _ h => h)

lemma Patch.bound :
    ∃ M : ℝ, ∀ y ∈ ball (0 : HChartSpace d) ρ, ∀ t,
      equation p (g (coverPow I p.totalDegree.factorial y),t) = 0 → ‖t‖ ≤ M := by
  obtain ⟨M,hM⟩ := a.good.bound ((isCompact_closedBall _ _).image_of_continuousOn a.cont)
  exact ⟨M,fun y hy => hM _ (mem_image_of_mem _
    (ball_subset_closedBall (coverPow_small I (Nat.factorial_pos _) a.pos a.small hy)))⟩

theorem Patch.enumeration :
    Nonempty (Enumeration p (logarithms I ρ) (g ∘ coverExp I)) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn a.cont
  obtain ⟨w,hw⟩ := logs_nonempty I a.pos
  refine a.good.enumeration (isCompact_closedBall (0 : HomVec k) (M+1)) (logs_open I ρ)
    (logs_convex I a.pos) a.der ?_ hw
  intro x hx
  refine ⟨interior_maximal ball_subset_closedBall isOpen_ball ?_,a.ne hx⟩
  rw [mem_ball,dist_zero_right]
  exact (hM _ (ball_subset_closedBall (show coverExp I x ∈ ball 0 ρ from hx))).trans_lt
    (lt_add_one _)
end SmallHodge.Splitting

-- AJDescent
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {I : Finset (Fin d)} {ρ : ℝ} {e : ℕ} {u v : HChartSpace d}
variable {g : HChartSpace d → HomVec k}
variable (a : Patch p g I ρ) (E : Enumeration p (logarithms I ρ) (g ∘ coverExp I))

def descend (i : Fin p.totalDegree) (y : HChartSpace d) :=
  E.h i (expand I p.totalDegree.factorial (coverLog I y))
include a

lemma deck (hu : u ∈ logarithms I ρ) (eq : coverExp I u = coverExp I v) (i) :
    E.h i (expand I p.totalDegree.factorial v) = E.h i (expand I p.totalDegree.factorial u) := by
  let T := fun w : HChartSpace d => w + (v-u)
  have dt : DifferentiableOn ℂ T (logarithms I ρ) :=
    (differentiable_id.add (differentiable_const _)).differentiableOn
  have into : MapsTo T (logarithms I ρ) (logarithms I ρ) := by
    intro w hw
    rw [logarithms,mem_preimage,show coverExp I (T w) = coverExp I w from exp_shift eq w]
    exact hw
  have hv := expand_into I (Nat.factorial_pos p.totalDegree) a.pos a.small hu
  rw [← shift_many eq p.totalDegree.factorial]
  exact E.period a.good (logs_open I ρ) (logs_convex I a.pos) a.der hv (a.ne hv) dt into
    (fun y _ => congrArg g (exp_shift eq y)) i

lemma descend_diff (i) (hx : x ∈ ball 0 ρ) (nx : off I x) :
    DifferentiableAt ℂ (descend E i) x := by
  have h : localLog I x x ∈ logarithms I ρ := by
    rwa [logarithms,mem_preimage,localLog_right nx nx]
  have hm := expand_into I (Nat.factorial_pos p.totalDegree) a.pos a.small h
  have diff := (E.solution i).1.differentiableAt ((logs_open _ _).mem_nhds hm)
  have der := diff.comp x (((expand_diff I p.totalDegree.factorial).differentiableAt).comp x
    (localLog_diff nx))
  apply der.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.eventually_mem hx,off_event nx] with y hy ny
  have mem : localLog I x y ∈ logarithms I ρ := by
    rwa [logarithms,mem_preimage,localLog_right nx ny]
  exact deck a E mem ((localLog_right nx ny).trans (coverExp_log ny).symm) i

lemma descend_factor (hx : x ∈ ball 0 ρ) (nx : off I x) (t : ℂ) :
    equation p (g (coverPow I p.totalDegree.factorial x),t) = ∏ i, (t - descend E i x) := by
  have h : coverLog I x ∈ logarithms I ρ := by rwa [logarithms,mem_preimage,coverExp_log nx]
  have hm := expand_into I (Nat.factorial_pos p.totalDegree) a.pos a.small h
  have v := E.factor _ hm t
  rw [Function.comp_apply,coverExp_expand,coverExp_log nx] at v
  exact v

lemma descend_bound :
    ∃ M : ℝ, ∀ i, ∀ y ∈ ball 0 ρ, off I y → ‖descend E i y‖ ≤ M := by
  obtain ⟨M,b⟩ := a.bound
  refine ⟨M,?_⟩
  intro i y hy ny
  apply b y hy
  rw [descend_factor a E hy ny]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
end SmallHodge.Splitting

-- AJRemovable
namespace SmallHodge.QuotientExtension
open Set Filter Metric Complex
open scoped Topology Real
variable {d : ℕ} {U : Set (Fin d → ℂ)} {x : Fin d → ℂ} {r M : ℝ}

lemma punctured_center {F G : ℂ → ℂ} (pos : 0 < r) (lt : r < 2)
    (hf : ∀ z ∈ ball (0 : ℂ) 2, G z ≠ 0 → DifferentiableAt ℂ F z)
    (hg : ∀ z ∈ ball (0 : ℂ) 2, DifferentiableAt ℂ G z)
    (bd : ∀ z ∈ ball (0 : ℂ) 2, G z ≠ 0 → ‖F z‖ ≤ M)
    (circle : ∀ z ∈ sphere (0 : ℂ) r, G z ≠ 0) (ne : G 0 ≠ 0) :
    ((2 * π * I : ℂ)⁻¹ • ∮ z in C(0,r), z⁻¹ • F z) = F 0 := by
  have x : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  have h : ∀ z ∈ ball (0 : ℂ) 2, DifferentiableAt ℂ (filled F) z := by
    intro z hz
    have ev : ∀ᶠ w in 𝓝[≠] z, w ∈ ball (0 : ℂ) 2 :=
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)
    have reg := isolated isOpen_ball (convex_ball (0 : ℂ) 2).isPreconnected hz hg ⟨0,x,ne⟩
    exact fill ((Eventually.and ev reg).mono (fun _ e => hf _ e.1 e.2)) (M := M)
      ((Eventually.and ev reg).mono (fun _ e => bd _ e.1 e.2))
  have inc : closedBall (0 : ℂ) r ⊆ ball 0 2 := closedBall_subset_ball lt
  have reg (z) (hz : z ∈ ball (0 : ℂ) 2) (nz : G z ≠ 0) : filled F z = F z :=
    filled_eq (hf z hz nz).continuousAt
  rw [← reg 0 x ne,
    ← two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty (mem_ball_self pos)
      (show ContinuousOn (filled F) (closedBall (0 : ℂ) r) from fun _ hz =>
        (h _ (inc hz)).continuousAt.continuousWithinAt)
      (fun _ hz => h _ (inc (ball_subset_closedBall hz.1)))]
  congr 1
  apply circleIntegral.integral_congr pos.le
  intro z hz
  simp only [sub_zero,reg z (inc (sphere_subset_closedBall hz)) (circle z hz)]
variable {F G : (Fin d → ℂ) → ℂ} (s : Slice U G x)

def Slice.repair (F : (Fin d → ℂ) → ℂ) (y : Fin d → ℂ) :=
  (2 * π * I : ℂ)⁻¹ • ∮ t in C(0,s.r), t⁻¹ • F (y + t • s.v)

lemma Slice.repair_agree (df : ∀ y ∈ U, G y ≠ 0 → DifferentiableAt ℂ F y)
    (dg : ∀ y ∈ U, DifferentiableAt ℂ G y) (bd : ∀ y ∈ U, G y ≠ 0 → ‖F y‖ ≤ M)
    {y} (hy : y ∈ s.V) (ny : G y ≠ 0) : s.repair F y = F y := by
  have h := punctured_center (F := fun t => F (y + t • s.v)) (G := fun t => G (y + t • s.v))
    s.pos s.lt (fun t ht nt => line_diff (df _ (s.inside y hy t ht) nt))
    (fun t ht => line_diff (dg _ (s.inside y hy t ht)))
    (fun t ht => bd _ (s.inside y hy t ht)) (s.circle y hy) (by simpa)
  simpa only [Slice.repair,zero_smul,add_zero] using h

lemma Slice.repair_diff (df : ∀ y ∈ U, G y ≠ 0 → DifferentiableAt ℂ F y)
    {y} (hy : y ∈ s.V) : DifferentiableAt ℂ (s.repair F) y := by
  let L := fun q : ℂ × (Fin d → ℂ) => q.2 + q.1 • s.v
  refine (differentiableAt_const ((2 * π * I : ℂ)⁻¹)).smul
    (analytic_circle (fun t z => t⁻¹ • F (z + t • s.v)) s.op hy s.pos.le ?_ ?_)
  · intro t ht z hz
    have hin : L (t,z) ∈ U := s.inside _ hz _ (closedBall_subset_ball s.lt
      (sphere_subset_closedBall ht))
    have ne : t ≠ 0 := sphere_disjoint_ball.ne_of_mem ht (mem_ball_self s.pos)
    have c : Continuous L := by unfold L; fun_prop
    have ci : ContinuousAt (fun p : ℂ × (Fin d → ℂ) => p.1⁻¹) (t,z) :=
      continuousAt_fst.inv₀ ne
    exact ci.smul ((df _ hin (s.circle z hz t ht)).continuousAt.comp c.continuousAt)
  intro t ht z hz
  have hin := s.inside _ hz _ (closedBall_subset_ball s.lt (sphere_subset_closedBall ht))
  have h : DifferentiableAt ℂ (fun a => a + t • s.v) z := by fun_prop
  have hF : DifferentiableAt ℂ (fun a => F (a + t • s.v)) z :=
    (df _ hin (s.circle z hz t ht)).comp z h
  exact (differentiableAt_const t⁻¹).smul hF
end SmallHodge.QuotientExtension

-- AJFactor
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {I : Finset (Fin d)} {ρ : ℝ} {e : ℕ} {u v : HChartSpace d}
variable {g : HChartSpace d → HomVec k}
open SmallHodge.QuotientExtension

def divisor (I : Finset (Fin d)) (x : HChartSpace d) := ∏ i ∈ I, x i

lemma divisor_ne : divisor I x ≠ 0 ↔ off I x := Finset.prod_ne_zero_iff

lemma divisor_diff (I : Finset (Fin d)) (x : HChartSpace d) :
    DifferentiableAt ℂ (divisor I) x := by
  unfold divisor
  fun_prop

lemma off_dense (I : Finset (Fin d)) :
    (0 : HChartSpace d) ∈ closure {x | divisor I x ≠ 0} := by
  apply Metric.mem_closure_iff.mpr
  intro ρ hρ
  obtain ⟨u,hu,nu⟩ := off_around I hρ
  exact ⟨u,divisor_ne.mpr nu,by rw [dist_comm]; exact mem_ball.mp hu⟩

def Factorization (p : ConePoly (k+1)) (U : Set (HChartSpace d)) (g : HChartSpace d → HomVec k)
    (h : Fin p.totalDegree → HChartSpace d → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (h i) U) ∧
  ∀ u ∈ U, ∀ t, equation p (g u,t) = ∏ i, (t - h i u)

lemma dense_eq {D : Set (HChartSpace d)} {f h : HChartSpace d → ℂ} (hx : x ∈ closure D)
    (df : ContinuousAt f x) (dh : ContinuousAt h x) (eq : EqOn f h D) :
    f x = h x := by
  have nn : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  apply tendsto_nhds_unique (df.continuousWithinAt (s := D))
  apply (dh.continuousWithinAt (s := D)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (eq hy).symm

theorem Patch.factor (a : Patch p g I ρ) :
    ∃ V : Set (HChartSpace d), IsOpen V ∧ 0 ∈ V ∧ V ⊆ ball 0 ρ ∧
      ∃ h, Factorization p V (g ∘ coverPow I p.totalDegree.factorial) h := by
  obtain ⟨E⟩ := a.enumeration
  obtain ⟨M,b⟩ := descend_bound a E
  have dd (x) (_ : x ∈ ball (0 : HChartSpace d) ρ) := divisor_diff I x
  obtain ⟨s⟩ := slice_exists isOpen_ball (mem_ball_self a.pos) dd (off_dense I)
  let h := fun i => s.repair (descend E i)
  have dd' i (x) (hx : x ∈ ball (0 : HChartSpace d) ρ) (n : divisor I x ≠ 0) :=
    descend_diff a E i hx (divisor_ne.mp n)
  have dh (i) : DifferentiableOn ℂ (h i) s.V :=
    fun y hy => (s.repair_diff (dd' i) hy).differentiableWithinAt
  have eh (i) {y} (hy : y ∈ s.V) (ny : divisor I y ≠ 0) :
      h i y = descend E i y :=
    s.repair_agree (dd' i) dd (fun z hz nz => b i z hz (divisor_ne.mp nz)) hy ny
  refine ⟨s.V,s.op,s.base,s.sub,h,dh,?_⟩
  intro u hu t
  have dg : DifferentiableOn ℂ (g ∘ coverPow I p.totalDegree.factorial) (ball 0 ρ) :=
    a.diff.comp (coverPow_diff _ _).differentiableOn
      (coverPow_small I (Nat.factorial_pos _) a.pos a.small)
  have c := dg.continuousOn.continuousAt (isOpen_ball.mem_nhds (s.sub hu))
  apply dense_eq (f := fun y => equation p ((g ∘ coverPow I p.totalDegree.factorial) y,t))
    (h := fun y => ∏ i, (t - h i y)) (s.dense dd hu)
  · exact (equation_smooth p _).continuousAt.comp (c.prodMk_nhds continuousAt_const)
  · exact (continuousOn_finsetProd (f := fun i y => t - h i y) Finset.univ (fun i _ =>
      continuousOn_const.sub (dh i).continuousOn)).continuousAt (s.op.mem_nhds hu)
  intro y hy
  exact (descend_factor a E (s.sub hy.1) (divisor_ne.mp hy.2) t).trans
    (Finset.prod_congr rfl (fun i _ => congrArg (t - ·) (eh i hy.1 hy.2).symm))
end SmallHodge.Splitting
section

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {r d : ℕ} {S D : Set (HSpace r)} {V : Set (HChartSpace d)}
theorem narrow (P : LiftChart S d) (op : IsOpen V) (sub : V ⊆ P.U) (inc : D ⊆ S)
    (inside : ∀ v ∈ V, projPt (P.g v) ∈ D) :
    ∃ Q : LiftChart D d, Q.U = V ∧ Q.g = P.g := by
  obtain ⟨W,ow,im⟩ := P.relative_open op sub
  have im' : (fun u => projPt (P.g u)) '' V = D ∩ W := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      exact ⟨image_subset_iff.mpr (show MapsTo _ V D from inside) hx,(im.subset hx).2⟩
    rw [im]
    exact fun _ hx => ⟨inc hx.1,hx.2⟩
  have iv : D ∩ W ⊆ S ∩ P.V := by
    rw [← im',← P.image]
    exact image_mono sub
  exact ⟨⟨V,W,P.g,P.h,
    ⟨op,P.lift.2.1.mono sub,fun u hu => ⟨(P.lift.2.2 u (sub hu)).1,inside u hu⟩⟩,
    ow,im',P.cont.mono iv,fun u hu => P.ret u (sub hu),fun u hu => P.inj u (sub hu)⟩,
    rfl,rfl⟩
end SmallHodge.Descent.Projection

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture
variable {m d : ℕ}
def nonzero (g : HChartSpace d → HomVec m) (U : Set (HChartSpace d)) : Prop :=
  ∀ y ∈ U, g y ≠ 0
end SmallHodge.Branch
end

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {I : Finset (Fin d)} {ρ : ℝ} {e : ℕ} {u v : HChartSpace d}
variable {g : HChartSpace d → HomVec k}

def Powered (A : Obj) (D : ConePoly k) (e : ℕ) (f : A.Space → HSpace k) : Prop :=
  ∀ y ∈ A.S, ∃ (P : LiftChart A.S k) (I : Finset (Fin k)) (g : HChartSpace k → HomVec k),
    0 ∈ P.U ∧ projPt (P.g 0) = y ∧
    (∀ᶠ u in 𝓝 0, DifferentiableAt ℂ g u ∧ g u ≠ 0 ∧ (off I u → eval (g u) D ≠ 0)) ∧
    (∀ᶠ u in 𝓝 0, projPt (g (coverPow I e u)) = f (projPt (P.g u)))

def PowerBases : Prop :=
  ∀ (k : ℕ) (D : ConePoly k), D ≠ 0 → (∃ j, D.IsHomogeneous j) →
    ∀ e : ℕ, 0 < e → ∃ (A : Obj) (f : A.Space → HSpace k),
      (Branch.ambient k).S ⊆ f '' A.S ∧ Powered A D e f

lemma patch_of_germ (hp : Good p)
    (ev : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ g u ∧ g u ≠ 0 ∧
      (off I u → eval (g u) (discriminant p) ≠ 0)) :
    ∃ ρ : ℝ, Patch p g I ρ ∧ nonzero g (ball 0 ρ) := by
  obtain ⟨r,hr,hit⟩ := nhds_basis_closedBall.mem_iff.mp ev
  let ρ := min r 1
  have inc : closedBall (0 : HChartSpace d) ρ ⊆ closedBall 0 r :=
    closedBall_subset_closedBall (min_le_left _ _)
  have sub := ball_subset_closedBall.trans inc
  exact ⟨ρ,⟨hp,lt_min hr one_pos,min_le_right _ _,
    fun y hy => (hit (sub hy)).1.differentiableWithinAt,
    fun y hy => (hit (inc hy)).1.continuousAt.continuousWithinAt,
    fun y hy => (hit (sub hy)).2.2⟩,fun y hy => (hit (sub hy)).2.1⟩

def OrderedLists (A : Obj) (p : ConePoly (k+1)) (f : A.Space → HSpace k) : Prop :=
  ∀ y ∈ A.S, ∃ (P : LiftChart A.S k) (g : HChartSpace k → HomVec k),
    y ∈ P.V ∧ DifferentiableOn ℂ g P.U ∧ nonzero g P.U ∧
      (∀ u ∈ P.U, projPt (g u) = f (projPt (P.g u))) ∧
      ∃ h : Fin p.totalDegree → HChartSpace k → ℂ, Factorization p P.U g h

theorem Powered.ordered (hp : Good p) {f : A.Space → HSpace k}
    (a : Powered A (discriminant p) p.totalDegree.factorial f) :
    OrderedLists A p f := by
  intro y hy
  obtain ⟨P,I,g,zero,eq,ev,ag⟩ := a y hy
  obtain ⟨ρ,b,nz⟩ := patch_of_germ hp ev
  obtain ⟨V,op,hv,inc,h,dh,roots⟩ := b.factor
  obtain ⟨W,hit,ow,hw⟩ := _root_.mem_nhds_iff.mp (inter_mem (P.lift.1.mem_nhds zero)
    (inter_mem (op.mem_nhds hv) ag))
  obtain ⟨Q,qw,qg⟩ := narrow P ow (fun _ z => (hit z).1) Subset.rfl
    (fun _ z => (P.lift.2.2 _ (hit z).1).2)
  have sub : Q.U ⊆ V := fun _ z => (hit (qw ▸ z)).2.1
  have into : MapsTo (coverPow I p.totalDegree.factorial) Q.U (ball 0 ρ) :=
    (coverPow_small I (Nat.factorial_pos _) b.pos b.small).mono_left (sub.trans inc)
  refine ⟨Q,g ∘ coverPow I p.totalDegree.factorial,?_,
    b.diff.comp (coverPow_diff I _).differentiableOn into,fun u hu => nz _ (into hu),?_,
    h,fun i => (dh i).mono sub,?_⟩
  · exact (Q.image.subset (show y ∈ (fun u => projPt (Q.g u)) '' Q.U from
      ⟨0,qw.symm ▸ hw,by rw [qg]; exact eq⟩)).2
  · intro u hu
    rw [qg]
    exact (hit (qw ▸ hu)).2.2
  intro u hu t
  exact roots u (sub hu) t
end SmallHodge.Splitting

namespace SmallHodge.Normal.Kummer
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Descent.Projection MvPolynomial
open scoped Topology
variable {n r d e : ℕ}

lemma projective_point (w : HomVec 0) : w = w 0 • (1 : HomVec 0) := by
  funext i
  have : i = 0 := Fin.ext (by omega)
  rw [this,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]

lemma ambient_point {x : HSpace 0} (hx : x ∈ (Branch.ambient 0).S) :
    projPt (1 : HomVec 0) = x := by
  obtain ⟨w,nw,rfl⟩ := hx
  have c : w 0 ≠ 0 := fun h => nw ((projective_point w).trans (by rw [h,zero_smul]))
  exact (projPt_smul (1 : HomVec 0) c).symm.trans
    (congrArg projPt (projective_point w).symm)

theorem power_zero_base {D : ConePoly 0} (ne : D ≠ 0) (hom : ∃ j, D.IsHomogeneous j) :
    Powered (Branch.ambient 0) D e id := by
  obtain ⟨j,hj⟩ := hom
  have val : eval (1 : HomVec 0) D ≠ 0 := by
    intro h
    have eq : line (1 : HomVec 0) D = 0 := by
      apply (line_zero _ _).mpr
      intro c _
      rw [Facts.eval_smul hj,h,mul_zero]
    apply ne
    apply MvPolynomial.funext
    intro z
    rw [projective_point z,← line_eval,eq,Polynomial.eval_zero,map_zero]
  let g := fun _ : HChartSpace 0 => (1 : HomVec 0)
  let f := fun _ : HSpace 0 => (0 : HChartSpace 0)
  have good : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ g u ∧ g u ≠ 0 ∧
      projPt (g u) ∈ (Branch.ambient 0).S ∧ f (projPt (g u)) = u :=
    Eventually.of_forall fun u => ⟨differentiableAt_const _,one_ne_zero,
      ⟨_,one_ne_zero,rfl⟩,Subsingleton.elim _ _⟩
  have back : ∀ᶠ p in 𝓝 (projPt (g 0)), DifferentiableAt ℝ f p ∧
      (p ∈ (Branch.ambient 0).S → projPt (g (f p)) = p) :=
    Eventually.of_forall fun _ => ⟨differentiableAt_const _,ambient_point⟩
  obtain ⟨P,mem,pg⟩ := realize good back
  intro y hy
  refine ⟨P,∅,g,mem,by rw [pg]; exact ambient_point hy,?_,?_⟩
  · exact Eventually.of_forall fun _ => ⟨differentiableAt_const _,one_ne_zero,fun _ => val⟩
  rw [pg]
  exact Eventually.of_forall fun _ => rfl

def MarkedAll : Prop :=
  ∀ (d : ℕ) (D : ConePoly (d+1)), D ≠ 0 → (∃ j, D.IsHomogeneous j) → MarkedModel D

theorem MarkedAll.power (h : MarkedAll) : PowerBases := by
  intro k D ne hg e he
  cases k with
  | zero =>
    exact ⟨Branch.ambient 0,id,fun y hy => ⟨y,hy,rfl⟩,power_zero_base ne hg⟩
  | succ d => exact (h d D ne hg).power he

def OrderedModel (p : ConePoly ((d+1)+1)) : Prop :=
  ∃ (n r : ℕ) (T : Arrangement n r d) (f : HSpace n → HSpace (d+1))
    (a : ProjAlg n T.B), (Branch.ambient (d+1)).S ⊆ f '' T.B ∧
      T.Admissible (discriminant p) f ∧ OrderedLists ⟨n,T.B,a⟩ p f

theorem MarkedModel.ordered {p : ConePoly ((d+1)+1)} (hp : Good p)
    (model : MarkedModel (discriminant p)) : OrderedModel p := by
  obtain ⟨n,r,T,f,hit,h⟩ := model
  obtain ⟨N,l,U,g,im,ad,pw⟩ := h.keep (Nat.factorial_pos p.totalDegree)
  have alg := SmallHodge.Chow.algebraic (U.layers.2 _ U.full).2 U.cp
  have got : Powered ⟨N,U.B,alg⟩ (discriminant p) p.totalDegree.factorial g := pw
  exact ⟨N,l,U,g,alg,im.symm ▸ hit,ad,got.ordered hp⟩
end SmallHodge.Normal.Kummer
section

namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m)

def kron : C(HSpace r × HSpace n,HSpace m) where
  toFun t ij := t.1 ((e.symm ij.1).1,(e.symm ij.2).1) * t.2 ((e.symm ij.1).2,(e.symm ij.2).2)
  continuous_toFun := by
    apply continuous_pi
    intro ij
    exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)

lemma tensor_proj (x : HomVec r) (y : HomVec n) :
    projPt (tensor e x y) = kron e (projPt x,projPt y) := by
  funext ij
  change tensor e x y ij.1 * star (tensor e x y ij.2) /
    (∑ i, tensor e x y i * star (tensor e x y i)) = _
  rw [tensor_norm_sum e x y _ (tensor_apply e x y)]
  simp only [kron,ContinuousMap.coe_mk,projPt,tensor,star_mul',div_mul_div_comm]
  ring
end SmallHodge.Padding

namespace SmallHodge.Descent
open SmallHodge.Padding
def slotPair (a b : ℕ) : SegreIndex a b (a*b+a+b) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring)
end SmallHodge.Descent
end

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
open Matrix

def area (b : HChartSpace d → HomVec n) (h : HChartSpace d → HomVec m)
    (x : HChartSpace d) (l : Fin (n+1)) (j k : Fin (m+1)) : HomVec d :=
  b x l • (h x j • frame h x k - h x k • frame h x j)

lemma area_apply (b : HChartSpace d → HomVec n) (h : HChartSpace d → HomVec m)
    (x : HChartSpace d) (l : Fin (n+1)) (j k : Fin (m+1)) (v : HomVec d) :
    area b h x l j k ⬝ᵥ v =
      b x l * (h x j * fderiv ℂ h x (fun i => v i.succ) k -
        h x k * fderiv ℂ h x (fun i => v i.succ) j) := by
  have e (i : Fin (m+1)) : frame h x i ⬝ᵥ v =
      v 0 * h x i + fderiv ℂ h x (fun j => v j.succ) i := congrFun (frame_mul h x v) i
  rw [area,smul_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,e,e]
  simp only [smul_eq_mul]
  ring

lemma frame_diff (op : IsOpen U) (db : DifferentiableOn ℂ b U) (hx : x ∈ U)
    (i : Fin (n+1)) (j : Fin (d+1)) :
    DifferentiableAt ℂ (fun y => frame b y i j) x := by
  have sm : ContDiffOn ℂ ∞ b U :=
    contDiffOn_pi.mpr fun l => scalar_smooth op (differentiableOn_pi.mp db l)
  have der : ContDiffAt ℂ ∞ (fderiv ℂ b) x :=
    (sm.contDiffAt (op.mem_nhds hx)).fderiv_right (by simp)
  let v : HomVec d := Pi.single j 1
  have d1 := (differentiableAt_const (v 0)).smul (db.differentiableAt (op.mem_nhds hx))
  have d2 := (der.differentiableAt (by simp)).clm_apply (differentiableAt_const
    (fun k : Fin d => v k.succ))
  simp only [frame,LinearMap.toMatrix'_apply]
  exact differentiableAt_pi.mp (d1.add d2) i
end SmallHodge.Branch

-- BranchCoordinates
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
open Matrix

abbrev Index (n d m : ℕ) := RowChoice n d × Fin (m+1) × Fin (m+1) ×
  Option (Fin (d+1) × Fin (n+1))

def width (n d m : ℕ) := Fintype.card (Index n d m) - 1

def enc (n d m : ℕ) : Index n d m ≃ Fin (width n d m + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel
    (Fintype.card_pos (α := Index n d m))).symm

def valSlot (a : RowChoice n d) (j k : Fin (m+1)) :=
  enc n d m (a,j,k,none)

def derSlot (a : RowChoice n d) (j k : Fin (m+1)) (i : Fin (d+1)) (l : Fin (n+1)) :=
  enc n d m (a,j,k,some (i,l))

def value (b : HChartSpace d → HomVec n) (h : HChartSpace d → HomVec m)
    (x : HChartSpace d) : Index n d m → ℂ
  | (a,j,k,none) => (restrict (frame b x) a).det * h x j * h x k
  | (a,j,k,some (i,l)) => ((restrict (frame b x) a).updateRow i (area b h x l j k)).det

def jet (b : HChartSpace d → HomVec n) (h : HChartSpace d → HomVec m)
    (x : HChartSpace d) : HomVec (width n d m) :=
  value b h x ∘ (enc n d m).symm

lemma jet_val (b : HChartSpace d → HomVec n) (h : HChartSpace d → HomVec m)
    (x : HChartSpace d) (a : RowChoice n d) (j k : Fin (m+1)) :
    jet b h x (valSlot a j k) = (restrict (frame b x) a).det * h x j * h x k := by
  simp only [jet,valSlot,Function.comp_apply,Equiv.symm_apply_apply,value]

lemma jet_der (b : HChartSpace d → HomVec n) (h : HChartSpace d → HomVec m)
    (x : HChartSpace d) (a : RowChoice n d) (j k : Fin (m+1)) (i : Fin (d+1))
    (l : Fin (n+1)) :
    jet b h x (derSlot a j k i l) =
      ((restrict (frame b x) a).updateRow i (area b h x l j k)).det := by
  simp only [jet,derSlot,Function.comp_apply,Equiv.symm_apply_apply,value]

lemma jet_ne (inj : Function.Injective (frame b x).mulVec) (ne : h x ≠ 0) :
    jet b h x ≠ 0 := by
  obtain ⟨a,ha⟩ := has_minor _ inj
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  intro e
  have u := congrFun e (valSlot a j j)
  rw [jet_val,Pi.zero_apply] at u
  exact mul_ne_zero (mul_ne_zero ha hj) hj u

lemma jet_diff (op : IsOpen U) (db : DifferentiableOn ℂ b U)
    (dh : DifferentiableOn ℂ h U) : DifferentiableOn ℂ (jet b h) U := by
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_pi.mpr
  intro i
  obtain ⟨⟨a,j,k,opt⟩,rfl⟩ := (enc n d m).surjective i
  have dH := differentiableAt_pi.mp (dh.differentiableAt (op.mem_nhds hx))
  have dB := differentiableAt_pi.mp (db.differentiableAt (op.mem_nhds hx))
  have dc := det_diff (fun y => restrict (frame b y) a) (v := x)
    (fun i j => frame_diff op db hx (a i) j)
  cases opt with
  | none =>
    simp only [jet,Function.comp_apply,Equiv.symm_apply_apply,value]
    exact (dc.mul (dH j)).mul (dH k)
  | some p =>
    obtain ⟨u,l⟩ := p
    simp only [jet,Function.comp_apply,Equiv.symm_apply_apply,value]
    apply det_diff
    intro i v
    by_cases e : i = u
    · subst i
      simp only [Matrix.updateRow_self,area,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      exact (dB l).mul (((dH j).mul (frame_diff op dh hx k v)).sub
        ((dH k).mul (frame_diff op dh hx j v)))
    simp only [Matrix.updateRow_ne e]
    exact frame_diff op db hx (a i) v
end SmallHodge.Branch

-- BranchChange
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b b' : HChartSpace d → HomVec n} {h h' : HChartSpace d → HomVec m}
  {L : HChartSpace d →L[ℂ] HChartSpace d} {τ : HChartSpace d → HChartSpace d}
  {y : HChartSpace d}
open Matrix

structure Change (b' b : HChartSpace d → HomVec n) (x y : HChartSpace d)
    (L : HChartSpace d →L[ℂ] HChartSpace d) where
  c : ℂ
  dc : HChartSpace d →L[ℂ] ℂ
  ne : c ≠ 0
  eq : b' x = c • b y
  der : ∀ v, fderiv ℂ b' x v = c • fderiv ℂ b y (L v) + dc v • b y

theorem change_exists (db' : DifferentiableAt ℂ b' x) (db : DifferentiableAt ℂ b (τ x))
    (dt : DifferentiableAt ℂ τ x) (ne : b (τ x) ≠ 0)
    (eq : ∀ᶠ u in 𝓝 x, b' u ≠ 0 ∧ projPt (b' u) = projPt (b (τ u))) :
    Nonempty (Change b' b x (τ x) (fderiv ℂ τ x)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have nz : b (τ x) i ≠ 0 := hi
  let c := fun u => b' u i * (b (τ u) i)⁻¹
  have diff := db.comp x dt
  have dc : DifferentiableAt ℂ c x :=
    (differentiableAt_pi.mp db' i).mul ((differentiableAt_pi.mp diff i).inv nz)
  have near : ∀ᶠ u in 𝓝 x, b (τ u) i ≠ 0 :=
    (differentiableAt_pi.mp diff i).continuousAt.eventually_ne nz
  have e : b' =ᶠ[𝓝 x] (fun u => c u • (b ∘ τ) u) := by
    filter_upwards [near,eq] with u hu eu
    have n : b (τ u) ≠ 0 := fun h => hu (by rw [h]; rfl)
    obtain ⟨a,_,h⟩ := Facts.exists_smul_of_projPt_eq eu.1 n eu.2
    have val : c u = a := by
      simp only [c,h,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_inv_cancel₀ hu,mul_one]
    rw [val]
    exact h
  have cn : c x ≠ 0 := by
    intro hc
    apply eq.self_of_nhds.1
    simpa only [hc,zero_smul] using e.self_of_nhds
  refine ⟨c x,fderiv ℂ c x,cn,e.self_of_nhds,?_⟩
  intro v
  rw [e.fderiv_eq,fderiv_fun_smul dc diff,fderiv_comp _ db dt]
  rfl
variable (C : Change b' b x y L)

def Change.lift : HomVec d →ₗ[ℂ] HomVec d where
  toFun v := Fin.cons (C.c * v 0 + C.dc (fun i => v i.succ))
    (C.c • L (fun i => v i.succ))
  map_add' u v := by
    have e : (fun i : Fin d => (u+v) i.succ) = (fun i => u i.succ) + (fun i => v i.succ) := rfl
    simp only [e,map_add]
    funext j
    cases j using Fin.cases <;> simp [mul_add] <;> ring
  map_smul' t v := by
    have e : (fun i : Fin d => (t • v) i.succ) = t • (fun i => v i.succ) := rfl
    simp only [e,map_smul]
    funext j
    cases j using Fin.cases <;> simp <;> ring

def Change.matrix : Sq d := LinearMap.toMatrix' C.lift

lemma Change.first (v : HomVec d) :
    (C.matrix *ᵥ v) 0 = C.c * v 0 + C.dc (fun i => v i.succ) := by
  rw [Change.matrix,LinearMap.toMatrix'_mulVec]
  simp only [Change.lift,LinearMap.coe_mk,AddHom.coe_mk,Fin.cons_zero]

lemma Change.rest (v : HomVec d) :
    (fun i : Fin d => (C.matrix *ᵥ v) i.succ) = C.c • L (fun i => v i.succ) := by
  rw [Change.matrix,LinearMap.toMatrix'_mulVec]
  funext i
  simp only [Change.lift,LinearMap.coe_mk,AddHom.coe_mk,Fin.cons_succ]

lemma Change.frame_matrix : frame b' x = frame b y * C.matrix := by
  have h (v : HomVec d) : frame b' x *ᵥ v = (frame b y * C.matrix) *ᵥ v := by
    rw [← mulVec_mulVec,frame_mul,frame_mul,C.first,C.rest,C.eq,C.der,map_smul,
      add_smul,smul_smul,mul_comm (v 0),mul_smul]
    abel
  exact Matrix.ext_of_mulVec_single fun _ => h _
end SmallHodge.Branch

-- BranchInvariant
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b b' : HChartSpace d → HomVec n} {h h' : HChartSpace d → HomVec m}
  {L : HChartSpace d →L[ℂ] HChartSpace d} {τ : HChartSpace d → HChartSpace d}
  {y : HChartSpace d}
open Matrix
variable (C : Change b' b x y L) (D : Change h' h x y L)
include D in
lemma Change.area_change (l : Fin (n+1)) (j k : Fin (m+1)) :
    area b' h' x l j k = D.c ^ 2 • (area b h y l j k ᵥ* C.matrix) := by
  have e (v : HomVec d) :
      area b' h' x l j k ⬝ᵥ v = (D.c ^ 2 • (area b h y l j k ᵥ* C.matrix)) ⬝ᵥ v := by
    rw [area_apply,smul_dotProduct,← dotProduct_mulVec,area_apply,C.rest,map_smul,
      C.eq,D.eq,D.der]
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  funext i
  simpa only [dotProduct_single_one] using e (Pi.single i 1)

lemma Change.jet_scale : jet b' h' x = (D.c ^ 2 * C.matrix.det) • jet b h y := by
  funext t
  obtain ⟨⟨a,j,k,opt⟩,rfl⟩ := (enc n d m).surjective t
  cases opt with
  | none =>
    change jet b' h' x (valSlot a j k) = _ * jet b h y (valSlot a j k)
    rw [jet_val,jet_val,C.frame_matrix,restrict_mul,Matrix.det_mul,D.eq]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  | some p =>
    obtain ⟨i,l⟩ := p
    change jet b' h' x (derSlot a j k i l) = _ * jet b h y (derSlot a j k i l)
    rw [jet_der,jet_der,C.frame_matrix,restrict_mul,C.area_change D,det_updateRow_smul,
      ← updateRow_mul,Matrix.det_mul,mul_comm _ C.matrix.det,mul_assoc]

theorem jet_invariant (db' : DifferentiableAt ℂ b' x) (db : DifferentiableAt ℂ b (τ x))
    (dh' : DifferentiableAt ℂ h' x) (dh : DifferentiableAt ℂ h (τ x))
    (dt : DifferentiableAt ℂ τ x) (nb : b (τ x) ≠ 0) (nh : h (τ x) ≠ 0)
    (eb : ∀ᶠ u in 𝓝 x, b' u ≠ 0 ∧ projPt (b' u) = projPt (b (τ u)))
    (eh : ∀ᶠ u in 𝓝 x, h' u ≠ 0 ∧ projPt (h' u) = projPt (h (τ u)))
    (inj : Function.Injective (frame b' x).mulVec) :
    projPt (jet b' h' x) = projPt (jet b h (τ x)) := by
  obtain ⟨C⟩ := change_exists db' db dt nb eb
  obtain ⟨D⟩ := change_exists dh' dh dt nh eh
  have nz := jet_ne inj eh.self_of_nhds.1
  have eq := C.jet_scale D
  rw [eq] at nz ⊢
  exact projPt_smul _ (fun e => nz (by rw [e,zero_smul]))
end SmallHodge.Branch

-- BranchRecover
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
open Matrix

def ratio (h : HChartSpace d → HomVec m) (j k : Fin (m+1)) (x : HChartSpace d) :=
  h x k / h x j

lemma ratio_eq {u v : HomVec m} (nu : u ≠ 0) (nv : v ≠ 0) (e : projPt u = projPt v)
    (j k : Fin (m+1)) : u k / u j = v k / v j := by
  obtain ⟨c,hc,rfl⟩ := Facts.exists_smul_of_projPt_eq nu nv e
  simp only [Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc]

lemma recover (inj : Function.Injective (frame b x).mulVec) (nh : h x ≠ 0) (ng : g x ≠ 0)
    (e : projPt (jet b h x) = projPt (jet b g x)) :
    projPt (h x) = projPt (g x) := by
  obtain ⟨a,ha⟩ := has_minor _ inj
  obtain ⟨j,nj⟩ := Function.ne_iff.mp ng
  have nz : g x j ≠ 0 := nj
  obtain ⟨c,nc,eq⟩ := Facts.exists_smul_of_projPt_eq (jet_ne inj nh) (jet_ne inj ng) e
  have rel (k : Fin (m+1)) : h x j * h x k = c * (g x j * g x k) := by
    have h := congrFun eq (valSlot a j k)
    rw [jet_val,Pi.smul_apply,smul_eq_mul,jet_val,mul_assoc,mul_assoc _ (g x j),
      mul_left_comm c] at h
    exact mul_left_cancel₀ ha h
  have n : h x j ≠ 0 := fun he => mul_ne_zero nc (mul_ne_zero nz nz)
    (by rw [← rel,he,zero_mul])
  have p : h x = (c * g x j / h x j) • g x := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff n,mul_comm (h x i),
      rel,mul_assoc]
  rw [p,projPt_smul _ (div_ne_zero (mul_ne_zero nc nz) n)]
variable {a : RowChoice n d} {l : Fin (n+1)} {j : Fin (m+1)}

def factor (b : HChartSpace d → HomVec n) (a : RowChoice n d) (l : Fin (n+1))
    (v : HChartSpace d) (i : Fin (d+1)) (y : HChartSpace d) :=
  fderiv ℂ b y v (a i) / b y l

theorem recover_derivative (ha : (restrict (frame b x) a).det ≠ 0)
    (nl : b x l ≠ 0) (nj : h x j ≠ 0) (k : Fin (m+1)) (v : HChartSpace d) :
    (fderiv ℂ h x v k * h x j - h x k * fderiv ℂ h x v j) / h x j ^ 2 =
      ∑ i, factor b a l v i x *
        ratio (jet b h) (valSlot a j j) (derSlot a j k i l) x := by
  let M := restrict (frame b x) a
  let u : HomVec d := Fin.cons 0 v
  have f (i) : (M *ᵥ u) i = fderiv ℂ b x v (a i) := by
    change (frame b x *ᵥ u) (a i) = _
    rw [frame_mul,show u 0 = 0 by simp [u],zero_smul,zero_add,
      show (fun i : Fin d => u i.succ) = v from funext (Fin.cons_succ _ _)]
  have harea : area b h x l j k ⬝ᵥ u =
      b x l * (h x j * fderiv ℂ h x v k - h x k * fderiv ℂ h x v j) := by
    rw [area_apply,show (fun i : Fin d => u i.succ) = v from funext (Fin.cons_succ _ _)]
  simp only [factor,ratio,jet_val,jet_der,div_mul_div_comm]
  rw [← Finset.sum_div]
  have eq := row_formula M ha (area b h x l j k) u
  simp only [f,harea,M] at eq
  rw [eq]
  field_simp
end SmallHodge.Branch

-- BranchSequence
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
open Matrix

def size (n d : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | r+1, m => size n d r (width n d m)

def iter (b : HChartSpace d → HomVec n) : (r : ℕ) → {m : ℕ} →
    (HChartSpace d → HomVec m) → (HChartSpace d → HomVec (size n d r m))
  | 0, _, h => h
  | r+1, _, h => iter b r (jet b h)

def Same (b : HChartSpace d → HomVec n) (r : ℕ) (h g : HChartSpace d → HomVec m)
    (x : HChartSpace d) : Prop :=
  projPt (iter b r h x) = projPt (iter b r g x)

lemma iter_diff (op : IsOpen U) (db : DifferentiableOn ℂ b U)
    (dh : DifferentiableOn ℂ h U) (r : ℕ) : DifferentiableOn ℂ (iter b r h) U := by
  induction r generalizing m with
  | zero => exact dh
  | succ r ih => exact ih (jet_diff op db dh)

lemma iter_ne (inj : Function.Injective (frame b x).mulVec) (nh : h x ≠ 0)
    (r : ℕ) : iter b r h x ≠ 0 := by
  induction r generalizing m with
  | zero => exact nh
  | succ r ih => exact ih (jet_ne inj nh)

lemma previous (inj : Function.Injective (frame b x).mulVec) (nh : h x ≠ 0) (ng : g x ≠ 0)
    (e : Same b (r+1) h g x) : Same b r h g x := by
  induction r generalizing m with
  | zero => exact recover inj nh ng e
  | succ r ih => exact ih (jet_ne inj nh) (jet_ne inj ng) e

lemma prior (inj : Function.Injective (frame b x).mulVec) (nh : h x ≠ 0) (ng : g x ≠ 0)
    (le : s ≤ r) (e : Same b r h g x) : Same b s h g x := by
  induction le with
  | refl => exact e
  | step le ih => exact ih (previous inj nh ng e)

lemma original (inj : Function.Injective (frame b x).mulVec) (nh : h x ≠ 0) (ng : g x ≠ 0)
    (e : Same b r h g x) : projPt (h x) = projPt (g x) :=
  prior inj nh ng (Nat.zero_le _) e
end SmallHodge.Branch

-- BranchAlong
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
variable {v : HChartSpace d} {t : ℂ}

def along (x v : HChartSpace d) (t : ℂ) := x + t • v

@[simp] lemma along_zero (x v : HChartSpace d) : along x v 0 = x := by simp [along]

lemma d_along (x v : HChartSpace d) (t : ℂ) : HasDerivAt (along x v) v t := by
  simpa only [along,id_eq,one_smul] using! ((hasDerivAt_id t).smul_const v).const_add x

lemma along_lim (x v : HChartSpace d) : Tendsto (along x v) (𝓝 0) (𝓝 x) := by
  simpa only [along_zero] using (d_along x v 0).continuousAt.tendsto

def part (h : HChartSpace d → HomVec m) (x v : HChartSpace d) (i : Fin (m+1)) (t : ℂ) :=
  h (along x v t) i

def read (h : HChartSpace d → HomVec m) (x v : HChartSpace d)
    (j k : Fin (m+1)) (t : ℂ) := ratio h j k (along x v t)

def multiplier (b : HChartSpace d → HomVec n) (x v : HChartSpace d)
    (a : RowChoice n d) (l : Fin (n+1)) (i : Fin (d+1)) (t : ℂ) :=
  deriv (part b x v (a i)) t / part b x v l t

lemma part_deriv (dh : DifferentiableAt ℂ h (along x v t)) (i : Fin (m+1)) :
    HasDerivAt (part h x v i) (fderiv ℂ h (along x v t) v i) t :=
  hasDerivAt_pi.mp (dh.hasFDerivAt.comp_hasDerivAt t (d_along x v t)) i

lemma part_analytic (op : IsOpen U) (dh : DifferentiableOn ℂ h U) (hx : x ∈ U)
    (v : HChartSpace d) (i : Fin (m+1)) : AnalyticAt ℂ (part h x v i) 0 := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(along_lim x v).eventually (op.eventually_mem hx)] with t ht
  exact (part_deriv (dh.differentiableAt (op.mem_nhds ht)) i).differentiableAt

lemma read_analytic (op : IsOpen U) (dh : DifferentiableOn ℂ h U) (hx : x ∈ U)
    (v : HChartSpace d) {j} (nj : h x j ≠ 0) (k) : AnalyticAt ℂ (read h x v j k) 0 :=
  (part_analytic op dh hx v k).div (part_analytic op dh hx v j) (by simpa [part])

lemma multiplier_analytic (op : IsOpen U) (db : DifferentiableOn ℂ b U) (hx : x ∈ U)
    (v : HChartSpace d) (a : RowChoice n d) {l} (nl : b x l ≠ 0) (i) :
    AnalyticAt ℂ (multiplier b x v a l i) 0 :=
  (part_analytic op db hx v (a i)).deriv.div (part_analytic op db hx v l) (by simpa [part])

lemma read_deriv (db : DifferentiableAt ℂ b (along x v t))
    (dh : DifferentiableAt ℂ h (along x v t)) {a}
    (ha : (restrict (frame b (along x v t)) a).det ≠ 0)
    {l} (nl : b (along x v t) l ≠ 0) {j} (nj : h (along x v t) j ≠ 0) (k) :
    HasDerivAt (read h x v j k)
      (∑ i, multiplier b x v a l i t *
        read (jet b h) x v (valSlot a j j) (derSlot a j k i l) t) t := by
  have der := (part_deriv dh k).fun_div (part_deriv dh j) nj
  rw [show part h x v j t = h (along x v t) j from rfl,
    show part h x v k t = h (along x v t) k from rfl,recover_derivative ha nl nj] at der
  have e (i) : factor b a l v i (along x v t) = multiplier b x v a l i t := by
    rw [multiplier,(part_deriv db (a i)).deriv]
    rfl
  simp_rw [e] at der
  exact der
end SmallHodge.Branch

-- BranchEquation
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
variable {v : HChartSpace d} {a : RowChoice n d} {l : Fin (n+1)} {j : Fin (m+1)}

def delta (h g : HChartSpace d → HomVec m) (x v : HChartSpace d)
    (j k : Fin (m+1)) := read h x v j k - read g x v j k

lemma delta_equation (op : IsOpen U) (db : DifferentiableOn ℂ b U)
    (dh : DifferentiableOn ℂ h U) (dg : DifferentiableOn ℂ g U)
    (hx : x ∈ U) (ha : (restrict (frame b x) a).det ≠ 0)
    (nl : b x l ≠ 0) (nh : h x j ≠ 0) (ng : g x j ≠ 0) (k : Fin (m+1)) (v) :
    deriv (delta h g x v j k) =ᶠ[𝓝 0]
      ∑ i, multiplier b x v a l i *
        delta (jet b h) (jet b g) x v (valSlot a j j) (derSlot a j k i l) := by
  have df := det_diff (fun y => restrict (frame b y) a) (v := x)
    (fun i j => frame_diff op db hx (a i) j)
  have lim := along_lim x v
  have us := op.mem_nhds hx
  filter_upwards [lim.eventually (op.eventually_mem hx),
    lim.eventually (df.continuousAt.eventually_ne ha),
    lim.eventually ((differentiableAt_pi.mp (db.differentiableAt us) l).continuousAt.eventually_ne nl),
    lim.eventually ((differentiableAt_pi.mp (dh.differentiableAt us) j).continuousAt.eventually_ne nh),
    lim.eventually ((differentiableAt_pi.mp (dg.differentiableAt us) j).continuousAt.eventually_ne ng)]
    with t ht n₁ n₂ n₃ n₄
  have htu := op.mem_nhds ht
  have r := read_deriv (db.differentiableAt htu) (dh.differentiableAt htu) n₁ n₂ n₃ k
  have s := read_deriv (db.differentiableAt htu) (dg.differentiableAt htu) n₁ n₂ n₄ k
  rw [delta,(r.sub s).deriv,Finset.sum_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm

lemma order_sum {I : Type} (u : Finset I) (f : I → ℂ → ℂ) (r : ℕ)
    (h : ∀ i, r ≤ analyticOrderAt (f i) 0) :
    r ≤ analyticOrderAt (∑ i ∈ u, f i) 0 := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,analyticOrderAt_eq_top.mpr (by simp)]
    exact le_top
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (le_min (h i) ih).trans le_analyticOrderAt_add
end SmallHodge.Branch

-- BranchOrder
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
variable {j : Fin (m+1)}

lemma contact (op : IsOpen U) (db : DifferentiableOn ℂ b U)
    (hx : x ∈ U) (nb : b x ≠ 0) (inj : Function.Injective (frame b x).mulVec)
    (dh : DifferentiableOn ℂ h U) (dg : DifferentiableOn ℂ g U)
    (e : Same b r h g x) (nh : h x j ≠ 0) (ng : g x j ≠ 0)
    (v : HChartSpace d) (k : Fin (m+1)) :
    (r+1 : ℕ) ≤ analyticOrderAt (delta h g x v j k) 0 := by
  have nz : h x ≠ 0 := fun he => nh (by rw [he]; rfl)
  have mz : g x ≠ 0 := fun he => ng (by rw [he]; rfl)
  have z : delta h g x v j k 0 = 0 := by
    simp only [delta,Pi.sub_apply,read,along_zero,ratio,sub_eq_zero]
    exact ratio_eq nz mz (original inj nz mz e) _ _
  have ad : AnalyticAt ℂ (delta h g x v j k) 0 :=
    (read_analytic op dh hx v nh k).sub (read_analytic op dg hx v ng k)
  clear nz mz
  induction r generalizing m with
  | zero =>
    rw [Nat.cast_one]
    exact Order.one_le_iff_ne_zero.mpr (ad.analyticOrderAt_ne_zero.mpr z)
  | succ r ih =>
    obtain ⟨a,ha⟩ := has_minor _ inj
    obtain ⟨l,hl⟩ := Function.ne_iff.mp nb
    have nl : b x l ≠ 0 := hl
    have dH := jet_diff op db dh
    have dG := jet_diff op db dg
    let J := valSlot a j j
    have nH : jet b h x J ≠ 0 := by
      rw [show J = valSlot a j j from rfl,jet_val]
      exact mul_ne_zero (mul_ne_zero ha nh) nh
    have nG : jet b g x J ≠ 0 := by
      rw [show J = valSlot a j j from rfl,jet_val]
      exact mul_ne_zero (mul_ne_zero ha ng) ng
    rw [Nat.cast_add_one]
    apply (analyticOrderAt_deriv_ge_iff ad z).mp
    rw [analyticOrderAt_congr (delta_equation op db dh dg hx ha nl nh ng k v)]
    apply order_sum
    intro i
    let K := derSlot a j k i l
    have hD : AnalyticAt ℂ (delta (jet b h) (jet b g) x v J K) 0 :=
      (read_analytic op dH hx v nH K).sub (read_analytic op dG hx v nG K)
    have zero : delta (jet b h) (jet b g) x v J K 0 = 0 := by
      have nz := jet_ne inj (show h x ≠ 0 from fun h => nh (by rw [h]; rfl))
      have mz := jet_ne inj (show g x ≠ 0 from fun h => ng (by rw [h]; rfl))
      simp only [delta,Pi.sub_apply,read,along_zero,ratio,sub_eq_zero]
      exact ratio_eq nz mz (original inj nz mz (r := r) e) _ _
    rw [analyticOrderAt_mul (multiplier_analytic op db hx v a nl i) hD]
    exact le_add_left (ih dH dG e nH nG K zero hD)
end SmallHodge.Branch

-- BranchGerm
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
open Metric

lemma along_cancel (op : IsOpen U) (db : DifferentiableOn ℂ b U)
    (hx : x ∈ U) (nb : b x ≠ 0) (inj : Function.Injective (frame b x).mulVec)
    (dh : DifferentiableOn ℂ h U) (dg : DifferentiableOn ℂ g U)
    (all : ∀ r, Same b r h g x) {j : Fin (m+1)} (nh : h x j ≠ 0) (ng : g x j ≠ 0)
    (v : HChartSpace d) (k : Fin (m+1)) :
    ∀ᶠ t in 𝓝 0, delta h g x v j k t = 0 := by
  apply analyticOrderAt_eq_top.mp
  apply top_unique
  apply ENat.forall_natCast_le_iff_le.mp
  intro r _
  exact (Nat.cast_le.mpr (Nat.le_succ r)).trans (contact op db hx nb inj dh dg (all r) nh ng v k)

lemma along_disk (op : IsOpen U) (dh : DifferentiableOn ℂ h U)
    (x v : HChartSpace d) (into : ∀ t ∈ ball (0 : ℂ) 2, along x v t ∈ U)
    (j k : Fin (m+1)) (nz : ∀ t ∈ ball (0 : ℂ) 2, h (along x v t) j ≠ 0) :
    AnalyticOnNhd ℂ (read h x v j k) (ball 0 2) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro t ht
  have hd := dh.differentiableAt (op.mem_nhds (into _ ht))
  exact ((part_deriv hd k).fun_div (part_deriv hd j) (nz t ht)).differentiableAt.differentiableWithinAt

lemma proportional {u v : HomVec m} {j : Fin (m+1)} (nu : u j ≠ 0) (nv : v j ≠ 0)
    (e : ∀ k, u k / u j = v k / v j) : projPt u = projPt v := by
  have h : u = (u j / v j) • v := by
    funext k
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff nv,mul_comm (u j)]
    exact (div_eq_div_iff nu nv).mp (e k)
  rw [h,projPt_smul _ (div_ne_zero nu nv)]

theorem germ (op : IsOpen U) (db : DifferentiableOn ℂ b U)
    (hx : x ∈ U) (nb : b x ≠ 0) (inj : Function.Injective (frame b x).mulVec)
    (dh : DifferentiableOn ℂ h U) (dg : DifferentiableOn ℂ g U)
    (nh : h x ≠ 0) (ng : g x ≠ 0) (all : ∀ r, Same b r h g x) :
    (fun y => projPt (h y)) =ᶠ[𝓝 x] fun y => projPt (g y) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ng
  have nz : g x j ≠ 0 := hj
  have nj := (affinePart_eq nh ng (original inj nh ng (all 0)) nz).1
  have near : ∀ᶠ y in 𝓝 x, y ∈ U ∧ h y j ≠ 0 ∧ g y j ≠ 0 := by
    have us := op.mem_nhds hx
    exact (op.eventually_mem hx).and
      (((differentiableAt_pi.mp (dh.differentiableAt us) j).continuousAt.eventually_ne nj).and
       ((differentiableAt_pi.mp (dg.differentiableAt us) j).continuousAt.eventually_ne nz))
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [ball_mem_nhds x (half_pos pos)] with y hy
  let v := y-x
  have lv : ‖v‖ < ε/2 := by simpa only [v,← dist_eq_norm] using mem_ball.mp hy
  have good (t) (ht : t ∈ ball (0 : ℂ) 2) :
      along x v t ∈ U ∧ h (along x v t) j ≠ 0 ∧ g (along x v t) j ≠ 0 := by
    apply sub
    have nt : ‖t‖ < 2 := by simpa using mem_ball.mp ht
    rw [mem_ball,along,dist_eq_norm,add_sub_cancel_left,norm_smul]
    linarith [mul_le_mul_of_nonneg_right nt.le (norm_nonneg v)]
  obtain ⟨_,h₁,h₂⟩ := show y ∈ U ∧ h y j ≠ 0 ∧ g y j ≠ 0 from
    sub (ball_subset_ball (half_le_self pos.le) hy)
  apply proportional h₁ h₂
  intro k
  have H := along_disk op dh x v (fun t ht => (good t ht).1) j k
    (fun t ht => (good t ht).2.1)
  have G := along_disk op dg x v (fun t ht => (good t ht).1) j k
    (fun t ht => (good t ht).2.2)
  have e := (H.sub G).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 2).isPreconnected (mem_ball_self (by norm_num))
    (along_cancel op db hx nb inj dh dg all nj nz v k)
  have eq := e (show (1 : ℂ) ∈ ball 0 2 by simp [mem_ball])
  simpa only [Pi.sub_apply,Pi.zero_apply,read,ratio,along,one_smul,v,
    add_sub_cancel,sub_eq_zero] using eq
end SmallHodge.Branch

-- BranchChoice
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}

lemma finite_germ {I : Type} {f : HChartSpace d → HSpace m} {F : I → HChartSpace d → HSpace m}
    (s : Finset I) (op : IsOpen U) (ne : U.Nonempty) (c : ContinuousOn f U)
    (cs : ∀ i ∈ s, ContinuousOn (F i) U)
    (hit : ∀ x ∈ U, ∃ i ∈ s, f x = F i x) :
    ∃ i ∈ s, ∃ y ∈ U, f =ᶠ[𝓝 y] F i := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x,hx⟩ := ne
    obtain ⟨i,hi,_⟩ := hit x hx
    exact (Finset.notMem_empty i hi).elim
  | @insert i s out ih =>
    by_cases same : EqOn f (F i) U
    · obtain ⟨x,hx⟩ := ne
      exact ⟨i,Finset.mem_insert_self _ _,x,hx,(op.eventually_mem hx).mono (fun _ h => same h)⟩
    let V := {y ∈ U | f y ≠ F i y}
    have vo : IsOpen V := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hu := op.mem_nhds hy.1
      exact inter_mem hu (((c.continuousAt hu).sub
        ((cs i (Finset.mem_insert_self _ _)).continuousAt hu)).eventually_ne
          (sub_ne_zero.mpr hy.2) |>.mono fun z hz => sub_ne_zero.mp hz)
    have vn : V.Nonempty := by
      by_contra bad
      exact same (fun y hy => not_not.mp fun h => bad ⟨y,hy,h⟩)
    have sub : V ⊆ U := fun _ h => h.1
    have small : ∀ y ∈ V, ∃ j ∈ s, f y = F j y := by
      intro y hy
      obtain ⟨j,hj,e⟩ := hit y hy.1
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (fun h => hy.2 (h ▸ e)),e⟩
    obtain ⟨j,hj,y,hy,e⟩ := ih vo vn (c.mono sub)
      (fun j hj => (cs _ (Finset.mem_insert_of_mem hj)).mono sub) small
    exact ⟨j,Finset.mem_insert_of_mem hj,y,sub hy,e⟩

lemma projective_identity (op : IsOpen U) (cv : Convex ℝ U)
    (dh : DifferentiableOn ℂ h U) (dg : DifferentiableOn ℂ g U)
    (nh : ∀ y ∈ U, h y ≠ 0) (ng : ∀ y ∈ U, g y ≠ 0)
    (hx : x ∈ U) (eq : (fun y => projPt (h y)) =ᶠ[𝓝 x] fun y => projPt (g y)) :
    ∀ y ∈ U, projPt (h y) = projPt (g y) := by
  intro y hy
  apply (diagonal (nh _ hy) (ng _ hy)).mpr
  intro i j
  let f (u) := h u i * g u j - h u j * g u i
  have df : DifferentiableOn ℂ f U :=
    ((differentiableOn_pi.mp dh i).mul (differentiableOn_pi.mp dg j)).sub
      ((differentiableOn_pi.mp dh j).mul (differentiableOn_pi.mp dg i))
  have zero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [op.eventually_mem hx,eq] with u hu e
    exact sub_eq_zero.mpr ((diagonal (nh u hu) (ng u hu)).mp e i j)
  exact sub_eq_zero.mp (line_identity op cv df hx zero hy)

lemma proj_cont (dg : DifferentiableOn ℂ g U) (ng : nonzero g U) :
    ContinuousOn (fun y => projPt (g y)) U :=
  fun y hy => (proj_smooth (ng _ hy)).continuousAt.comp_continuousWithinAt (dg.continuousOn y hy)

lemma single_choice {I : Type} [Fintype I] {H : I → HChartSpace d → HomVec m}
    (op : IsOpen U) (hx : x ∈ U) (dg : DifferentiableOn ℂ g U) (ng : nonzero g U)
    (dh : ∀ i, DifferentiableOn ℂ (H i) U) (nh : ∀ i, nonzero (H i) U)
    (hit : ∀ y ∈ U, ∃ i, projPt (g y) = projPt (H i y)) :
    ∃ i, (fun y => projPt (g y)) =ᶠ[𝓝 x] fun y => projPt (H i y) := by
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  obtain ⟨i,_,z,hz,e⟩ := finite_germ (F := fun i y => projPt (H i y))
    Finset.univ Metric.isOpen_ball ⟨x,Metric.mem_ball_self pos⟩ ((proj_cont dg ng).mono sub)
    (fun i _ => (proj_cont (dh i) (nh i)).mono sub)
    (fun y hy => by simpa using hit y (sub hy))
  have eq := projective_identity Metric.isOpen_ball (convex_ball x r)
    (dg.mono sub) ((dh i).mono sub) (fun _ h => ng _ (sub h)) (fun _ h => nh i _ (sub h)) hz e
  exact ⟨i,(Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self pos)).mono eq⟩
end SmallHodge.Branch

-- BranchTransport
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
variable {P Q : LiftChart Y d} {τ : HChartSpace d → HChartSpace d}

lemma iter_agree (dh : DifferentiableOn ℂ h P.U) (dg : DifferentiableOn ℂ g Q.U)
    (nh : nonzero h P.U) (ng : nonzero g Q.U)
    (loc : ∀ᶠ y in 𝓝 x, y ∈ P.U ∧ τ y ∈ Q.U ∧
      DifferentiableAt ℂ τ y ∧ projPt (P.g y) = projPt (Q.g (τ y)))
    (eq : ∀ᶠ y in 𝓝 x, projPt (h y) = projPt (g (τ y))) (r : ℕ) :
    ∀ᶠ y in 𝓝 x, projPt (iter P.g r h y) = projPt (iter Q.g r g (τ y)) := by
  induction r generalizing m with
  | zero => exact eq
  | succ r ih =>
    apply ih (jet_diff P.lift.1 P.lift.2.1 dh) (jet_diff Q.lift.1 Q.lift.2.1 dg)
      (fun _ hu => jet_ne (frame_inj P hu) (nh _ hu))
      (fun _ hu => jet_ne (frame_inj Q hu) (ng _ hu))
    filter_upwards [loc.eventually_nhds,eq.eventually_nhds] with y a e
    obtain ⟨hy,ht,dt,_⟩ := a.self_of_nhds
    exact jet_invariant (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hy))
      (Q.lift.2.1.differentiableAt (Q.lift.1.mem_nhds ht))
      (dh.differentiableAt (P.lift.1.mem_nhds hy)) (dg.differentiableAt (Q.lift.1.mem_nhds ht))
      dt (Q.lift.2.2 _ ht).1 (ng _ ht)
      (a.mono fun u h => ⟨(P.lift.2.2 _ h.1).1,h.2.2.2⟩)
      ((a.and e).mono fun u h => ⟨nh _ h.1.1,h.2⟩) (frame_inj P hy)

lemma iter_same (dh : DifferentiableOn ℂ h P.U) (dg : DifferentiableOn ℂ g P.U)
    (nh : nonzero h P.U) (ng : nonzero g P.U) (hx : x ∈ P.U)
    (eq : ∀ᶠ y in 𝓝 x, projPt (h y) = projPt (g y)) (r : ℕ) :
    ∀ᶠ y in 𝓝 x, Same P.g r h g y :=
  iter_agree (P := P) (Q := P) (τ := id) dh dg nh ng
    ((P.lift.1.eventually_mem hx).mono fun _ h =>
      ⟨h,h,differentiableAt_id,rfl⟩) eq r

def turn (P Q : LiftChart Y d) (u : HChartSpace d) := Q.h (projPt (P.g u))

lemma overlap (P Q : LiftChart Y d) (hx : x ∈ P.U) (hv : projPt (P.g x) ∈ Q.V) :
    ∀ᶠ y in 𝓝 x, y ∈ P.U ∧ turn P Q y ∈ Q.U ∧
      DifferentiableAt ℂ (turn P Q) y ∧ projPt (P.g y) = projPt (Q.g (turn P Q y)) := by
  have c := (lift_c1 P.lift hx).continuousAt
  filter_upwards [P.lift.1.eventually_mem hx,c.eventually (Q.op.eventually_mem hv)] with y hy yv
  obtain ⟨u,e⟩ := Q.coordinate (x := projPt (P.g y)) ⟨(P.lift.2.2 y hy).2,yv⟩
  exact ⟨hy,u,Q.transition P.lift hy yv,e.symm⟩
end SmallHodge.Branch

-- BranchAtlas
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {R : HSpace n → Set (HSpace m)}

structure Chart (Y : Set (HSpace n)) (d : ℕ) (R : HSpace n → Set (HSpace m)) where
  P : LiftChart Y d
  c : ℕ
  h : Fin c → HChartSpace d → HomVec m
  diff : ∀ i, DifferentiableOn ℂ (h i) P.U
  nz : ∀ i, nonzero (h i) P.U
  image : ∀ u ∈ P.U, R (projPt (P.g u)) = range (fun i => projPt (h i u))

def Atlas (Y : Set (HSpace n)) (d : ℕ) (R : HSpace n → Set (HSpace m)) : Prop :=
  ∀ y ∈ Y, ∃ C : Chart Y d R, y ∈ C.P.V
variable (C D : Chart Y d R)

lemma Chart.member (i : Fin C.c) (hx : x ∈ C.P.U) :
    projPt (C.h i x) ∈ R (projPt (C.P.g x)) := by
  rw [C.image _ hx]
  exact ⟨i,rfl⟩

lemma Chart.corresponds (i : Fin C.c) (hx : x ∈ C.P.U) (mem : projPt (C.P.g x) ∈ D.P.V) :
    ∃ j : Fin D.c, ∀ᶠ y in 𝓝 x, projPt (C.h i y) = projPt (D.h j (turn C.P D.P y)) := by
  have ev := overlap C.P D.P hx mem
  obtain ⟨V,hv,op,xv⟩ := mem_nhds_iff.mp ev
  have sub : V ⊆ C.P.U := fun _ h => (hv h).1
  have into : MapsTo (turn C.P D.P) V D.P.U := fun _ h => (hv h).2.1
  have tr : DifferentiableOn ℂ (turn C.P D.P) V :=
    fun _ h => (hv h).2.2.1.differentiableWithinAt
  apply single_choice (H := fun j => D.h j ∘ turn C.P D.P) op xv ((C.diff i).mono sub)
    (fun _ h => C.nz _ _ (sub h)) (fun j => (D.diff j).comp tr into)
    (fun j _ h => D.nz _ _ (into h))
  intro y hy
  have e := C.member i (sub hy)
  rw [(hv hy).2.2.2,D.image _ (into hy)] at e
  obtain ⟨j,hj⟩ := e
  exact ⟨j,hj.symm⟩

lemma Chart.match_all (i : Fin C.c) (hx : x ∈ C.P.U) (mem : projPt (C.P.g x) ∈ D.P.V) :
    ∃ j : Fin D.c, ∀ r, projPt (iter C.P.g r (C.h i) x) =
      projPt (iter D.P.g r (D.h j) (turn C.P D.P x)) := by
  obtain ⟨j,h⟩ := C.corresponds D i hx mem
  exact ⟨j,fun r => (iter_agree (C.diff i) (D.diff j) (C.nz i) (D.nz j)
    (overlap C.P D.P hx mem) h r).self_of_nhds⟩

def Chart.branch (r : ℕ) (i : Fin C.c) : HChartSpace d → HomVec (size n d r m) :=
  iter C.P.g r (C.h i)

lemma Chart.der (r) (i) : DifferentiableOn ℂ (C.branch r i) C.P.U :=
  iter_diff C.P.lift.1 C.P.lift.2.1 (C.diff i) _

lemma Chart.ne (r) (i) : nonzero (C.branch r i) C.P.U :=
  fun _ hu => iter_ne (frame_inj C.P hu) (C.nz i _ hu) _

lemma Chart.cont (r) (i) : ContinuousOn (fun u => projPt (C.branch r i u)) C.P.U :=
  proj_cont (C.der r i) (C.ne r i)
end SmallHodge.Branch

-- BranchSeparate
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {R : HSpace n → Set (HSpace m)}
variable (C : Chart Y d R)

def Chart.agree (i j : Fin C.c) (x : HChartSpace d) : Prop :=
  ∀ᶠ y in 𝓝 x, projPt (C.h i y) = projPt (C.h j y)

def Chart.sorted (r : ℕ) (x : HChartSpace d) : Prop :=
  ∀ i j, Same C.P.g r (C.h i) (C.h j) x → C.agree i j x

lemma Chart.sorted_mono (hx : x ∈ C.P.U) (le : r ≤ s) (hr : C.sorted r x) : C.sorted s x :=
  fun i j e => hr i j (prior (frame_inj _ hx) (C.nz i _ hx) (C.nz j _ hx) le e)

lemma Chart.pair (hx : x ∈ C.P.U) (i j : Fin C.c) :
    ∃ r, ∀ᶠ y in 𝓝 x, Same C.P.g r (C.h i) (C.h j) y → C.agree i j y := by
  by_cases e : ∀ r, Same C.P.g r (C.h i) (C.h j) x
  · have a := germ C.P.lift.1 C.P.lift.2.1 hx (C.P.lift.2.2 _ hx).1
      (frame_inj _ hx) (C.diff i) (C.diff j) (C.nz i _ hx) (C.nz j _ hx) e
    exact ⟨0,a.eventually_nhds.mono fun _ h _ => h⟩
  obtain ⟨r,ne⟩ := not_forall.mp e
  have us := C.P.lift.1.mem_nhds hx
  have ci := (C.cont r i).continuousAt us
  have cj := (C.cont r j).continuousAt us
  have nz : projPt (C.branch r i x) - projPt (C.branch r j x) ≠ 0 := sub_ne_zero.mpr ne
  refine ⟨r,?_⟩
  filter_upwards [(ci.sub cj).eventually_ne nz] with y hy h
  exact (sub_ne_zero.mp hy h).elim

lemma Chart.local_sorted (hx : x ∈ C.P.U) : ∃ r, ∀ᶠ y in 𝓝 x, C.sorted r y := by
  choose level near using C.pair hx
  let L := fun ij : Fin C.c × Fin C.c => level ij.1 ij.2
  refine ⟨Finset.univ.sup L,?_⟩
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  filter_upwards [near i j,C.P.lift.1.eventually_mem hx] with y hy yu h
  exact hy (prior (frame_inj C.P yu) (C.nz i _ yu) (C.nz j _ yu)
    (Finset.le_sup (f := L) (Finset.mem_univ (i,j))) h)

lemma Chart.sorted_near (hx : x ∈ C.P.U) (sorted : C.sorted r x)
    (i j : Fin C.c) (e : projPt (C.branch r i x) = projPt (C.branch r j x)) :
    ∀ᶠ y in 𝓝 x, projPt (C.branch r i y) = projPt (C.branch r j y) :=
  iter_same (P := C.P) (C.diff i) (C.diff j) (C.nz i) (C.nz j) hx (sorted i j e) r
end SmallHodge.Branch

-- BranchWindows
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {R : HSpace n → Set (HSpace m)}
open Metric

structure Window (Y : Set (HSpace n)) (d : ℕ) (R : HSpace n → Set (HSpace m)) where
  C : Chart Y d R
  x : HChartSpace d
  rad : ℝ
  pos : 0 < rad
  sub : closedBall x rad ⊆ C.P.U
  level : ℕ
  sorted : ∀ u ∈ closedBall x rad, C.sorted level u
  V : Set (HSpace n)
  op : IsOpen V
  eq : (fun u => projPt (C.P.g u)) '' ball x rad = Y ∩ V

lemma window (A : Atlas Y d R) (y : ↥Y) : ∃ W : Window Y d R, y.val ∈ W.V := by
  obtain ⟨C,hc⟩ := A _ y.property
  obtain ⟨hx,eq⟩ := C.P.coordinate ⟨y.property,hc⟩
  obtain ⟨r,good⟩ := C.local_sorted hx
  obtain ⟨b,pos,h⟩ := nhds_basis_closedBall.mem_iff.mp
    ((C.P.lift.1.eventually_mem hx).and good)
  have sub : closedBall (C.P.h y.val) b ⊆ C.P.U := fun _ hu => (h hu).1
  obtain ⟨V,op,v⟩ := C.P.relative_open isOpen_ball (ball_subset_closedBall.trans sub)
  have yn : y.val ∈ Y ∩ V := by rw [← v]; exact ⟨_,mem_ball_self pos,eq⟩
  exact ⟨⟨C,_,b,pos,sub,r,fun _ hu => (h hu).2,V,op,v⟩,yn.2⟩

structure Windows (Y : Set (HSpace n)) (d : ℕ) (R : HSpace n → Set (HSpace m)) where
  J : Type
  fin : Fintype J
  W : J → Window Y d R
  cover : ∀ y ∈ Y, ∃ i, y ∈ (W i).V

lemma windows (A : Atlas Y d R) (cp : IsCompact Y) : Nonempty (Windows Y d R) := by
  choose W hw using window A
  obtain ⟨s,cov⟩ := cp.elim_finite_subcover (fun x => (W x).V) (fun x => (W x).op)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hw _⟩)
  refine ⟨↥s,inferInstance,fun i => W i.val,?_⟩
  intro x hx
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (cov hx)
  exact ⟨⟨i,hi⟩,mem⟩
variable (w : Windows Y d R)

def Windows.level : ℕ :=
  let _ := w.fin
  Finset.univ.sup (fun i => (w.W i).level)

lemma Windows.sorted (i : w.J) {u} (hu : u ∈ closedBall (w.W i).x (w.W i).rad) :
    (w.W i).C.sorted w.level u := by
  let _ := w.fin
  exact (w.W i).C.sorted_mono ((w.W i).sub hu)
    (Finset.le_sup (f := fun j => (w.W j).level) (Finset.mem_univ i)) ((w.W i).sorted u hu)

lemma Windows.exists_at {y} (hy : y ∈ Y) :
    ∃ (i : w.J) (u : HChartSpace d), u ∈ closedBall (w.W i).x (w.W i).rad ∧
      projPt ((w.W i).C.P.g u) = y := by
  obtain ⟨i,mem⟩ := w.cover y hy
  obtain ⟨u,hu,e⟩ := (w.W i).eq.symm.subset (show y ∈ Y ∩ (w.W i).V from ⟨hy,mem⟩)
  exact ⟨i,u,ball_subset_closedBall hu,e⟩
end SmallHodge.Branch

-- BranchGraph
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {R : HSpace n → Set (HSpace m)}
variable (r : ℕ) (a : SegreIndex m (size n d r m) k) (e : SegreIndex n k s)

def ground (e : SegreIndex n k s) := traceMatrix (pairIndex e)
def branchValue (a : SegreIndex m d k) (e : SegreIndex n k s) :=
  (traceMatrix (pairIndex a)).comp (traceMatrix e)
def label (a : SegreIndex m d k) (e : SegreIndex n k s) :=
  (traceMatrix a).comp (traceMatrix e)

lemma tensor_read (e : SegreIndex n k s) {x : HomVec n} {y : HomVec k}
    (nx : x ≠ 0) (ny : y ≠ 0) :
    ground e (projPt (tensor e x y)) = projPt x ∧
    traceMatrix e (projPt (tensor e x y)) = projPt y := by
  refine ⟨trace_point (pairIndex e) y x _ ny ?_,trace_point e x y _ nx (tensor_apply e x y)⟩
  intro i j
  exact (tensor_apply e x y j i).trans (mul_comm _ _)

lemma tensor_diff (e : SegreIndex n k s) {f : HChartSpace d → HomVec n}
    {g : HChartSpace d → HomVec k} (df : DifferentiableOn ℂ f U) (dg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fun u => tensor e (f u) (g u)) U := by
  exact differentiableOn_pi.mpr fun i =>
    (differentiableOn_pi.mp df (e.symm i).1).mul (differentiableOn_pi.mp dg (e.symm i).2)
variable (C : Chart Y d R)

def point (i : Fin C.c) (u : HChartSpace d) : HomVec s :=
  tensor e (C.P.g u) (tensor a (C.h i u) (C.branch r i u))

def graph (Y : Set (HSpace n)) (d : ℕ) (R : HSpace n → Set (HSpace m)) (r : ℕ)
    (a : SegreIndex m (size n d r m) k) (e : SegreIndex n k s) : Set (HSpace s) :=
  {p | ∃ (C : Chart Y d R) (i : Fin C.c) (u : HChartSpace d),
    u ∈ C.P.U ∧ projPt (point r a e C i u) = p}

lemma point_hol (i : Fin C.c) :
    HolLiftInto (graph Y d R r a e) C.P.U (point r a e C i) := by
  exact ⟨C.P.lift.1,tensor_diff e C.P.lift.2.1 (tensor_diff a (C.diff i) (C.der r i)),
    fun u hu => ⟨tensor_ne e (C.P.lift.2.2 _ hu).1 (tensor_ne a (C.nz i _ hu) (C.ne r i _ hu)),
      C,i,u,hu,rfl⟩⟩

lemma point_proj (i : Fin C.c) (u : HChartSpace d) :
    projPt (point r a e C i u) =
    kron e (projPt (C.P.g u),kron a (projPt (C.h i u),projPt (C.branch r i u))) := by
  rw [point,tensor_proj,tensor_proj]

lemma point_read (i : Fin C.c) (hu : x ∈ C.P.U) :
    ground e (projPt (point r a e C i x)) = projPt (C.P.g x) ∧
    branchValue a e (projPt (point r a e C i x)) = projPt (C.h i x) ∧
    label a e (projPt (point r a e C i x)) = projPt (C.branch r i x) := by
  have out := tensor_read e (C.P.lift.2.2 _ hu).1 (tensor_ne a (C.nz i _ hu) (C.ne r i _ hu))
  have inn := tensor_read a (C.nz i _ hu) (C.ne r i _ hu)
  refine ⟨out.1,?_,?_⟩
  · rw [branchValue,ContinuousMap.comp_apply,point,out.2]
    exact inn.1
  · rw [label,ContinuousMap.comp_apply,point,out.2]
    exact inn.2

lemma belongs {p} (hp : p ∈ graph Y d R r a e) :
    ground e p ∈ Y ∧ branchValue a e p ∈ R (ground e p) := by
  obtain ⟨D,i,u,hu,rfl⟩ := hp
  rw [(point_read r a e D i hu).1,(point_read r a e D i hu).2.1]
  exact ⟨(D.P.lift.2.2 _ hu).2,D.member i hu⟩
end SmallHodge.Branch

-- BranchCompact
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {R : HSpace n → Set (HSpace m)}
variable (r : ℕ) (a : SegreIndex m (size n d r m) k) (e : SegreIndex n k s)

lemma represent {p} (hp : p ∈ graph Y d R r a e)
    (C : Chart Y d R) (hu : x ∈ C.P.U) (eq : ground e p = projPt (C.P.g x)) :
    ∃ i : Fin C.c, projPt (point r a e C i x) = p := by
  obtain ⟨D,j,y,hy,rfl⟩ := hp
  rw [(point_read r a e D j hy).1] at eq
  have mem : projPt (D.P.g y) ∈ C.P.V := by
    rw [eq]
    exact (C.P.image.subset (mem_image_of_mem _ hu)).2
  obtain ⟨i,all⟩ := D.match_all C j hy mem
  have t : turn D.P C.P y = x := by rw [turn,eq,C.P.ret _ hu]
  rw [t] at all
  have orig : projPt (D.h j y) = projPt (C.h i x) := all 0
  have high : projPt (D.branch r j y) = projPt (C.branch r i x) := all r
  exact ⟨i,by rw [point_proj,point_proj,eq,orig,high]⟩

lemma realize (A : Atlas Y d R) {y q} (hy : y ∈ Y) (hq : q ∈ R y) :
    ∃ p ∈ graph Y d R r a e, ground e p = y ∧ branchValue a e p = q := by
  obtain ⟨C,hc⟩ := A _ hy
  obtain ⟨hu,eq⟩ := C.P.coordinate ⟨hy,hc⟩
  rw [← eq,C.image _ hu] at hq
  obtain ⟨i,hi⟩ := hq
  exact ⟨_,((point_hol r a e C i).2.2 _ hu).2,((point_read r a e C i hu).1.trans eq),
    (point_read r a e C i hu).2.1.trans hi⟩
open Metric
lemma compact_graph (w : Windows Y d R) : IsCompact (graph Y d R r a e) := by
  let _ := w.fin
  let pieces := fun (j : w.J) (i : Fin (w.W j).C.c) =>
    (fun u => projPt (point r a e (w.W j).C i u)) '' closedBall (w.W j).x (w.W j).rad
  have eq : graph Y d R r a e = ⋃ j, ⋃ i, pieces j i := by
    ext p
    constructor
    · intro hp
      obtain ⟨j,u,hu,eu⟩ := w.exists_at (belongs r a e hp).1
      obtain ⟨i,hi⟩ := represent r a e hp (w.W j).C ((w.W j).sub hu) eu.symm
      exact mem_iUnion₂.mpr ⟨j,i,u,hu,hi⟩
    · intro hp
      obtain ⟨j,i,u,hu,rfl⟩ := mem_iUnion₂.mp hp
      exact ((point_hol r a e (w.W j).C i).2.2 _ ((w.W j).sub hu)).2
  rw [eq]
  exact isCompact_iUnion fun j => isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((lift_continuous (point_hol r a e (w.W j).C i)).mono (w.W j).sub)
end SmallHodge.Branch

-- BranchSlice
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {R : HSpace n → Set (HSpace m)}
variable (r : ℕ) (a : SegreIndex m (size n d r m) k) (e : SegreIndex n k s)
variable (C : Chart Y d R) (i : Fin C.c)

lemma isolated (hu : x ∈ C.P.U) (good : C.sorted r x) :
    ∀ᶠ w : HChartSpace d × HSpace (size n d r m) in 𝓝 (x,projPt (C.branch r i x)),
      ∀ j, projPt (C.branch r j w.1) = w.2 →
        projPt (point r a e C i w.1) = projPt (point r a e C j w.1) := by
  apply eventually_all.mpr
  intro j
  by_cases h : projPt (C.branch r i x) = projPt (C.branch r j x)
  · have ev := (good i j h).and (C.sorted_near hu good i j h)
    have lim : Tendsto Prod.fst (𝓝 (x,projPt (C.branch r i x))) (𝓝 x) := continuousAt_fst
    filter_upwards [lim.eventually ev] with w hw _
    rw [point_proj,point_proj,hw.1,hw.2]
  · let t := (x,projPt (C.branch r i x))
    have cont : ContinuousAt (fun w : HChartSpace d × HSpace (size n d r m) =>
        projPt (C.branch r j w.1)) t :=
      ((C.cont r j).continuousAt (C.P.lift.1.mem_nhds hu)).tendsto.comp
        (show Tendsto Prod.fst (𝓝 t) (𝓝 x) from continuousAt_fst)
    have ne : projPt (C.branch r j t.1) - t.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    filter_upwards [(cont.sub continuousAt_snd).eventually_ne ne] with w hw eq
    exact (sub_ne_zero.mp hw eq).elim

lemma isolate (hu : x ∈ C.P.U) (good : C.sorted r x) :
    ∃ B V, IsOpen B ∧ x ∈ B ∧ B ⊆ C.P.U ∧ IsOpen V ∧
      (∀ y ∈ B, projPt (C.branch r i y) ∈ V) ∧
      ∀ y ∈ B, ∀ j, projPt (C.branch r j y) ∈ V →
        projPt (point r a e C i y) = projPt (point r a e C j y) := by
  obtain ⟨W,V,ow,xw,ov,xv,inc⟩ := mem_nhds_prod_iff'.mp (isolated r a e C i hu good)
  have ev := ((C.cont r i).continuousAt (C.P.lift.1.mem_nhds hu)).preimage_mem_nhds
    (ov.mem_nhds xv)
  obtain ⟨B,sub,op,xb⟩ := mem_nhds_iff.mp
    (inter_mem (ow.mem_nhds xw) (inter_mem (C.P.lift.1.mem_nhds hu) ev))
  refine ⟨B,V,op,xb,fun _ h => (sub h).2.1,ov,fun _ h => (sub h).2.2,?_⟩
  intro y hy j hj
  exact inc (show (y,projPt (C.branch r j y)) ∈ W ×ˢ V from ⟨(sub hy).1,hj⟩) j rfl
end SmallHodge.Branch

-- BranchSmooth
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {R : HSpace n → Set (HSpace m)}
variable (r : ℕ) (a : SegreIndex m (size n d r m) k) (e : SegreIndex n k s)
variable (C : Chart Y d R) (i : Fin C.c)

lemma slice_chart (hu : x ∈ C.P.U) (good : C.sorted r x) :
    ∃ Q : LiftChart (graph Y d R r a e) d, x ∈ Q.U ∧ Q.U ⊆ C.P.U ∧ Q.g = point r a e C i := by
  obtain ⟨B,V,ob,xb,sub,ov,iv,unique⟩ := isolate r a e C i hu good
  obtain ⟨W,ow,eq⟩ := C.P.relative_open ob sub
  let O := (ground e ⁻¹' W) ∩ (label a e ⁻¹' V)
  have op : IsOpen O := (ow.preimage (ground e).continuous).inter
    (ov.preimage (label a e).continuous)
  have hol : HolLiftInto (graph Y d R r a e) B (point r a e C i) := by
    have h := point_hol r a e C i
    exact ⟨ob,h.2.1.mono sub,fun _ h' => h.2.2 _ (sub h')⟩
  have image_eq : (fun y => projPt (point r a e C i y)) '' B =
      graph Y d R r a e ∩ O := by
    ext p
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨(hol.2.2 _ hy).2,?_,?_⟩
      · rw [mem_preimage,(point_read r a e C i (sub hy)).1]
        exact (eq.subset (mem_image_of_mem _ hy)).2
      rw [mem_preimage,(point_read r a e C i (sub hy)).2.2]
      exact iv _ hy
    rintro ⟨hp,hw,hv⟩
    obtain ⟨y,hy,ey⟩ := eq.symm.subset (show ground e p ∈ Y ∩ W from
      ⟨(belongs r a e hp).1,hw⟩)
    obtain ⟨j,hj⟩ := represent r a e hp C (sub hy) ey.symm
    have Vj : projPt (C.branch r j y) ∈ V := by
      rw [← (point_read r a e C j (sub hy)).2.2,hj]
      exact hv
    exact ⟨y,hy,(unique y hy j Vj).trans hj⟩
  have into : MapsTo (ground e) (graph Y d R r a e ∩ O) (Y ∩ C.P.V) := by
    rw [← image_eq,← C.P.image]
    rintro p ⟨y,hy,rfl⟩
    exact ⟨y,sub hy,(point_read r a e C i (sub hy)).1.symm⟩
  refine ⟨⟨B,O,point r a e C i,C.P.h ∘ ground e,hol,op,image_eq,
    C.P.cont.comp (ground e).continuous.continuousOn into,?_,?_⟩,xb,sub,rfl⟩
  · intro y hy
    rw [Function.comp_apply,(point_read r a e C i (sub hy)).1,C.P.ret _ (sub hy)]
  · intro y hy v w h
    have dg := (lift_c1 hol hy).differentiableAt one_ne_zero
    exact trace_inj C.P _ (trace_regular (pairIndex e)) (ContinuousLinearMap.id ℂ _) (sub hy)
      dg ((C.P.lift.1.eventually_mem (sub hy)).mono fun _ ht => (point_read r a e C i ht).1) h
end SmallHodge.Branch

-- BranchEtale
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {R : HSpace n → Set (HSpace m)}

def LocalIso (S : Set (HSpace s)) (Y : Set (HSpace n)) (d : ℕ)
    (f : HSpace s → HSpace n) : Prop :=
  ∀ p ∈ S, ∃ (Q : LiftChart S d) (P : LiftChart Y d), p ∈ Q.V ∧ Q.U ⊆ P.U ∧
    ∀ u ∈ Q.U, f (projPt (Q.g u)) = projPt (P.g u)

lemma LocalIso.charts {S : Set (HSpace s)} {f : HSpace s → HSpace n}
    (h : LocalIso S Y d f) : HasCharts S d := by
  intro p hp
  obtain ⟨Q,_,mem,_⟩ := h p hp
  exact ⟨Q,mem⟩

theorem etale (w : Windows Y d R) (a : SegreIndex m (size n d w.level m) k)
    (e : SegreIndex n k s) :
    LocalIso (graph Y d R w.level a e) Y d (ground e) := by
  intro p hp
  obtain ⟨j,x,hx,eq⟩ := w.exists_at (belongs w.level a e hp).1
  have hu := (w.W j).sub hx
  obtain ⟨i,hi⟩ := represent w.level a e hp (w.W j).C hu eq.symm
  obtain ⟨Q,hq,sub,g⟩ := slice_chart w.level a e (w.W j).C i hu (w.sorted j hx)
  refine ⟨Q,(w.W j).C.P,?_,sub,?_⟩
  · exact (Q.image.subset (show p ∈ (fun t => projPt (Q.g t)) '' Q.U by
      exact ⟨x,hq,by rw [g]; exact hi⟩)).2
  · intro y hy
    rw [g]
    exact (point_read w.level a e (w.W j).C i (sub hy)).1
end SmallHodge.Branch

namespace SmallHodge.Normal.Ordered
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch
open scoped Topology
variable {n m k d : ℕ} {p : ConePoly (k+1)}

def index (k m : ℕ) : (Fin (k+1) ⊕ Fin m) ≃ Fin (k+m+1) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega)

def bundle (z : HomVec k) (a : Fin m → ℂ) : HomVec (k+m) :=
  fun i => Sum.elim z a ((index k m).symm i)

lemma bundle_left (z : HomVec k) (a : Fin m → ℂ) (i) :
    bundle z a (index k m (Sum.inl i)) = z i := by simp [bundle]

lemma bundle_right (z : HomVec k) (a : Fin m → ℂ) (i) :
    bundle z a (index k m (Sum.inr i)) = a i := by simp [bundle]

lemma bundle_ne {z : HomVec k} (nz : z ≠ 0) (a : Fin m → ℂ) :
    bundle z a ≠ 0 := by
  intro zero
  apply nz
  funext i
  exact (bundle_left z a i).symm.trans (congrFun zero _)

lemma bundle_mul (z : HomVec k) (u : Fin m → ℂ) (c : ℂ) :
    bundle (c • z) (c • u) = c • bundle z u := by
  funext i
  obtain ⟨i,rfl⟩ := (index k m).surjective i
  cases i <;> simp [bundle]

lemma bundle_diff {z : HChartSpace d → HomVec k} {a : Fin m → HChartSpace d → ℂ}
    {U : Set (HChartSpace d)} (dz : DifferentiableOn ℂ z U) (da : ∀ i, DifferentiableOn ℂ (a i) U) :
    DifferentiableOn ℂ (fun v => bundle (z v) (fun i => a i v)) U := by
  apply differentiableOn_pi.mpr
  intro i
  obtain ⟨i,rfl⟩ := (index k m).surjective i
  cases i with
  | inl j => simpa only [bundle_left] using differentiableOn_pi.mp dz j
  | inr j => simpa only [bundle_right] using da j

def fiber (p : ConePoly (k+1)) (y : HSpace k) : Set (HSpace (k+p.totalDegree)) :=
  {q | ∃ (z : HomVec k) (a : Fin p.totalDegree → ℂ),
    z ≠ 0 ∧ projPt z = y ∧ Splits p z a ∧ projPt (bundle z a) = q}

lemma fixed_fiber (hp : Good p) {z : HomVec k} (nz : z ≠ 0) {u : Fin p.totalDegree → ℂ}
    (sp : Splits p z u) :
    fiber p (projPt z) =
      range (fun e : Equiv.Perm (Fin p.totalDegree) => projPt (bundle z (u ∘ e))) := by
  ext q
  constructor
  · rintro ⟨w,v,nw,eq,t,rfl⟩
    obtain ⟨c,nc,rfl⟩ := Facts.exists_smul_of_projPt_eq nw nz eq
    obtain ⟨e,ev⟩ := t.perm (sp.scale hp nc)
    have rel : v = c • (u ∘ e) := funext ev
    exact ⟨e,by rw [rel,bundle_mul,projPt_smul _ nc]⟩
  rintro ⟨e,rfl⟩
  refine ⟨z,u ∘ e,nz,rfl,?_,rfl⟩
  intro t
  rw [sp t]
  exact (Equiv.prod_comp e (fun i => t - u i)).symm

theorem ordered_atlas {A : Obj} {f : A.Space → HSpace k}
    (hp : Good p) (lst : OrderedLists A p f) : Atlas A.S k (fiber p ∘ f) := by
  classical
  intro y hy
  obtain ⟨P,g,mem,dg,ng,eg,h,dh,prod⟩ := lst y hy
  let q := Equiv.Perm (Fin p.totalDegree)
  let order : Fin (Fintype.card q) ≃ q := (Fintype.equivFin q).symm
  let v (i) (x) := bundle (g x) (fun j => h (order i j) x)
  refine ⟨⟨P,Fintype.card q,v,fun i => bundle_diff (a := fun j => h (order i j))
    dg (fun j => dh _),fun i x hx => bundle_ne (ng x hx) _,?_⟩,mem⟩
  intro u hu
  rw [Function.comp_apply,← eg u hu,fixed_fiber hp (ng u hu)
    (u := fun j => h j u) (prod u hu)]
  ext y
  constructor
  · rintro ⟨e,rfl⟩
    obtain ⟨i,rfl⟩ := order.surjective e
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨order i,rfl⟩
end SmallHodge.Normal.Ordered

namespace SmallHodge.Normal.Ordered
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch Kummer SmallHodge.Padding
open scoped Topology
variable {n m k d r : ℕ} {p : HSpace m} {B : Set (HSpace n)}
  {S : Set (HSpace m)} {f : HSpace m → HSpace n}
set_option maxHeartbeats 1000000 in
theorem chart_above (iso : LocalIso S B d f) (df : Differentiable ℝ f)
    (hp : p ∈ S) (E : LiftChart B d) (mem : 0 ∈ E.U) (atp : projPt (E.g 0) = f p) :
    ∃ A : LiftChart S d, 0 ∈ A.U ∧ projPt (A.g 0) = p ∧
      ∀ᶠ y in 𝓝 0, f (projPt (A.g y)) = projPt (E.g y) := by
  obtain ⟨Q,P,pv,sub,link⟩ := iso p hp
  obtain ⟨qu,qe⟩ := Q.coordinate ⟨hp,pv⟩
  have y0 : projPt (E.g 0) = projPt (P.g (Q.h p)) := by
    rw [atp,← link _ qu,qe]
  let τ := Branch.turn E P
  have ov : projPt (E.g 0) ∈ P.V := by
    rw [y0]
    exact (P.image.subset (mem_image_of_mem _ (sub qu))).2
  have pos := Branch.overlap E P mem ov
  have t0 : τ 0 = Q.h p := by
    unfold τ Branch.turn
    rw [y0]
    exact P.ret _ (sub qu)
  have tt : Tendsto τ (𝓝 0) (𝓝 (Q.h p)) := by
    rw [← t0]
    exact pos.self_of_nhds.2.2.1.continuousAt.tendsto
  let w := Q.g ∘ τ
  have w0 : projPt (w 0) = p := by
    change projPt (Q.g (τ 0)) = p
    rw [t0,qe]
  have active : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ w y ∧ w y ≠ 0 ∧
      projPt (w y) ∈ S ∧ f (projPt (w y)) = projPt (E.g y) := by
    filter_upwards [pos,tt.eventually (Q.lift.1.eventually_mem qu)] with y h hy
    exact ⟨(Q.lift.2.1.differentiableAt (Q.lift.1.mem_nhds hy)).comp y h.2.2.1,
      (Q.lift.2.2 _ hy).1,(Q.lift.2.2 _ hy).2,(link _ hy).trans h.2.2.2.symm⟩
  obtain ⟨H,_,back,front⟩ := local_chart_inverse E mem
  have inv : ∀ᶠ z in 𝓝 (projPt (w 0)), DifferentiableAt ℝ (H ∘ f) z ∧
      (z ∈ S → projPt (w ((H ∘ f) z)) = z) := by
    rw [atp] at back
    rw [w0]
    filter_upwards [Q.op.eventually_mem pv,(df p).continuousAt.tendsto.eventually back] with z zv h
    refine ⟨h.1.comp z (df z),?_⟩
    intro hz
    obtain ⟨q,mq⟩ := Q.coordinate ⟨hz,zv⟩
    have e : f z = projPt (P.g (Q.h z)) := by rw [← link _ q,mq]
    have b : f z ∈ B := by rw [e]; exact (P.lift.2.2 _ (sub q)).2
    have rev : τ (H (f z)) = Q.h z := by
      unfold τ Branch.turn
      rw [h.2 b,e]
      exact P.ret _ (sub q)
    change projPt (Q.g (τ (H (f z)))) = z
    rw [rev,mq]
  have forward : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ w y ∧ w y ≠ 0 ∧
      projPt (w y) ∈ S ∧ (H ∘ f) (projPt (w y)) = y := by
    filter_upwards [active,front] with y h e
    exact ⟨h.1,h.2.1,h.2.2.1,(congrArg H h.2.2.2).trans e⟩
  obtain ⟨A,ha,ga⟩ := Kummer.realize forward inv
  refine ⟨A,ha,by rw [ga,w0],?_⟩
  rw [ga]
  exact active.mono fun _ h => h.2.2.2

def pull (T : Arrangement n r d) (cp : IsCompact S) (iso : LocalIso S T.B (d+1) f)
    (df : Differentiable ℝ f) : Arrangement m r d where
  B := S
  Y a := S ∩ f ⁻¹' T.Y a
  cp := cp
  sub _ := inter_subset_left
  cl a := cp.isClosed.inter ((T.cl a).preimage df.continuous)
  atlas p hp := by
    obtain ⟨E⟩ := T.atlas (f p) (by
      obtain ⟨Q,P,v,sub,link⟩ := iso p hp
      obtain ⟨mem,eq⟩ := Q.coordinate ⟨hp,v⟩
      have got := link _ mem
      rw [eq] at got
      rw [got]
      exact (P.lift.2.2 _ (sub mem)).2)
    obtain ⟨A,mem,atp,ev⟩ := chart_above iso df hp E.P E.mem E.atp
    refine ⟨A,mem,atp,E.A,E.pos,?_⟩
    filter_upwards [A.lift.1.eventually_mem mem,ev,E.criterion] with y hy eq h
    intro a
    rw [mem_inter_iff,mem_preimage,eq,h]
    exact and_iff_right (A.lift.2.2 _ hy).2
end SmallHodge.Normal.Ordered

namespace SmallHodge.Normal.Ordered
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch Kummer SmallHodge.Padding
open scoped Topology
variable {n m k d r : ℕ} {p : ConePoly (k+1)} {z : HomVec k}

lemma Splits.inj {h : Fin m → ℂ} (a : Splits p z h) (hp : Good p)
    (ne : MvPolynomial.eval z (discriminant p) ≠ 0) : Function.Injective h := by
  have eq : specialized p z = ∏ i, (Polynomial.X - Polynomial.C (h i)) := by
    apply Polynomial.funext
    intro t
    rw [← front_eval]
    simpa only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
      Splitting.equation] using a t
  have nd := Polynomial.nodup_roots ((hp.separable z).mpr ne)
  rw [eq,roots_list] at nd
  exact fun i j t => Multiset.inj_on_of_nodup_map nd i (Finset.mem_univ i) j
    (Finset.mem_univ j) t

def head (k m : ℕ) : HomVec (k+m) →L[ℂ] HomVec k :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (index k m (Sum.inl i))

def list (k m : ℕ) : HomVec (k+m) →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (index k m (Sum.inr i))

lemma head_bundle (z : HomVec k) (a : Fin m → ℂ) : head k m (bundle z a) = z :=
  funext (bundle_left z a)

lemma list_bundle (z : HomVec k) (a : Fin m → ℂ) : list k m (bundle z a) = a :=
  funext (bundle_right z a)

lemma datum (hp : Good p) {v : HomVec (k+p.totalDegree)} (nv : v ≠ 0)
    {q : HSpace k} (hv : projPt v ∈ fiber p q) :
    head k p.totalDegree v ≠ 0 ∧ projPt (head k p.totalDegree v) = q ∧
      Splits p (head k p.totalDegree v) (list k p.totalDegree v) := by
  obtain ⟨z,a,nz,rfl,sp,eq⟩ := hv
  obtain ⟨c,nc,rfl⟩ := Facts.exists_smul_of_projPt_eq nv (bundle_ne nz a) eq.symm
  rw [map_smul,map_smul,head_bundle,list_bundle,projPt_smul _ nc]
  exact ⟨smul_ne_zero nc nz,rfl,sp.scale hp nc⟩
end SmallHodge.Normal.Ordered

namespace SmallHodge.Normal.Ordered
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch Kummer SmallHodge.Padding
open scoped Topology
variable {n m k d r s : ℕ}
  {S : Set (HSpace s)} {q : HSpace s → HSpace m}

def Lifted (S : Set (HSpace s)) (q : HSpace s → HSpace m) : Prop :=
  ∀ k : ℕ, ∀ b : HChartSpace k → HomVec s,
    (∀ᶠ u in 𝓝 0, DifferentiableAt ℂ b u ∧ b u ≠ 0 ∧ projPt (b u) ∈ S) →
    ∃ l : HChartSpace k → HomVec m,
      ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ l u ∧ l u ≠ 0 ∧ projPt (l u) = q (projPt (b u))

def row (e : SegreIndex n m s) (i : Fin (n+1)) : HomVec s →L[ℂ] HomVec m :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e (i,j))

theorem row_read (e : SegreIndex n m s) {x : HomVec n} {y : HomVec m}
    (nx : x ≠ 0) (ny : y ≠ 0) {t : HomVec s} (nt : t ≠ 0)
    (eq : projPt t = projPt (tensor e x y)) (i : Fin (n+1)) (live : row e i t ≠ 0) :
    projPt (row e i t) = traceMatrix e (projPt t) := by
  rw [eq,(tensor_read e nx ny).2]
  obtain ⟨c,nc,a⟩ := Facts.exists_smul_of_projPt_eq nt (tensor_ne e nx ny) eq
  have h : row e i t = (c*x i) • y := by
    funext j
    change t (e (i,j)) = _
    rw [a,Pi.smul_apply,tensor_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
  have nz : c*x i ≠ 0 := by
    intro z
    exact live (h.trans (by rw [z,zero_smul]))
  rw [h,projPt_smul _ nz]

def TensorSupport (e : SegreIndex n m s) (S : Set (HSpace s)) : Prop :=
  ∀ z ∈ S, ∃ (x : HomVec n) (y : HomVec m), x ≠ 0 ∧ y ≠ 0 ∧ z = projPt (tensor e x y)

lemma TensorSupport.lift {e : SegreIndex n m s} (h : TensorSupport e S) :
    Lifted S (traceMatrix e) := by
  intro k b hb
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hb.self_of_nhds.2.1
  obtain ⟨⟨i,l⟩,rfl⟩ := e.surjective j
  have nz : row e i (b 0) ≠ 0 := fun z => hj (congrFun z l)
  have cp : ContinuousAt (fun v => row e i (b v)) 0 :=
    (row e i).continuous.continuousAt.comp hb.self_of_nhds.1.continuousAt
  refine ⟨row e i ∘ b,?_⟩
  filter_upwards [hb,cp.eventually_ne nz] with u h0 hu
  obtain ⟨x,y,nx,ny,eq⟩ := h _ h0.2.2
  exact ⟨(row e i).differentiableAt.comp _ h0.1,hu,row_read e nx ny h0.2.1 eq i hu⟩

lemma Lifted.comp {g : HSpace m → HSpace d} {T : Set (HSpace m)}
    (hg : Lifted T g) (hq : Lifted S q) (map : MapsTo q S T) :
    Lifted S (g ∘ q) := by
  intro k b hb
  obtain ⟨v,hv⟩ := hq _ b hb
  have vi : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ v u ∧ v u ≠ 0 ∧ projPt (v u) ∈ T := by
    filter_upwards [hb,hv] with u b h
    exact ⟨h.1,h.2.1,by rw [h.2.2]; exact map b.2.2⟩
  obtain ⟨l,hl⟩ := hg _ v vi
  refine ⟨l,?_⟩
  filter_upwards [hv,hl] with u v l
  exact ⟨l.1,l.2.1,l.2.2.trans (congrArg g v.2.2)⟩
variable {B : Set (HSpace n)} {R : HSpace n → Set (HSpace m)}
variable (r : ℕ) (a : SegreIndex m (Branch.size n d r m) k) (e : SegreIndex n k s)

theorem graph_lift :
    Lifted (graph B d R r a e) (ground e) ∧
      Lifted (graph B d R r a e) (branchValue a e) := by
  have left : TensorSupport (pairIndex e) (graph B d R r a e) := by
    rintro _ ⟨C,i,u,hu,rfl⟩
    refine ⟨_,_,tensor_ne a (C.nz i _ hu) (C.ne r i _ hu),(C.P.lift.2.2 _ hu).1,?_⟩
    apply congrArg projPt
    funext l
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective l
    change tensor e _ _ (e (x,y)) = tensor (pairIndex e) _ _ (pairIndex e (y,x))
    rw [tensor_apply,tensor_apply,mul_comm]
  have right : TensorSupport e (graph B d R r a e) := by
    rintro _ ⟨C,i,u,hu,rfl⟩
    exact ⟨_,_,(C.P.lift.2.2 _ hu).1,tensor_ne a (C.nz i _ hu) (C.ne r i _ hu),rfl⟩
  have inner : TensorSupport (pairIndex a) (traceMatrix e '' graph B d R r a e) := by
    rintro _ ⟨_,⟨C,i,u,hu,rfl⟩,rfl⟩
    refine ⟨_,_,C.ne r i _ hu,C.nz i _ hu,?_⟩
    refine (tensor_read e (C.P.lift.2.2 _ hu).1
      (tensor_ne a (C.nz i _ hu) (C.ne r i _ hu))).2.trans ?_
    apply congrArg projPt
    funext l
    obtain ⟨⟨x,y⟩,rfl⟩ := a.surjective l
    change tensor a _ _ (a (x,y)) = tensor (pairIndex a) _ _ (pairIndex a (y,x))
    rw [tensor_apply,tensor_apply,mul_comm]
  exact ⟨left.lift,inner.lift.comp right.lift (mapsTo_image _ _)⟩
end SmallHodge.Normal.Ordered

namespace SmallHodge.Normal.Ordered
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch Kummer SmallHodge.Padding
open scoped Topology
variable {n m k d r s : ℕ} {p : ConePoly ((d+1)+1)} {f : HSpace n → HSpace (d+1)}
  {T : Arrangement n r d}

lemma away (a : T.Admissible (discriminant p) f) (hp : Good p) {y : HSpace n}
    (hy : y ∈ T.B) (no : ∀ i, y ∉ T.Y i) {z : HomVec (d+1)} (nz : z ≠ 0) (eq : projPt z = f y) :
    MvPolynomial.eval z (discriminant p) ≠ 0 := by
  obtain ⟨E⟩ := T.atlas _ hy
  have reg : ∀ᶠ v in 𝓝 0, DifferentiableAt ℂ E.P.g v ∧ E.P.g v ≠ 0 ∧ projPt (E.P.g v) ∈ T.B := by
    filter_upwards [E.P.lift.1.eventually_mem E.mem] with v hv
    exact ⟨E.P.lift.2.1.differentiableAt (E.P.lift.1.mem_nhds hv),E.P.lift.2.2 _ hv⟩
  obtain ⟨g,h⟩ := a E.P.g reg
  have hi := h.self_of_nhds
  rw [E.atp] at hi
  obtain ⟨c,nc,rfl⟩ := Facts.exists_smul_of_projPt_eq nz hi.2.1 (eq.trans hi.2.2.1.symm)
  rw [Facts.eval_smul hp.discriminant_hom]
  exact mul_ne_zero (pow_ne_zero _ nc) (hi.2.2.2 no)

def Global (T : Arrangement n r d) (p : ConePoly ((d+1)+1)) (f : HSpace n → HSpace (d+1))
    (q : HSpace n → HSpace ((d+1)+p.totalDegree)) : Prop :=
  (Branch.ambient (d+1)).S ⊆ f '' T.B ∧
    Lifted T.B q ∧
    ∀ x ∈ T.B, q x ∈ fiber p (f x) ∧
      ∀ v : HomVec ((d+1)+p.totalDegree), v ≠ 0 → projPt v = q x →
        (∀ i, x ∉ T.Y i) → Function.Injective (list (d+1) p.totalDegree v)

def GlobalModel (p : ConePoly ((d+1)+1)) : Prop :=
  ∃ (n r : ℕ) (T : Arrangement n r d) (f : HSpace n → HSpace (d+1))
    (q : HSpace n → HSpace ((d+1)+p.totalDegree)), Global T p f q
set_option maxHeartbeats 980000 in
theorem globalize (hp : Good p) (h : OrderedModel p) : GlobalModel p := by
  obtain ⟨n,r,T,f,alg,dom,ad,lst⟩ := h
  let R := fiber p ∘ f
  have atlas : Atlas T.B (d+1) R := ordered_atlas hp lst
  obtain ⟨w⟩ := windows atlas T.cp
  let m := d+1+p.totalDegree
  let a := slotPair m (Branch.size n (d+1) w.level m)
  let e := slotPair n (m * (Branch.size n (d+1) w.level m) + m + Branch.size n (d+1) w.level m)
  let S := graph T.B (d+1) R w.level a e
  have iso := etale w a e
  have df : Differentiable ℝ (ground e) :=
    (trace_regular (pairIndex e)).differentiable (by simp)
  let U := pull T (compact_graph w.level a e w) iso df
  have live (x) (hx : x ∈ T.B) : (R x).Nonempty := by
    obtain ⟨P,g,pv,_,nz,eq,h,_,prod⟩ := lst x hx
    obtain ⟨u,eu⟩ := P.coordinate ⟨hx,pv⟩
    exact ⟨_,g (P.h x),fun j => h j (P.h x),nz _ u,
      (eq _ u).trans (congrArg f eu),prod _ u,rfl⟩
  refine ⟨_,r,U,f ∘ ground e,branchValue a e,?_,(graph_lift (B := T.B) (R := R) w.level a e).2,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := dom hx
    obtain ⟨v,hv⟩ := live y hy
    obtain ⟨b,hb,eq,_⟩ := Branch.realize w.level a e atlas hy hv
    exact ⟨b,hb,congrArg f eq⟩
  intro x hx
  obtain ⟨mem,val⟩ := belongs w.level a e (Y := T.B) (R := R) hx
  refine ⟨val,?_⟩
  intro v nv eq off
  have ev : projPt v ∈ fiber p (f (ground e x)) := by rw [eq]; exact val
  obtain ⟨nz,ez,sp⟩ := datum hp nv ev
  exact sp.inj hp (away ad hp mem (fun i hi => off i ⟨hx,hi⟩) nz ez)

theorem global_model (hp : Good p) (h : MarkedModel (discriminant p)) : GlobalModel p :=
  globalize hp (h.ordered hp)
end SmallHodge.Normal.Ordered

namespace SmallHodge.Normal.Line
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch Kummer SmallHodge.Padding
open scoped Topology
variable {i j : Fin 2} {z : HomVec 1}

def pair (i : Fin 2) (t : ℂ) : HomVec 1 :=
  fun a => if a = i then 1 else t

lemma pair_ne (i : Fin 2) (t : ℂ) : pair i t ≠ 0 := by
  intro zero
  have h := congrFun zero i
  simp [pair] at h

lemma pair_diff (i : Fin 2) : Differentiable ℂ (pair i) := by
  apply differentiable_pi.mpr
  intro a
  by_cases h : a = i
  · simp only [pair,if_pos h]; exact differentiable_const _
  simp only [pair,if_neg h]; exact differentiable_id

lemma normalized (h : i ≠ j) (nz : z i ≠ 0) : z = z i • pair i (z j / z i) := by
  funext a
  by_cases k : a = i
  · simp [pair,k]
  have t : a = j := Fin.ext (by omega)
  rw [Pi.smul_apply,smul_eq_mul,pair,if_neg k,t,mul_div_cancel₀ _ nz]

lemma pair_left (h : i ≠ j) (t : ℂ) :
    ratio i j (projPt (pair i t)) = t := by
  have ne : pair i t i ≠ 0 := by simp [pair]
  rw [ratio_value ne]
  simp [pair,h.symm]

lemma pair_right (h : i ≠ j) {p : HSpace 1} (hp : p ∈ (ambient 1).S)
    (nz : p (i,i) ≠ 0) : projPt (pair i (ratio i j p)) = p := by
  obtain ⟨z,ne,rfl⟩ := hp
  have ni := (diagonal_iff _ ne _).mp nz
  rw [ratio_value ni]
  exact (projPt_smul _ ni).symm.trans (congrArg projPt (normalized h ni).symm)

theorem center {p : HSpace 1} (hp : p ∈ (ambient 1).S) :
    ∃ P : LiftChart (ambient 1).S 1, 0 ∈ P.U ∧ projPt (P.g 0) = p := by
  obtain ⟨z,nz,rfl⟩ := hp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  obtain ⟨j,h⟩ : ∃ j : Fin 2, i ≠ j := exists_ne i |>.imp fun _ a => a.symm
  let c := z j / z i
  let g := fun v : HChartSpace 1 => pair i (c + v 0)
  let f := fun p : HSpace 1 => fun _ : Fin 1 => ratio i j p - c
  have atz : projPt (g 0) = projPt z := by
    have e : g 0 = pair i c := by simp [g]
    rw [e]
    exact (projPt_smul _ (show z i ≠ 0 from hi)).symm.trans
      (congrArg projPt (normalized h hi).symm)
  have dg : Differentiable ℂ g :=
    (pair_diff i).comp ((differentiable_const _).add
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).differentiable)
  have good : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ g u ∧ g u ≠ 0 ∧
      projPt (g u) ∈ (ambient 1).S ∧ f (projPt (g u)) = u := by
    refine Eventually.of_forall fun u => ⟨dg _,pair_ne _ _,⟨_,pair_ne _ _,rfl⟩,?_⟩
    funext a
    have ha : a = 0 := Fin.ext (by omega)
    simp only [f,g,pair_left h,ha,add_sub_cancel_left]
  have back : ∀ᶠ p in 𝓝 (projPt (g 0)), DifferentiableAt ℝ f p ∧
      (p ∈ (ambient 1).S → projPt (g (f p)) = p) := by
    rw [atz]
    have hn : projPt z (i,i) ≠ 0 := (diagonal_iff z nz i).mpr hi
    filter_upwards [(continuous_apply (i,i)).continuousAt.eventually_ne hn] with p np
    refine ⟨differentiableAt_pi.mpr fun _ => ((ratio_smooth np j).sub_const c).restrictScalars ℝ,?_⟩
    intro hp
    change projPt (pair i (c + (ratio i j p - c))) = p
    rw [show c + (ratio i j p - c) = ratio i j p by ring]
    exact pair_right h hp np
  obtain ⟨P,mem,eq⟩ := Kummer.realize good back
  exact ⟨P,mem,by rw [eq]; exact atz⟩
end SmallHodge.Normal.Line

namespace SmallHodge.Normal.Line
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch Kummer SmallHodge.Padding
  SmallHodge.Descent.Projection MvPolynomial
open scoped Topology
variable {p : ConePoly 1} {j : ℕ} {z : HomVec 1}

def zeros (p : ConePoly 1) : Set (HSpace 1) :=
  {x | ∃ z : HomVec 1, z ≠ 0 ∧ projPt z = x ∧ eval z p = 0}

lemma finite_point (h : z 1 ≠ 0) :
    z = z 1 • front (z 0 / z 1) (1 : HomVec 0) := by
  have e (t) : pair 1 t = front t (1 : HomVec 0) := by
    funext a
    fin_cases a <;> simp [front,pair,Fin.cons]
    rfl
  exact (normalized (i := 1) (j := 0) (by decide) h).trans
    (congrArg (fun u : HomVec 1 => (z 1) • u) (e _))

lemma finite_eval (hg : p.IsHomogeneous j) (h : z 1 ≠ 0) :
    eval z p = (z 1)^j * (specialized p (1 : HomVec 0)).eval (z 0 / z 1) := by
  calc
    _ = eval (z 1 • front (z 0 / z 1) (1 : HomVec 0)) p :=
      congrArg (fun a => eval a p) (finite_point h)
    _ = _ := by rw [Facts.eval_smul hg,front_eval]

lemma specialized_ne (hg : p.IsHomogeneous j) (ne : p ≠ 0) :
    specialized p (1 : HomVec 0) ≠ 0 := by
  intro bad
  have ev : (fun x => eval x p) =ᶠ[𝓝 (1 : HomVec 1)] 0 := by
    have hn : (1 : HomVec 1) 1 ≠ 0 := one_ne_zero
    filter_upwards [(continuous_apply 1).continuousAt.eventually_ne hn] with x hx
    change eval x p = 0
    rw [finite_eval hg hx,bad,Polynomial.eval_zero,mul_zero]
  have h := line_identity isOpen_univ convex_univ
    (differentiable_eval (g := id) differentiableOn_id p) (mem_univ (1 : HomVec 1)) ev
  exact ne (MvPolynomial.funext fun w => (h (mem_univ w)).trans (map_zero _).symm)

lemma zeros_finite (hg : p.IsHomogeneous j) (ne : p ≠ 0) : (zeros p).Finite := by
  classical
  let q := specialized p (1 : HomVec 0)
  let u := front 1 (0 : HomVec 0)
  let f (t) := projPt (front t (1 : HomVec 0))
  apply ((q.roots.toFinset.finite_toSet.image f).insert (projPt u)).subset
  rintro _ ⟨z,nz,rfl,zero⟩
  by_cases h : z 1 = 0
  · left
    have e : z = z 0 • u := by
      funext a
      fin_cases a <;> simp [u,front,Fin.cons,h]
      right; rfl
    have hn : z 0 ≠ 0 := fun hz => nz (e.trans (by rw [hz,zero_smul]))
    exact (congrArg projPt e).trans (projPt_smul _ hn)
  right
  refine ⟨z 0 / z 1,?_,(projPt_smul _ h).symm.trans (congrArg projPt (finite_point h).symm)⟩
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (specialized_ne hg ne)).mpr
  rw [finite_eval hg h] at zero
  exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ h)
end SmallHodge.Normal.Line

namespace SmallHodge.Normal.Line
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch Kummer SmallHodge.Padding
  SmallHodge.Descent.Projection MvPolynomial
open scoped Topology
variable {p : ConePoly 1} {r : ℕ}

theorem point_axes (a : Fin r → HSpace 1) (inj : Function.Injective a) (x : HSpace 1)
    (hx : x ∈ (ambient 1).S) : Nonempty (Axial (ambient 1).S (fun j => {a j}) 1 x) := by
  classical
  obtain ⟨P,mem,atx⟩ := center hx
  let A := Finset.univ.filter (fun i => x = a i)
  have key (i) : i ∈ A ↔ x = a i := by simp [A]
  let pos : A ↪ Fin 1 :=
    ⟨fun _ => 0,fun i j _ => Subtype.ext (inj (((key _).mp i.property).symm.trans
      ((key _).mp j.property)))⟩
  have lim : Tendsto (fun y => projPt (P.g y)) (𝓝 0) (𝓝 x) := by
    have c : Tendsto (fun y => projPt (P.g y)) (𝓝 0) (𝓝 (projPt (P.g 0))) :=
      (P.smooth mem).continuousAt.tendsto
    rwa [atx] at c
  have near : ∀ i, ∀ᶠ y in 𝓝 0, projPt (P.g y) = a i → x = a i := by
    intro i
    by_cases e : x = a i
    · exact Eventually.of_forall fun _ _ => e
    exact (lim.eventually (isClosed_singleton.isOpen_compl.eventually_mem
      (show x ∈ ({a i} : Set (HSpace 1))ᶜ from e))).mono fun _ h t => (h t).elim
  refine ⟨P,mem,atx,A,pos,?_⟩
  filter_upwards [P.lift.1.eventually_mem mem,eventually_all.mpr near] with y hy h
  intro i
  constructor
  · intro ey
    have e := h i ey
    have eq : projPt (P.g y) = projPt (P.g 0) := by rw [atx,e]; exact ey
    have z : y = 0 := (P.ret y hy).symm.trans ((congrArg P.h eq).trans (P.ret 0 mem))
    exact ⟨⟨i,(key i).mpr e⟩,rfl,by rw [z]; rfl⟩
  rintro ⟨i,rfl,z⟩
  have y0 : y = 0 := by
    funext j
    rw [show j = pos i by exact Fin.ext (by omega)]
    exact z
  rw [y0,atx]
  exact (key _).mp i.property

theorem model (p : ConePoly 1) (ne : p ≠ 0) (hg : ∃ k, p.IsHomogeneous k) :
    MarkedModel (d := 0) p := by
  classical
  obtain ⟨k,hk⟩ := hg
  letI : Fintype ↥(zeros p) := (zeros_finite hk ne).fintype
  let r := Fintype.card ↥(zeros p)
  let t : Fin r ≃ ↥(zeros p) := (Fintype.equivFin _).symm
  let a := fun i => (t i).val
  have inj : Function.Injective a := fun _ _ e => t.injective (Subtype.ext e)
  have sub (i) : {a i} ⊆ (ambient 1).S := by
    apply singleton_subset_iff.mpr
    obtain ⟨z,nz,eq,_⟩ := (t i).property
    exact ⟨z,nz,eq⟩
  let U : Arrangement 1 r 0 :=
    ⟨(ambient 1).S,fun i => {a i},(ambient 1).compact,sub,
      fun _ => isClosed_singleton,point_axes a inj⟩
  refine ⟨1,r,U,id,fun y hy => ⟨y,hy,rfl⟩,?_⟩
  intro b h
  refine ⟨b,?_⟩
  filter_upwards [h] with y hy
  refine ⟨hy.1,hy.2.1,rfl,?_⟩
  intro off zero
  have mem : projPt (b y) ∈ zeros p := ⟨_,hy.2.1,rfl,zero⟩
  obtain ⟨i,hi⟩ := t.surjective ⟨_,mem⟩
  exact off i (congrArg Subtype.val hi.symm)
end SmallHodge.Normal.Line

namespace SmallHodge.Normal.Contact
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch Kummer SmallHodge.Padding
  SmallHodge.Descent.Projection SmallHodge.QuotientExtension Metric Complex
open scoped Topology Real
variable {d : ℕ} {U : Set (HChartSpace d)} {F : HChartSpace d → ℂ} {A : Finset (Fin d)}

lemma scalar_germ {I : Type} {f : HChartSpace d → ℂ} {F : I → HChartSpace d → ℂ}
    (s : Finset I) (op : IsOpen U) (ne : U.Nonempty) (c : ContinuousOn f U)
    (cs : ∀ i ∈ s, ContinuousOn (F i) U)
    (hit : ∀ x ∈ U, ∃ i ∈ s, f x = F i x) :
    ∃ i ∈ s, ∃ y ∈ U, f =ᶠ[𝓝 y] F i := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x,hx⟩ := ne
    obtain ⟨i,hi,_⟩ := hit x hx
    exact (Finset.notMem_empty i hi).elim
  | @insert i s out ih =>
    by_cases same : EqOn f (F i) U
    · obtain ⟨x,hx⟩ := ne
      exact ⟨i,Finset.mem_insert_self _ _,x,hx,(op.eventually_mem hx).mono (fun _ h => same h)⟩
    let V := {y ∈ U | f y ≠ F i y}
    have vo : IsOpen V := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hu := op.mem_nhds hy.1
      exact inter_mem hu (((c.continuousAt hu).sub
        ((cs i (Finset.mem_insert_self _ _)).continuousAt hu)).eventually_ne
          (sub_ne_zero.mpr hy.2) |>.mono fun z hz => sub_ne_zero.mp hz)
    have vn : V.Nonempty := by
      by_contra bad
      exact same (fun y hy => not_not.mp fun h => bad ⟨y,hy,h⟩)
    have sub : V ⊆ U := fun _ h => h.1
    have small : ∀ y ∈ V, ∃ j ∈ s, f y = F j y := by
      intro y hy
      obtain ⟨j,hj,e⟩ := hit y hy.1
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (fun h => hy.2 (h ▸ e)),e⟩
    obtain ⟨j,hj,y,hy,e⟩ := ih vo vn (c.mono sub)
      (fun j hj => (cs _ (Finset.mem_insert_of_mem hj)).mono sub) small
    exact ⟨j,Finset.mem_insert_of_mem hj,y,sub hy,e⟩

lemma one_germ {I : Type} [Fintype I] (f : I → HChartSpace d → ℂ)
    (diff : ∀ i, ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ (f i) u)
    (zero : ∀ᶠ u in 𝓝 0, ∃ i, f i u = 0) : ∃ i, ∀ᶠ u in 𝓝 0, f i u = 0 := by
  classical
  obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp ((eventually_all.mpr diff).and zero)
  let W := ball (0 : HChartSpace d) b
  have df (i) : DifferentiableOn ℂ (f i) W :=
    fun u h => ((sub h).1 i).differentiableWithinAt
  obtain ⟨i,_,y,hy,e⟩ := scalar_germ (f := 0) (F := f) Finset.univ
    (show IsOpen W from isOpen_ball) ⟨0,mem_ball_self hb⟩ continuousOn_const
    (fun i _ => (df i).continuousOn) (by
      intro y h
      obtain ⟨i,hi⟩ := (sub h).2
      exact ⟨i,Finset.mem_univ _,hi.symm⟩)
  refine ⟨i,?_⟩
  filter_upwards [isOpen_ball.eventually_mem (mem_ball_self (x := (0 : HChartSpace d)) hb)] with z hz
  exact line_identity isOpen_ball (convex_ball _ _) (df i) hy e.symm hz

lemma circle_zero (s : Slice U F 0) (df : ∀ u ∈ U, DifferentiableAt ℂ F u)
    (z : F 0 = 0) :
    ∀ᶠ u in 𝓝 0, ∃ t : ℂ, t ∈ ball (0 : ℂ) 2 ∧ F (u + t • s.v) = 0 := by
  let R (x) := (F x)⁻¹
  have diff : ∀ u ∈ U, F u ≠ 0 → DifferentiableAt ℂ R u :=
    fun u hu n => (df u hu).inv n
  have con := (s.repair_diff diff s.base).continuousAt
  have cf := (df _ (s.sub s.base)).continuousAt
  have avoid := (con.mul cf).eventually_ne (show s.repair R 0 * F 0 ≠ 1 by rw [z,mul_zero]; exact zero_ne_one)
  filter_upwards [s.op.eventually_mem s.base,avoid] with u hu bad
  by_contra! no
  let g := fun t : ℂ => R (u + t • s.v)
  have dg : ∀ t ∈ ball (0 : ℂ) 2, DifferentiableAt ℂ g t :=
    fun t ht => line_diff (diff _ (s.inside _ hu t ht) (no t ht))
  have inc : closedBall (0 : ℂ) s.r ⊆ ball 0 2 := closedBall_subset_ball s.lt
  have eq : s.repair R u = R u := by
    have h := two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty (mem_ball_self s.pos)
      (show ContinuousOn g (closedBall (0 : ℂ) s.r) from fun _ ht =>
        (dg _ (inc ht)).continuousAt.continuousWithinAt)
      (fun _ ht => dg _ (inc (ball_subset_closedBall ht.1)))
    simpa only [Slice.repair,g,sub_zero,zero_smul,add_zero] using h
  have nz : F u ≠ 0 := by simpa using no 0 (mem_ball_self (by norm_num))
  exact bad (by rw [Pi.mul_apply,eq]; exact inv_mul_cancel₀ nz)

def drop (v : HChartSpace d) (i : Fin d) (u : HChartSpace d) : HChartSpace d :=
  u - (u i / v i) • v

def probe (F : HChartSpace d → ℂ) (v : HChartSpace d) (i : Fin d) (u : HChartSpace d) : ℂ :=
  if v i = 0 then u i else F (drop v i u)

lemma probe_diff (v : HChartSpace d) (i : Fin d)
    (df : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ F u) :
    ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ (probe F v i) u := by
  by_cases n : v i = 0
  · unfold probe
    simp only [if_pos n]
    exact Eventually.of_forall fun _ => (ContinuousLinearMap.proj i :
      HChartSpace d →L[ℂ] ℂ).differentiableAt
  have d : Differentiable ℂ (drop v i) := by unfold drop; fun_prop
  have l : Tendsto (drop v i) (𝓝 0) (𝓝 0) := by
    simpa [drop] using (d 0).continuousAt.tendsto
  unfold probe
  simp only [if_neg n]
  filter_upwards [l.eventually df] with y dy
  exact dy.comp _ (d _)

lemma axis (A : Finset (Fin d)) (z : F 0 = 0)
    (ok : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ F y ∧ (off A y → F y ≠ 0)) :
    ∃ i ∈ A, ∀ᶠ y in 𝓝 0, y i = 0 → F y = 0 := by
  obtain ⟨U,hit,op,mem⟩ := _root_.mem_nhds_iff.mp ok
  have cl : (0 : HChartSpace d) ∈ closure {y | F y ≠ 0} := by
    apply _root_.mem_closure_iff.mpr
    intro V o v
    obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp ((o.inter op).mem_nhds ⟨v,mem⟩)
    obtain ⟨y,hy,off⟩ := off_around A hb
    exact ⟨y,(sub hy).1,(hit (sub hy).2).2 off⟩
  have df : ∀ y ∈ U, DifferentiableAt ℂ F y := fun _ h => (hit h).1
  obtain ⟨s⟩ := slice_exists op mem df cl
  have union : ∀ᶠ y in 𝓝 0, ∃ i : A, probe F s.v i y = 0 := by
    filter_upwards [circle_zero s df z,s.op.eventually_mem s.base] with y h hy
    obtain ⟨t,ht,zero⟩ := h
    have bad : ¬off A (y + t • s.v) := fun q => (hit (s.inside _ hy t ht)).2 q zero
    unfold off at bad
    push Not at bad
    obtain ⟨i,hi,eq⟩ := bad
    change y i + t*s.v i = 0 at eq
    refine ⟨⟨i,hi⟩,?_⟩
    change probe F s.v i y = 0
    unfold probe
    split_ifs with n
    · simpa [n] using eq
    have a : y i / s.v i = -t := (div_eq_iff n).mpr (by linear_combination eq)
    rw [drop,a,neg_smul,sub_neg_eq_add]
    exact zero
  obtain ⟨i,h⟩ := one_germ (fun i : A => probe F s.v i)
    (fun i => probe_diff _ _ (ok.mono fun _ h => h.1)) union
  refine ⟨i,i.property,?_⟩
  by_cases n : s.v i = 0
  · obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp h
    obtain ⟨y,hy,ny⟩ := off_around A hb
    exact (ny i i.property (by simpa only [Set.mem_setOf_eq,probe,if_pos n] using sub hy)).elim
  filter_upwards [h] with y hy
  intro yi
  simpa only [probe,if_neg n,drop,yi,zero_div,zero_smul,sub_zero] using hy
end SmallHodge.Normal.Contact

namespace SmallHodge.Normal.Contact
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch Kummer SmallHodge.Padding
  SmallHodge.Descent.Projection Metric
open scoped Topology
variable {d : ℕ} {F G : HChartSpace d → ℂ} {A : Finset (Fin d)} {u : HChartSpace d} {i j : Fin d}

def Vanishes (F : HChartSpace d → ℂ) (i : Fin d) : Prop :=
  ∀ᶠ y in 𝓝 0, y i = 0 → F y = 0

lemma at_point (z : F u = 0)
    (ok : ∀ᶠ y in 𝓝 u, DifferentiableAt ℂ F y ∧ (off A y → F y ≠ 0)) :
    ∃ i ∈ A, u i = 0 ∧ ∀ᶠ y in 𝓝 u, y i = 0 → F y = 0 := by
  classical
  let B := A.filter (fun i => u i = 0)
  let g : HChartSpace d → HChartSpace d := fun y => u + y
  have dg : Differentiable ℂ g := by unfold g; fun_prop
  have cg : Tendsto g (𝓝 0) (𝓝 u) := by simpa [g] using (dg 0).continuousAt.tendsto
  have regular : ∀ i, ∀ᶠ y in 𝓝 u, u i ≠ 0 → y i ≠ 0 := by
    intro i
    by_cases h : u i = 0
    · exact Eventually.of_forall fun _ n => absurd h n
    exact ((continuous_apply i).continuousAt.eventually_ne h).mono fun _ n _ => n
  have hg : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ (F ∘ g) y ∧ (off B y → (F ∘ g) y ≠ 0) := by
    filter_upwards [cg.eventually ok,cg.eventually (eventually_all.mpr regular)] with y h n
    refine ⟨h.1.comp y (dg y),fun a => h.2 ?_⟩
    intro i hi
    by_cases t : u i = 0
    · simpa only [g,Pi.add_apply,t,zero_add] using a i (Finset.mem_filter.mpr ⟨hi,t⟩)
    exact n i t
  obtain ⟨i,hi,van⟩ := axis B (F := F ∘ g) (by simpa [g] using z) hg
  obtain ⟨mi,ui⟩ := Finset.mem_filter.mp hi
  refine ⟨i,mi,ui,?_⟩
  have lim : Tendsto (fun y => y - u) (𝓝 u) (𝓝 0) := by
    have c : Continuous (fun y => y - u) := by fun_prop
    simpa using c.tendsto u
  filter_upwards [lim.eventually van] with y h
  intro a
  have e : (y-u) i = 0 := by simp [a,ui]
  simpa [g] using h e

def erase (i : Fin d) (y : HChartSpace d) : HChartSpace d :=
  fun j => if j = i then 0 else y j

lemma erase_self (a : u i = 0) : erase i u = u := by
  funext j
  by_cases h : j = i <;> simp [erase,h,a]

lemma erase_diff (i : Fin d) : Differentiable ℂ (erase i) := by
  apply differentiable_pi.mpr
  intro j
  by_cases h : j = i
  · simp only [erase,if_pos h]; exact differentiable_const _
  simp only [erase,if_neg h]
  exact (ContinuousLinearMap.proj j : HChartSpace d →L[ℂ] ℂ).differentiable

lemma propagate {b : ℝ} (hb : 0 < b) (df : DifferentiableOn ℂ F (ball 0 b))
    (hu : u ∈ ball 0 b) (a : u i = 0)
    (van : ∀ᶠ y in 𝓝 u, y i = 0 → F y = 0) : Vanishes F i := by
  have into : MapsTo (erase i) (ball 0 b) (ball 0 b) := by
    intro x hx
    apply (ball_iff hb).mpr
    intro j
    by_cases h : j = i
    · simpa [erase,h] using hb
    simpa [erase,h] using (ball_iff hb).mp hx j
  have dg := df.comp (erase_diff i).differentiableOn into
  have lim : Tendsto (erase i) (𝓝 u) (𝓝 u) := by
    simpa only [erase_self a] using (erase_diff i u).continuousAt.tendsto
  have germ : (F ∘ erase i) =ᶠ[𝓝 u] 0 := by
    filter_upwards [lim.eventually van] with y h
    exact h (by simp [erase])
  filter_upwards [isOpen_ball.eventually_mem (mem_ball_self (x := (0 : HChartSpace d)) hb)] with y hy
  intro e
  have g := line_identity isOpen_ball (convex_ball _ _) dg hu germ hy
  simpa only [Function.comp_apply,erase_self e,Pi.zero_apply] using g

lemma inter_axis (ai : i ∈ A) (aj : j ∈ A)
    (regular : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ F y ∧ (off A y → F y ≠ 0))
    (both : ∀ᶠ y in 𝓝 0, y i = 0 → y j = 0 → F y = 0) :
    Vanishes F i ∨ Vanishes F j := by
  obtain ⟨b,hb,sub⟩ := Metric.mem_nhds_iff.mp (regular.and both)
  have df : DifferentiableOn ℂ F (ball 0 b) := fun _ h => (sub h).1.1.differentiableWithinAt
  obtain ⟨v,hv,nv⟩ := off_around A hb
  let u : HChartSpace d := fun t => if t = i ∨ t = j then 0 else v t
  have hu : u ∈ ball 0 b := by
    apply (ball_iff hb).mpr
    intro a
    by_cases h : a = i ∨ a = j
    · simpa [u,h] using hb
    simpa [u,h] using (ball_iff hb).mp hv a
  have zero := (sub hu).2 (by simp [u]) (by simp [u])
  obtain ⟨l,ml,ul,van⟩ := at_point (A := A) zero
    ((isOpen_ball.eventually_mem hu).mono fun x hx => (sub hx).1)
  have axisL := propagate hb df hu ul van
  by_cases h : l = i ∨ l = j
  · rcases h with rfl|rfl
    · exact Or.inl axisL
    exact Or.inr axisL
  exact (nv l ml (by simpa [u,h] using ul)).elim
end SmallHodge.Normal.Contact

namespace SmallHodge.Normal.Contact
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent
open scoped Topology
variable {d : ℕ} {F G : HChartSpace d → ℂ} {A : Finset (Fin d)} {i j : Fin d}

def Safe (A : Finset (Fin d)) (F : HChartSpace d → ℂ) : Prop :=
  ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ F y ∧ (off A y → F y ≠ 0)

lemma compare (hi : i ∈ A) (hj : j ∈ A) (safe : Safe A (F - G))
    (p : Vanishes F i) (q : Vanishes G j) : Vanishes G i ∨ Vanishes F j := by
  have both : ∀ᶠ y in 𝓝 0, y i = 0 → y j = 0 → (F - G) y = 0 := by
    filter_upwards [p,q] with y u v
    intro a b
    rw [Pi.sub_apply,u a,v b,sub_zero]
  rcases inter_axis hi hj safe both with a|b
  · left
    filter_upwards [p,a] with y u v
    intro m
    exact (sub_eq_zero.mp (v m)).symm.trans (u m)
  right
  filter_upwards [q,b] with y u v
  intro m
  exact (sub_eq_zero.mp (v m)).trans (u m)
open Classical in
def axesOf (A : Finset (Fin d)) (F : HChartSpace d → ℂ) : Finset (Fin d) :=
  A.filter (Vanishes F)

lemma axes_mem : i ∈ axesOf A F ↔ i ∈ A ∧ Vanishes F i := by
  classical
  exact Finset.mem_filter

lemma axes_compare (s : Safe A (F - G)) : axesOf A F ⊆ axesOf A G ∨ axesOf A G ⊆ axesOf A F := by
  by_cases le : axesOf A F ⊆ axesOf A G
  · exact Or.inl le
  obtain ⟨i,h,k⟩ := Finset.not_subset.mp le
  obtain ⟨mi,vi⟩ := axes_mem.mp h
  right
  intro j hj
  obtain ⟨mj,vj⟩ := axes_mem.mp hj
  exact axes_mem.mpr ⟨mj,(compare mi mj s vi vj).resolve_left
    (fun yes => k (axes_mem.mpr ⟨mi,yes⟩))⟩

theorem common {I : Type} [Fintype I] [Nonempty I] (f : I → HChartSpace d → ℂ)
    (z : ∀ i, f i 0 = 0) (r : ∀ i, Safe A (f i))
    (s : ∀ i j, i ≠ j → Safe A (f i - f j)) :
    ∃ a ∈ A, ∀ i, Vanishes (f i) a := by
  classical
  obtain ⟨i,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset I)
    (fun i => (axesOf A (f i)).card) Finset.univ_nonempty
  obtain ⟨a,ma,va⟩ := axis A (z i) (r i)
  refine ⟨a,ma,?_⟩
  intro j
  by_cases eq : i = j
  · exact eq ▸ va
  have sub : axesOf A (f i) ⊆ axesOf A (f j) := by
    rcases axes_compare (s i j eq) with le|ge
    · exact le
    exact (Finset.eq_of_subset_of_card_le ge (least j (Finset.mem_univ j))).symm.subset
  exact (axes_mem.mp (sub (axes_mem.mpr ⟨ma,va⟩))).2
end SmallHodge.Normal.Contact

namespace SmallHodge.Normal.Contact
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent
open scoped Topology
variable {d k : ℕ} {A : Finset (Fin d)}

lemma cluster (f : Fin k → HChartSpace d → ℂ) (C : Finset (Fin k))
    (i : Fin k) (hi : i ∈ C) (many : ∃ j ∈ C, j ≠ i)
    (same : ∀ j ∈ C, f j 0 = f i 0)
    (regular : ∀ j ∈ C, ∀ l ∈ C, j ≠ l → Safe A (f j - f l)) :
    ∃ a ∈ A, ∀ᶠ y in 𝓝 0, y a = 0 → ∀ j ∈ C, f j y = f i y := by
  let B := C.erase i
  obtain ⟨j,mj,nj⟩ := many
  letI : Nonempty ↥B := ⟨⟨j,Finset.mem_erase.mpr ⟨nj,mj⟩⟩⟩
  have mem (l : B) : l.val ≠ i ∧ l.val ∈ C := Finset.mem_erase.mp l.property
  let g (j : B) := f j - f i
  have zero (j) : g j 0 = 0 := sub_eq_zero.mpr (same _ (mem j).2)
  have good (j) : Safe A (g j) := regular _ (mem j).2 _ hi (mem j).1
  have comp (j l : B) (ne : j ≠ l) : Safe A (g j - g l) := by
    rw [show g j - g l = f j - f l by unfold g; abel]
    exact regular _ (mem j).2 _ (mem l).2 (fun eq => ne (Subtype.ext eq))
  obtain ⟨a,ma,h⟩ := common g zero good comp
  refine ⟨a,ma,?_⟩
  have ev : ∀ᶠ y in 𝓝 0, ∀ j : B, y a = 0 → g j y = 0 :=
    eventually_all.mpr h
  filter_upwards [ev] with y equal
  intro ya l ml
  by_cases z : l = i
  · rw [z]
  exact sub_eq_zero.mp (equal ⟨l,Finset.mem_erase.mpr ⟨z,ml⟩⟩ ya)
end SmallHodge.Normal.Contact

namespace SmallHodge.Normal.Contact
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Ordered Metric
open scoped Topology
variable {n m d : ℕ} {S Y : Set (HSpace n)} {f g : HSpace n → HSpace m}

lemma at_chart (h : Lifted S f) (sub : Y ⊆ S) (P : LiftChart Y d)
    {x} (hx : x ∈ P.U) :
    ∃ l : HChartSpace d → HomVec m,
      ∀ᶠ u in 𝓝 x, DifferentiableAt ℂ l u ∧ l u ≠ 0 ∧
        projPt (l u) = f (projPt (P.g u)) := by
  let a (u : HChartSpace d) := u+x
  let b (u : HChartSpace d) := u-x
  have da : Differentiable ℂ a := by unfold a; fun_prop
  have db : Differentiable ℂ b := by unfold b; fun_prop
  have lim : Tendsto a (𝓝 0) (𝓝 x) := by simpa [a] using (da 0).continuousAt.tendsto
  have lim' : Tendsto b (𝓝 x) (𝓝 0) := by simpa [b] using (db x).continuousAt.tendsto
  have ok : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ (P.g ∘ a) u ∧
      P.g (a u) ≠ 0 ∧ projPt (P.g (a u)) ∈ S := by
    filter_upwards [lim.eventually (P.lift.1.eventually_mem hx)] with u hu
    exact ⟨(P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hu)).comp _ (da _),
      (P.lift.2.2 _ hu).1,sub (P.lift.2.2 _ hu).2⟩
  obtain ⟨L,hL⟩ := h _ (P.g ∘ a) ok
  refine ⟨L ∘ b,?_⟩
  filter_upwards [lim'.eventually hL] with u h
  exact ⟨h.1.comp _ (db _),h.2.1,by simpa [a,b] using h.2.2⟩

def Agree (Y : Set (HSpace n)) (f g : HSpace n → HSpace m) (p : HSpace n) : Prop :=
  ∀ᶠ y in 𝓝 p, y ∈ Y → f y = g y

lemma agree_open : IsOpen {p | Agree Y f g p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact (show ∀ᶠ y in 𝓝 x, y ∈ Y → f y = g y from hx).eventually_nhds
set_option maxHeartbeats 600000 in
theorem agree_closed (closed : IsClosed Y) (sub : Y ⊆ S) (ch : HasCharts Y d)
    (hf : Lifted S f) (hg : Lifted S g) : IsClosed (Y ∩ {p | Agree Y f g p}) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hy : x ∈ Y := closure_minimal inter_subset_left closed hx
  obtain ⟨P,mem⟩ := ch x hy
  obtain ⟨hu,eq⟩ := P.coordinate ⟨hy,mem⟩
  obtain ⟨F,a⟩ := at_chart hf sub P hu
  obtain ⟨G,b⟩ := at_chart hg sub P hu
  obtain ⟨ρ,hr,hit⟩ := Metric.mem_nhds_iff.mp ((P.lift.1.eventually_mem hu).and (a.and b))
  let V := ball (P.h x) ρ
  have ins : V ⊆ P.U := fun _ h => (hit h).1
  obtain ⟨W,op,im⟩ := P.relative_open isOpen_ball ins
  have xw : x ∈ W :=
    (im.subset (show x ∈ (fun u => projPt (P.g u)) '' V from ⟨_,mem_ball_self hr,eq⟩)).2
  obtain ⟨y,yw,yy,yh⟩ := _root_.mem_closure_iff.mp hx W op xw
  obtain ⟨u,uv,eu⟩ := im.symm.subset (show y ∈ Y ∩ W from ⟨yy,yw⟩)
  have lim : Tendsto (fun z => projPt (P.g z)) (𝓝 u) (𝓝 y) := by
    have h := (P.smooth (ins uv)).continuousAt.tendsto
    change projPt (P.g u) = y at eu
    rwa [eu] at h
  have germ : (fun z => projPt (F z)) =ᶠ[𝓝 u] fun z => projPt (G z) := by
    filter_upwards [isOpen_ball.eventually_mem uv,lim.eventually (show Agree Y f g y from yh)] with z hz h
    exact (hit hz).2.1.2.2.trans ((h (P.lift.2.2 _ (ins hz)).2).trans (hit hz).2.2.2.2.symm)
  have eqn := projective_identity isOpen_ball (convex_ball _ _)
    (h := F) (g := G) (fun _ t => (hit t).2.1.1.differentiableWithinAt)
    (fun _ t => (hit t).2.2.1.differentiableWithinAt) (fun _ t => (hit t).2.1.2.1)
    (fun _ t => (hit t).2.2.2.1) uv germ
  refine ⟨hy,?_⟩
  change Agree Y f g x
  filter_upwards [op.eventually_mem xw] with z zw
  intro zy
  obtain ⟨v,hv,rfl⟩ := im.symm.subset (show z ∈ Y ∩ W from ⟨zy,zw⟩)
  exact (hit hv).2.1.2.2.symm.trans ((eqn v hv).trans (hit hv).2.2.2.2)

theorem propagate_mark (closed : IsClosed Y) (conn : IsPreconnected Y) (sub : Y ⊆ S)
    (ch : HasCharts Y d) (hf : Lifted S f) (hg : Lifted S g) {x}
    (mx : x ∈ Y) (same : Agree Y f g x) : EqOn f g Y := by
  let V := {p | Agree Y f g p}
  have cl : IsClosed (Y ∩ V) := agree_closed closed sub ch hf hg
  intro p hp
  have h : p ∈ V := by
    by_contra n
    have inU : Y ⊆ V ∪ (Y ∩ V)ᶜ := fun y _ => by
      by_cases a : y ∈ V
      · exact Or.inl a
      exact Or.inr fun h => a h.2
    obtain ⟨y,hy,a,b⟩ := conn V (Y ∩ V)ᶜ agree_open cl.isOpen_compl inU ⟨x,mx,same⟩
      ⟨p,hp,fun t => n t.2⟩
    exact b ⟨hy,a⟩
  exact (show ∀ᶠ q in 𝓝 p, q ∈ Y → f q = g q from h).self_of_nhds hp
end SmallHodge.Normal.Contact

namespace SmallHodge.Normal.Contact
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Ordered SmallHodge.Normal.Kummer Metric
open scoped Topology
variable {n m d k r : ℕ} {T : Arrangement n r d} {x : HSpace n}
  {f g : HSpace n → HSpace m}

def coords (E : Axial T.B T.Y (d+1) x) := Finset.univ.image E.pos

lemma AxialOff (E : Axial T.B T.Y (d+1) x) :
    ∀ᶠ y in 𝓝 0, off (coords E) y → ∀ a, projPt (E.P.g y) ∉ T.Y a := by
  filter_upwards [E.criterion] with y h
  intro clear a h'
  obtain ⟨i,_,zero⟩ := (h a).mp h'
  exact clear (E.pos i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) zero

lemma near_mark (E : Axial T.B T.Y (d+1) x) (a : E.A)
    (same : ∀ᶠ y in 𝓝 0, y (E.pos a) = 0 → f (projPt (E.P.g y)) = g (projPt (E.P.g y))) :
    Agree (T.Y a) f g x := by
  obtain ⟨V,sub,op,mem⟩ := _root_.mem_nhds_iff.mp
    ((E.P.lift.1.eventually_mem E.mem).and (E.criterion.and same))
  obtain ⟨W,ow,im⟩ := E.P.relative_open op (fun _ hy => (sub hy).1)
  have hw : x ∈ W := (im.subset ⟨0,mem,E.atp⟩).2
  filter_upwards [ow.eventually_mem hw] with p hp
  intro h
  obtain ⟨y,hy,rfl⟩ := im.symm.subset ⟨T.sub _ h,hp⟩
  obtain ⟨b,eq,z⟩ := ((sub hy).2.1 _).mp h
  have ba : b = a := Subtype.ext eq
  exact (sub hy).2.2 (by rw [← ba]; exact z)
end SmallHodge.Normal.Contact

namespace SmallHodge.Normal.Contact
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Ordered SmallHodge.Normal.Kummer Metric
open scoped Topology
variable {n m d k r : ℕ} {T : Arrangement n r d} {x : HSpace n}
  {s : Fin k → HSpace n → HSpace m} {i j : Fin k}

def groupAt (s : Fin k → HSpace n → HSpace m) (x : HSpace n) (i : Fin k) :=
  Finset.univ.filter fun j => s j x = s i x

lemma mem_group : j ∈ groupAt s x i ↔ s j x = s i x := by simp [groupAt]

lemma largest (s : Fin k → HSpace n → HSpace m) (i : Fin k) {B : Set (HSpace n)}
    (live : B.Nonempty) :
    ∃ y ∈ B, ∀ z ∈ B, (groupAt s z i).card ≤ (groupAt s y i).card := by
  classical
  let W := Finset.univ.filter fun C : Finset (Fin k) => ∃ x ∈ B, groupAt s x i = C
  have mem (x) (hx : x ∈ B) : groupAt s x i ∈ W := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩
  obtain ⟨x,hx⟩ := live
  obtain ⟨C,hC,maxC⟩ := Finset.exists_max_image W Finset.card ⟨_,mem x hx⟩
  obtain ⟨y,hy,rfl⟩ := (Finset.mem_filter.mp hC).2
  exact ⟨y,hy,fun z hz => maxC _ (mem z hz)⟩

def Clustered (T : Arrangement n r d) (s : Fin k → HSpace n → HSpace m) : Prop :=
  (∀ i, Lifted T.B (s i)) ∧
  ∀ x ∈ T.B, ∀ i, ∃ (E : Axial T.B T.Y (d+1) x) (f : Fin k → HChartSpace (d+1) → ℂ),
    (∀ j ∈ groupAt s x i, f j 0 = f i 0) ∧
    (∀ j ∈ groupAt s x i, ∀ l ∈ groupAt s x i, j ≠ l →
      Safe (coords (T := T) E) (f j - f l)) ∧
    (∀ᶠ u in 𝓝 0, ∀ j ∈ groupAt s x i, f j u = f i u →
      s j (projPt (E.P.g u)) = s i (projPt (E.P.g u)))

theorem Clustered.locate (h : Clustered T s) (conn : ∀ a, IsPreconnected (T.Y a))
    (hx : x ∈ T.B) (many : ∃ j ∈ groupAt s x i, j ≠ i) :
    ∃ a, x ∈ T.Y a ∧ ∀ y ∈ T.Y a, groupAt s x i ⊆ groupAt s y i := by
  obtain ⟨E,f,z,good,eq⟩ := h.2 _ hx i
  obtain ⟨a,ha,center⟩ := cluster f _ i (mem_group.mpr rfl) many z good
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ha
  have m : x ∈ T.Y l.val := (E.active _).mp l.property
  refine ⟨l,m,?_⟩
  intro y hy j hj
  refine mem_group.mpr (propagate_mark (T.cl _) (conn _) (T.sub _) (T.charts _)
    (h.1 j) (h.1 i) m (near_mark (T := T) E l ?_) hy)
  filter_upwards [center,eq] with u cu eu
  exact fun zero => eu j hj (cu zero j hj)

theorem Clustered.center (h : Clustered T s) (conn : ∀ a, IsPreconnected (T.Y a))
    (hx : x ∈ T.B) (ne : j ≠ i) (col : s j x = s i x) :
    ∃ (y : HSpace n) (a : Fin r), y ∈ T.Y a ∧
      (∃ j ∈ groupAt s y i, j ≠ i) ∧
      ∀ z ∈ T.Y a, groupAt s z i = groupAt s y i := by
  obtain ⟨y,hy,hu⟩ := largest s i (B := T.B) ⟨x,hx⟩
  have many : ∃ j ∈ groupAt s y i, j ≠ i := by
    by_contra! no
    have low : groupAt s y i ⊆ {i} := fun j hj => Finset.mem_singleton.mpr (no j hj)
    have high : {i,j} ⊆ groupAt s x i := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|hh
      · exact mem_group.mpr rfl
      rw [Finset.mem_singleton.mp hh]
      exact mem_group.mpr col
    have contra := (Finset.card_le_card high).trans ((hu _ hx).trans (Finset.card_le_card low))
    simp [Ne.symm ne] at contra
  obtain ⟨a,ha,inc⟩ := h.locate conn hy many
  exact ⟨y,a,ha,many,fun z hz =>
    (Finset.eq_of_subset_of_card_le (inc _ hz) (hu _ (T.sub _ hz))).symm⟩
end SmallHodge.Normal.Contact

namespace SmallHodge.Normal.Ordered
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer Metric
open scoped Topology
variable {n m d k r : ℕ}
open Classical in
def repr (q : HSpace m) : HomVec m :=
  if h : ∃ z : HomVec m, z ≠ 0 ∧ projPt z = q then h.choose else 0

lemma repr_eq {q : HSpace m} {v : HomVec m} (nz : v ≠ 0) (eq : projPt v = q) :
    repr q ≠ 0 ∧ projPt (repr q) = q := by
  have h : ∃ z : HomVec m, z ≠ 0 ∧ projPt z = q := ⟨v,nz,eq⟩
  rw [repr,dif_pos h]
  exact h.choose_spec

def valueAt (k : ℕ) (j : Fin m) (v : HomVec (k+m)) : HomVec (k+1) :=
  front (list k m v j) (head k m v)

def labels (k : ℕ) (q : HSpace n → HSpace (k+m)) (j : Fin m) (x : HSpace n) :=
  projPt (valueAt k j (repr (q x)))

lemma labels_value {q : HSpace n → HSpace (k+m)} (j : Fin m) {x : HSpace n}
    {v : HomVec (k+m)} (nz : v ≠ 0) (eq : projPt v = q x) :
    labels k q j x = projPt (valueAt k j v) := by
  obtain ⟨a,e⟩ := repr_eq nz eq
  obtain ⟨c,nc,sc⟩ := Facts.exists_smul_of_projPt_eq a nz (e.trans eq.symm)
  unfold labels valueAt
  rw [sc,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,front_scale,projPt_smul _ nc]

lemma front_unique {a b : ℂ} {z : HomVec k} (nz : z ≠ 0)
    (e : projPt (front a z) = projPt (front b z)) : a = b := by
  obtain ⟨t,_,et⟩ := Facts.exists_smul_of_projPt_eq (front_ne _ nz) (front_ne _ nz) e
  rw [← front_scale] at et
  obtain ⟨ea,ez⟩ := front_inj et
  obtain ⟨i,ni⟩ := Function.ne_iff.mp nz
  have r : 1 = t := mul_right_cancel₀ (show z i ≠ 0 from ni)
    ((one_mul _).trans (congrFun ez i))
  rw [← r,one_mul] at ea
  exact ea
variable {T : Arrangement n r d} {p : ConePoly ((d+1)+1)} {f : HSpace n → HSpace (d+1)}
  {q : HSpace n → HSpace (d+1+p.totalDegree)}
end SmallHodge.Normal.Ordered

namespace SmallHodge.Normal.Clean
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Descent.Projection MvPolynomial
open scoped Topology
variable {n m d k : ℕ} {p q : ConePoly n}

lemma divisibility (free : Squarefree p)
    (ev : ∀ z : HomVec n, eval z p = 0 → eval z q = 0) : p ∣ q := by
  let I := Ideal.span ({p} : Set (ConePoly n))
  have h : q ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    exact ev z (hz p (Ideal.subset_span (mem_singleton p)))
  rw [vanishingIdeal_zeroLocus_eq_radical] at h
  obtain ⟨r,h⟩ := h
  exact free.isRadical r q (Ideal.mem_span_singleton.mp h)

theorem square_hom (free : Squarefree p) (e : q ∣ p^m) (f : p ∣ q)
    (hom : q.IsHomogeneous k) : p.IsHomogeneous p.totalDegree := by
  have step (i : ℕ) : p ∣ homogeneousComponent i p := by
    apply divisibility free
    intro z hz
    have hq : eval z q = 0 := by
      obtain ⟨a,ha⟩ := f
      rw [ha,map_mul,hz,zero_mul]
    have vanish : line z p = 0 := by
      apply (line_zero _ _).mpr
      intro c _
      have a := map_dvd (eval (c • z)) e
      rw [Facts.eval_smul hom,hq,mul_zero,map_pow,zero_dvd_iff] at a
      exact Classical.byContradiction fun bad => (pow_ne_zero _ bad) a
    rw [← line_coeff,vanish,Polynomial.coeff_zero]
  have eq : p = homogeneousComponent p.totalDegree p := by
    calc
      p = ∑ i ∈ Finset.range (p.totalDegree+1), homogeneousComponent i p :=
        (sum_homogeneousComponent p).symm
      _ = homogeneousComponent p.totalDegree p := by
        apply Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _))
        intro i hi ne
        by_contra nz
        have le := totalDegree_le_of_dvd_of_isDomain (step i) nz
        have bound := (homogeneousComponent_isHomogeneous i p).totalDegree_le
        rw [Finset.mem_range] at hi
        omega
  have h := homogeneousComponent_isHomogeneous p.totalDegree p
  rwa [← eq] at h

theorem reduced (ne : q ≠ 0) (hom : q.IsHomogeneous k) :
    ∃ p : ConePoly n, p ≠ 0 ∧ Squarefree p ∧ p.IsHomogeneous p.totalDegree ∧
      ∀ z : HomVec n, eval z q = 0 ↔ eval z p = 0 := by
  obtain ⟨p,m,free,dv,pow⟩ := exists_squarefree_dvd_pow_of_ne_zero ne
  have np : p ≠ 0 := fun h => ne (zero_dvd_iff.mp (h ▸ dv))
  refine ⟨p,np,free,square_hom free pow dv hom,?_⟩
  intro z
  constructor
  · intro h
    have a := map_dvd (eval z) pow
    rw [h,map_pow,zero_dvd_iff] at a
    exact Classical.byContradiction fun n => pow_ne_zero _ n a
  intro h
  have a := map_dvd (eval z) dv
  rw [h,zero_dvd_iff] at a
  exact a
end SmallHodge.Normal.Clean

namespace SmallHodge.Normal.Clean
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Descent.Projection
open scoped Topology nonZeroDivisors

lemma mapped {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (e : R ≃ₐ[ℂ] S) {x : R} (h : Squarefree x) : Squarefree (e x) := by
  intro y d
  have b := map_dvd e.symm d
  rw [map_mul,AlgEquiv.symm_apply_apply] at b
  simpa only [AlgEquiv.apply_symm_apply] using (h _ b).map e

lemma fraction_square {R K : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    [Field K] [Algebra R K] [IsFractionRing R K] {p : Polynomial R}
    (mon : p.Monic) (sf : Squarefree p) :
    Squarefree (p.map (algebraMap R K)) := by
  apply IsRadical.squarefree (mon.map (algebraMap R K)).ne_zero
  intro n y d
  let u := IsLocalization.integerNormalization R⁰ y
  obtain ⟨b,hb,(eq : u.map (algebraMap R K) = _)⟩ :=
    IsLocalization.integerNormalization_spec R⁰ y
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at eq
  have bn : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero hb)
  have unit : IsUnit (Polynomial.C (algebraMap R K b)) := (isUnit_iff_ne_zero.mpr bn).map Polynomial.C
  have rel : p ∣ u^n := by
    apply mon.isPrimitive.dvd_of_fraction_map_dvd_fraction_map (K := K)
    rw [Polynomial.map_pow,eq,mul_pow]
    exact dvd_mul_of_dvd_right d _
  have big := (mon.isPrimitive.dvd_iff_fraction_map_dvd_fraction_map K).mp
    (sf.isRadical n u rel)
  rw [eq] at big
  exact unit.dvd_mul_left.mp big

lemma square_good {k : ℕ} {p : ConePoly (k+1)} (free : Squarefree p)
    (hom : p.IsHomogeneous p.totalDegree) (mon : (splitVar k p).Monic) : Good p := by
  let K := FractionRing (ConePoly k)
  let f := algebraMap (ConePoly k) K
  have sq : Squarefree ((splitVar k p).map f) :=
    fraction_square mon (mapped (splitVar k) free)
  have sep := PerfectField.separable_iff_squarefree.mpr sq
  have u := (Polynomial.isUnit_resultant_iff_isCoprime (mon.map f)).mpr sep
  refine ⟨hom,mon,?_⟩
  intro bad
  exact u.ne_zero (by rw [← resultant_map f mon,bad,map_zero])
end SmallHodge.Normal.Clean

namespace SmallHodge.Normal.Clean
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Descent.Projection MvPolynomial
open scoped Topology
variable {k : ℕ} {p : ConePoly (k+1)}

lemma avoids_tail (hg : p.IsHomogeneous p.totalDegree)
    (ne : eval (front 1 (0 : HomVec k)) p ≠ 0) : Avoids (locus p) (tails k) := by
  intro z hz zero
  have e : z = (z 0) • front 1 (0 : HomVec k) := by
    rw [← front_scale,mul_one,smul_zero]
    rw [rows_tails] at zero
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [front,Fin.cons_succ]
      exact congrFun zero j
  have c : z 0 ≠ 0 := fun h => hz.1 (e.trans (by rw [h,zero_smul]))
  obtain ⟨w,nw,eq,v⟩ := hz.2
  obtain ⟨a,_,sc⟩ := Facts.exists_smul_of_projPt_eq hz.1 nw eq.symm
  have atz : eval z p = 0 := by rw [sc,Facts.eval_smul hg,v,mul_zero]
  rw [e,Facts.eval_smul hg] at atz
  exact mul_ne_zero (pow_ne_zero _ c) ne atz

lemma head_unit (free : Squarefree p) (hom : p.IsHomogeneous p.totalDegree)
    (ne : eval (front 1 (0 : HomVec k)) p ≠ 0) :
    IsUnit (splitVar k p).leadingCoeff := by
  obtain ⟨q,mq,vq⟩ := integral_head (alg_locus hom) (avoids_tail hom ne)
  have dv : p ∣ (splitVar k).symm (q * Polynomial.X) := by
    apply divisibility free
    intro z zero
    by_cases nz : z = 0
    · rw [nz,unsplit_eval,Polynomial.eval₂_mul,Polynomial.eval₂_X,Pi.zero_apply,mul_zero]
    have mem : z ∈ coneOf (locus p) := ⟨nz,z,nz,rfl,zero⟩
    rw [map_mul,map_mul,vanish_iff.mp vq z mem,zero_mul]
  have h := map_dvd (splitVar k) dv
  rw [AlgEquiv.apply_symm_apply] at h
  obtain ⟨b,eq⟩ := h
  have e := (mq.mul Polynomial.monic_X).leadingCoeff
  rw [eq,Polynomial.leadingCoeff_mul] at e
  exact isUnit_of_mul_isUnit_left
    (show IsUnit ((splitVar k p).leadingCoeff * b.leadingCoeff) by rw [e]; exact isUnit_one)

lemma normal_monic (free : Squarefree p) (hom : p.IsHomogeneous p.totalDegree)
    (ne : eval (front 1 (0 : HomVec k)) p ≠ 0) :
    ∃ q : ConePoly (k+1), Good q ∧ ∀ z, eval z p = 0 ↔ eval z q = 0 := by
  obtain ⟨u,eu⟩ := head_unit free hom ne
  let a : ConePoly (k+1) := (splitVar k).symm (Polynomial.C (↑u⁻¹ : ConePoly k))
  have unit : IsUnit a := ((u⁻¹).isUnit.map Polynomial.C).map (splitVar k).symm
  have dv : a*p ∣ p := by
    exact unit.mul_left_dvd.mpr dvd_rfl
  have vd : p ∣ a*p := dvd_mul_left _ _
  have sf := Squarefree.squarefree_of_dvd dv free
  have hg := square_hom (m := 1) sf (by rw [pow_one]; exact vd) dv hom
  have mon : (splitVar k (a*p)).Monic := by
    rw [map_mul,show splitVar k a = Polynomial.C (↑u⁻¹ : ConePoly k) from
      (splitVar k).apply_symm_apply _]
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [← eu,Units.inv_mul]
  refine ⟨a*p,square_good sf hg mon,?_⟩
  intro z
  rw [map_mul,mul_eq_zero,or_iff_right (unit.map (eval z)).ne_zero]
end SmallHodge.Normal.Clean

namespace SmallHodge.Normal.Clean
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Descent.Projection MvPolynomial SmallHodge.Normal.Kummer
open scoped Topology
variable {k n l : ℕ} {D : ConePoly (k+1)} {w z : HomVec (k+1)}

def pole (k : ℕ) := front 1 (0 : HomVec k)

lemma pole_head : pole k 0 = 1 := rfl

theorem direction (ne : D ≠ 0) :
    ∃ w : HomVec (k+1), w 0 ≠ 0 ∧ eval w D ≠ 0 := by
  by_contra! no
  have ev : (fun x => eval x D) =ᶠ[𝓝 (pole k)] 0 := by
    have hn : pole k 0 ≠ 0 := one_ne_zero
    filter_upwards [(continuous_apply 0).continuousAt.eventually_ne hn] with y hy
    exact no y hy
  have h := line_identity isOpen_univ convex_univ
    (differentiable_eval (g := id) differentiableOn_id D) (mem_univ (pole k)) ev
  exact ne (MvPolynomial.funext fun z => (h (mem_univ z)).trans (map_zero _).symm)

def shift (w : HomVec (k+1)) : MatrixRows (k+1) (k+1) :=
  fun j i => (if i = j then 1 else 0) + (if i = 0 then w j - pole k j else 0)

lemma shift_apply (w z : HomVec (k+1)) :
    SupportDimension.rows (shift w) z = z + (z 0) • (w - pole k) := by
  funext j
  simp [SupportDimension.rows,shift,add_mul,ite_mul,Finset.sum_add_distrib]
  exact mul_comm _ _

lemma shift_pole (w : HomVec (k+1)) : SupportDimension.rows (shift w) (pole k) = w := by
  rw [shift_apply,pole_head,one_smul]
  abel

lemma shift_zero (w : HomVec (k+1)) : SupportDimension.rows (shift w) 0 = 0 := by
  simp [shift_apply]

lemma shift_ne (hw : w 0 ≠ 0) (nz : z ≠ 0) : SupportDimension.rows (shift w) z ≠ 0 := by
  rw [shift_apply]
  intro zero
  have h := congrFun zero 0
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,pole_head,Pi.zero_apply] at h
  have a : z 0 * w 0 = 0 := by linear_combination h
  rw [(mul_eq_zero.mp a).resolve_right hw,zero_smul,add_zero] at zero
  exact nz zero

lemma shift_onto (hw : w 0 ≠ 0) (v : HomVec (k+1)) : ∃ z, SupportDimension.rows (shift w) z = v := by
  let z := v - (v 0 / w 0) • (w - pole k)
  have h : z 0 = v 0 / w 0 := by
    simp only [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pole_head]
    field_simp
    <;> ring
  exact ⟨z,by rw [shift_apply,h]; exact sub_add_cancel _ _⟩

lemma shift_diff (w : HomVec (k+1)) :
    Differentiable ℂ (fun v => SupportDimension.rows (shift w) v) := by
  simp only [shift_apply]
  exact differentiable_id.add ((ContinuousLinearMap.proj 0 :
    HomVec (k+1) →L[ℂ] ℂ).differentiable.smul (differentiable_const _))

def send (w : HomVec (k+1)) (p : HSpace (k+1)) :=
  projPt (SupportDimension.rows (shift w) (Ordered.repr p))

lemma send_proj (w : HomVec (k+1)) (nz : z ≠ 0) :
    send w (projPt z) = projPt (SupportDimension.rows (shift w) z) := by
  obtain ⟨n,e⟩ := Ordered.repr_eq nz rfl
  obtain ⟨c,nc,sc⟩ := Facts.exists_smul_of_projPt_eq n nz e
  rw [send,sc,rows_smul,projPt_smul _ nc]

lemma transfer {q : ConePoly (k+1)} (hw : w 0 ≠ 0)
    (ev : ∀ z, eval z (pull (shift w) D) = 0 ↔ eval z q = 0)
    (h : MarkedModel q) : MarkedModel D := by
  obtain ⟨n,r,T,f,hit,a⟩ := h
  refine ⟨n,r,T,send w ∘ f,?_,?_⟩
  · rintro _ ⟨v,nv,rfl⟩
    obtain ⟨z,ez⟩ := shift_onto hw v
    have nz : z ≠ 0 := by
      intro bad
      rw [bad,shift_zero] at ez
      exact nv ez.symm
    obtain ⟨x,hx,ex⟩ := hit (show projPt z ∈ (ambient (k+1)).S from ⟨_,nz,rfl⟩)
    exact ⟨x,hx,by rw [Function.comp_apply,ex,send_proj w nz,ez]⟩
  intro b hb
  obtain ⟨g,hg⟩ := a b hb
  refine ⟨fun u => SupportDimension.rows (shift w) (g u),?_⟩
  filter_upwards [hg] with y hy
  refine ⟨(shift_diff w _).comp y hy.1,shift_ne hw hy.2.1,?_,?_⟩
  · rw [Function.comp_apply,← hy.2.2.1,send_proj w hy.2.1]
  intro off bad
  exact hy.2.2.2 off ((ev _).mp (by rw [pull_eval]; exact bad))

theorem prepare (D : ConePoly (k+1)) (ne : D ≠ 0) (h : ∃ j, D.IsHomogeneous j) :
    ∃ p : ConePoly (k+1), Good p ∧ (MarkedModel p → MarkedModel D) := by
  obtain ⟨v,nv,ev⟩ := direction ne
  obtain ⟨j,hg⟩ := h
  have q0 : eval (pole k) (pull (shift v) D) ≠ 0 := by rw [pull_eval,shift_pole]; exact ev
  have neq : pull (shift v) D ≠ 0 := by intro z; exact q0 (by rw [z,map_zero])
  obtain ⟨q,_,free,hom,eq⟩ := reduced neq (pull_hom _ hg)
  obtain ⟨p,good,atp⟩ := normal_monic free hom (mt (eq (pole k)).mpr q0)
  exact ⟨p,good,transfer nv (fun z => (eq z).trans (atp z))⟩
end SmallHodge.Normal.Clean

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Descent.Projection MvPolynomial SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered

def SeparateSections : Prop :=
  ∀ (d : ℕ) (p : ConePoly ((d+1)+1)), Good p → GlobalModel p → MarkedModel p

theorem SeparateSections.all (h : SeparateSections) : MarkedAll := by
  intro k
  induction k with
  | zero => exact Line.model
  | succ d ih =>
    intro D ne hg
    obtain ⟨p,hp,transfer⟩ := Clean.prepare D ne hg
    have cover := ih (discriminant p) hp.2.2 ⟨_,hp.discriminant_hom⟩
    exact transfer (h d p hp (global_model hp cover))

theorem SeparateSections.powers (h : SeparateSections) : PowerBases :=
  h.all.power
end SmallHodge.Normal

namespace SmallHodge.Normal.Ordered
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer Metric
open scoped Topology
variable {n m d r : ℕ} {T : Arrangement n r d} {p : ConePoly ((d+1)+1)}
  {f : HSpace n → HSpace (d+1)} {q : HSpace n → HSpace (d+1+p.totalDegree)}

theorem Lifted.on_arrangement {u : HSpace n → HSpace m}
    (h : Lifted T.B u) : ContinuousOn u T.B := by
  intro x hx
  obtain ⟨E⟩ := T.atlas x hx
  obtain ⟨g,hg⟩ := at_chart h (Subset.rfl : T.B ⊆ T.B) E.P E.mem
  obtain ⟨H,at0,back,eq⟩ := local_chart_inverse E.P E.mem
  rw [E.atp] at at0 back
  have lim : Tendsto H (𝓝 x) (𝓝 0) := by
    simpa only [at0] using back.self_of_nhds.1.continuousAt.tendsto
  have z := hg.self_of_nhds
  have seq := ((proj_smooth z.2.1).continuousAt.tendsto.comp
    z.1.continuousAt.tendsto).comp lim
  have v : projPt (g 0) = u x := z.2.2.trans (congrArg u E.atp)
  rw [v] at seq
  refine (seq.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, back.filter_mono nhdsWithin_le_nhds,
    (lim.eventually hg).filter_mono nhdsWithin_le_nhds] with y hy b a
  exact a.2.2.trans (congrArg u (b.2 hy))

theorem Global.lifted_tail (h : Global T p f q) (hp : Good p) : Lifted T.B f := by
  intro k b hb
  obtain ⟨v,hv⟩ := h.2.1 k b hb
  refine ⟨head (d+1) p.totalDegree ∘ v,?_⟩
  filter_upwards [hb,hv] with y hy a
  have mem := (h.2.2 _ hy.2.2).1
  rw [← a.2.2] at mem
  have good := datum hp a.2.1 mem
  exact ⟨(head _ _).differentiableAt.comp _ a.1,good.1,good.2.1⟩
end SmallHodge.Normal.Ordered

namespace SmallHodge.Normal.Pencil
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered Metric
open scoped Topology
variable {n k m d r : ℕ} {T : Arrangement n r d} {f : HSpace n → HSpace k}
  {x : HSpace n} {w : HomVec (k+1)}

def tail (w : HomVec (k+1)) : HomVec k := fun j => w j.succ

lemma tail_front (a : ℂ) (z : HomVec k) : tail (front a z) = z :=
  by
  funext j
  simp [front,tail]

lemma front_tail (w : HomVec (k+1)) : front (w 0) (tail w) = w := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cons_succ _ _ j

lemma tail_smul (a : ℂ) (w : HomVec (k+1)) : tail (a • w) = a • tail w := rfl

lemma tail_cont : Continuous (tail (k := k)) :=
  continuous_pi fun i => continuous_apply i.succ

def Aligned (f : HSpace n → HSpace k) (x : HSpace n) (w : HomVec (k+1)) : Prop :=
  tail w = 0 ∨ projPt (tail w) = f x

def units (T : Arrangement n r d) (f : HSpace n → HSpace k) :=
  {p : HSpace n × HomVec (k+1) | p.1 ∈ T.B ∧ ‖p.2‖ = 1 ∧ Aligned f p.1 p.2}

def points (T : Arrangement n r d) (f : HSpace n → HSpace k) (e : SegreIndex n (k+1) m) :=
  {p | ∃ (x : HSpace n) (w : HomVec (k+1)), x ∈ T.B ∧ w ≠ 0 ∧
    Aligned f x w ∧ p = kron e (x,projPt w)}

theorem closed_units (hf : ContinuousOn f T.B) : IsClosed (units T f) := by
  apply IsSeqClosed.isClosed
  rintro t ⟨x,w⟩ ht lim
  have dx : Tendsto (fun i => (t i).1) atTop (𝓝 x) := lim.fst_nhds
  have dw : Tendsto (fun i => (t i).2) atTop (𝓝 w) := lim.snd_nhds
  have ins : ∀ᶠ i in atTop, (t i).1 ∈ T.B := Eventually.of_forall fun i => (ht i).1
  have hx := T.cp.isClosed.mem_of_tendsto dx ins
  have hw : ‖w‖ = 1 := tendsto_nhds_unique dw.norm (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (ht i).2.1.symm))
  refine ⟨hx,hw,?_⟩
  by_cases h : tail w = 0
  · exact Or.inl h
  have dt := (tail_cont.tendsto w).comp dw
  have df := (hf _ hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨dx,ins⟩)
  right
  apply tendsto_nhds_unique ((proj_smooth h).continuousAt.tendsto.comp dt)
  refine df.congr' ?_
  filter_upwards [dt.eventually_ne h] with i hi
  exact ((ht i).2.2.resolve_left hi).symm

theorem compact_units (hf : ContinuousOn f T.B) : IsCompact (units T f) := by
  refine (T.cp.prod (isCompact_sphere (0 : HomVec (k+1)) 1)).of_isClosed_subset
    (closed_units hf) ?_
  rintro ⟨x,w⟩ ⟨hx,hw,_⟩
  exact ⟨hx,by rwa [mem_sphere,dist_zero_right]⟩
variable (e : SegreIndex n (k+1) m)

theorem compact_points (hf : ContinuousOn f T.B) : IsCompact (points T f e) := by
  let C (p : HSpace n × HomVec (k+1)) := kron e (p.1,projPt p.2)
  have cont : ContinuousOn C (units T f) := by
    rintro ⟨x,w⟩ ⟨hx,hw,_⟩
    have h₁ : ContinuousAt (fun t : HSpace n × HomVec (k+1) => t.1) (x,w) :=
      continuous_fst.continuousAt
    have h₂ : ContinuousAt (fun t : HSpace n × HomVec (k+1) => projPt t.2) (x,w) :=
      (proj_smooth (one_norm_ne hw)).continuousAt.comp continuous_snd.continuousAt
    exact ((kron e).continuous.continuousAt.comp (h₁.prodMk h₂)).continuousWithinAt
  have eq : C '' units T f = points T f e := by
    ext p
    constructor
    · rintro ⟨⟨x,w⟩,⟨hx,hw,al⟩,rfl⟩
      exact ⟨x,w,hx,one_norm_ne hw,al,rfl⟩
    rintro ⟨x,w,hx,nw,al,rfl⟩
    obtain ⟨a,na,ha⟩ := unit_factor nw
    refine ⟨(x,a • w),⟨hx,ha,?_⟩,?_⟩
    · change Aligned f x (a • w)
      unfold Aligned
      rw [tail_smul,projPt_smul _ na]
      exact al.imp (fun h => by rw [h,smul_zero]) id
    · change kron e (x,projPt (a • w)) = _
      rw [projPt_smul _ na]
  rw [← eq]
  exact (compact_units hf).image_of_continuousOn cont
end SmallHodge.Normal.Pencil

namespace SmallHodge.Normal.Pencil
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered Metric
open scoped Topology
variable {n k m d r : ℕ} {T : Arrangement n r d} {f : HSpace n → HSpace k}
  {x : HSpace n} {w : HomVec (k+1)}
variable (e : SegreIndex n (k+1) m)

theorem represent (hx : x ∈ T.B) : ∃ z : HomVec n, z ≠ 0 ∧ projPt z = x := by
  obtain ⟨A⟩ := T.atlas x hx
  exact ⟨_,(A.P.lift.2.2 _ A.mem).1,A.atp⟩

theorem read (hx : x ∈ T.B) (nw : w ≠ 0) :
    ground e (kron e (x,projPt w)) = x ∧ traceMatrix e (kron e (x,projPt w)) = projPt w := by
  obtain ⟨z,nz,rfl⟩ := represent hx
  rw [← tensor_proj]
  exact tensor_read e nz nw

theorem mapped : MapsTo (ground e) (points T f e) T.B := by
  rintro _ ⟨x,w,hx,nw,_,rfl⟩
  rwa [(read e hx nw).1]

theorem projected :
    Lifted (points T f e) (ground e) ∧ Lifted (points T f e) (traceMatrix e) := by
  have h₁ : TensorSupport (pairIndex e) (points T f e) := by
    rintro _ ⟨x,w,hx,nw,_,rfl⟩
    obtain ⟨z,nz,rfl⟩ := represent hx
    rw [← tensor_proj]
    refine ⟨w,z,nw,nz,?_⟩
    apply congrArg projPt
    funext l
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective l
    change tensor e _ _ (e (i,j)) = tensor (pairIndex e) _ _ (pairIndex e (j,i))
    rw [tensor_apply,tensor_apply,mul_comm]
  have h₂ : TensorSupport e (points T f e) := by
    rintro _ ⟨x,w,hx,nw,_,rfl⟩
    obtain ⟨z,nz,rfl⟩ := represent hx
    exact ⟨z,w,nz,nw,(tensor_proj e z w).symm⟩
  exact ⟨h₁.lift,h₂.lift⟩

theorem covers (onto : (Branch.ambient k).S ⊆ f '' T.B) :
    (Branch.ambient (k+1)).S ⊆ traceMatrix e '' points T f e := by
  rintro _ ⟨w,nw,rfl⟩
  obtain ⟨x,hx,h⟩ : ∃ x ∈ T.B, Aligned f x w := by
    by_cases z : tail w = 0
    · have one : (1 : HomVec k) ≠ 0 := one_ne_zero
      obtain ⟨x,hx,_⟩ := onto ⟨_,one,rfl⟩
      exact ⟨x,hx,Or.inl z⟩
    obtain ⟨x,hx,v⟩ := onto ⟨_,z,rfl⟩
    exact ⟨x,hx,Or.inr v.symm⟩
  exact ⟨_,⟨x,w,hx,nw,h,rfl⟩,(read e hx nw).2⟩

def sectionAt (u : HSpace n → HSpace (k+1)) (x : HSpace n) := kron e (x,u x)
end SmallHodge.Normal.Pencil

namespace SmallHodge.Normal.Pencil
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Descent.Projection MvPolynomial SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered Metric
open scoped Topology
variable {n k m d r : ℕ} {T : Arrangement n r d} {f : HSpace n → HSpace k}
  {x : HSpace n} {w : HomVec (k+1)}
variable (e : SegreIndex n (k+1) m)

theorem no_vertical_zero {p : ConePoly (k+1)} (hp : Good p) (nw : w ≠ 0)
    (zero : eval w p = 0) : tail w ≠ 0 := by
  intro bad
  have eq : front (w 0) (0 : HomVec k) = w := by
    rw [← bad,front_tail]
  have c : w 0 ≠ 0 := by
    intro h
    apply nw
    rw [← eq,h]
    show front 0 (0 : HomVec k) = 0
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [front]
  apply (hp.monic 0).ne_zero
  apply punctured_eq
  intro t _
  have e : front t (0 : HomVec k) = (t / w 0) • w := by
    calc
      _ = (t / w 0) • front (w 0) (0 : HomVec k) := by
        rw [← front_scale,smul_zero,div_mul_cancel₀ _ c]
      _ = _ := congrArg (fun z => (t/w 0) • z) eq
  rw [← front_eval,e,Facts.eval_smul hp.1,zero,mul_zero,Polynomial.eval_zero]
variable {p : ConePoly ((d+1)+1)} {f' : HSpace n → HSpace (d+1)}
  {q : HSpace n → HSpace (d+1+p.totalDegree)}

lemma label_mem (h : Global T p f' q) (hp : Good p)
    (a : SegreIndex n ((d+1)+1) m) (i : Fin p.totalDegree) (hx : x ∈ T.B) :
    sectionAt a (labels (d+1) q i) x ∈ points T f' a ∧
    ground a (sectionAt a (labels (d+1) q i) x) = x := by
  obtain ⟨z,b,nz,ez,_,v⟩ := (h.2.2 _ hx).1
  have nv := bundle_ne nz b
  unfold sectionAt
  rw [labels_value i nv v,valueAt,list_bundle,head_bundle]
  have ne := front_ne (b i) nz
  exact ⟨⟨x,_,hx,ne,Or.inr (by rw [tail_front,ez]),rfl⟩,(read a hx ne).1⟩

lemma split_label (h : Global T p f' q) (hp : Good p)
    {u : HomVec ((d+1)+1)} (hx : x ∈ T.B)
    (align : Aligned f' x u) (nu : u ≠ 0) (zero : eval u p = 0) :
    ∃ i : Fin p.totalDegree, labels (d+1) q i x = projPt u := by
  have nt := no_vertical_zero hp nu zero
  have et := align.resolve_left nt
  obtain ⟨z,b,nz,ez,sp,v⟩ := (h.2.2 _ hx).1
  obtain ⟨c,nc,eq⟩ := Facts.exists_smul_of_projPt_eq nt nz (et.trans ez.symm)
  have decomp := sp.scale hp nc (u 0)
  rw [Splitting.equation,← eq,front_tail,zero] at decomp
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp decomp.symm
  have ei : u 0 = c * b i := sub_eq_zero.mp hi
  refine ⟨i,?_⟩
  rw [labels_value i (bundle_ne nz b) v,valueAt,list_bundle,head_bundle]
  calc
    _ = projPt (c • front (b i) z) := (projPt_smul _ nc).symm
    _ = _ := by rw [← front_scale,← ei,← eq,front_tail]

theorem zero_is_section (h : Global T p f' q) (hp : Good p)
    (a : SegreIndex n ((d+1)+1) m) {y : HSpace m} (hy : y ∈ points T f' a)
    {u : HomVec ((d+1)+1)} (nu : u ≠ 0) (rep : projPt u = traceMatrix a y)
    (zero : eval u p = 0) :
    ∃ i : Fin p.totalDegree, y = sectionAt a (labels (d+1) q i) (ground a y) := by
  obtain ⟨x,w,hx,nw,align,rfl⟩ := hy
  obtain ⟨b,c⟩ := read a hx nw
  obtain ⟨t,nt,et⟩ := Facts.exists_smul_of_projPt_eq nw nu (c.symm.trans rep.symm)
  have zw : eval w p = 0 := by rw [et,Facts.eval_smul hp.1,zero,mul_zero]
  obtain ⟨i,ei⟩ := split_label h hp hx align nw zw
  exact ⟨i,by rw [b,sectionAt,ei]⟩
end SmallHodge.Normal.Pencil

namespace SmallHodge.Normal.Pencil
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered Metric
open scoped Topology
variable {n k m d r : ℕ} {T : Arrangement n r d} {f : HSpace n → HSpace k}
  {x : HSpace n} {w : HomVec (k+1)}

def make (north : Bool) (t : ℂ) (b : HomVec k) : HomVec (k+1) :=
  if north then front 1 (t • b) else front t b

def pivot (north : Bool) (j : Fin (k+1)) : Fin ((k+1)+1) :=
  if north then 0 else j.succ

def readout (north : Bool) (j : Fin (k+1)) (b : HomVec k) (P : HSpace (k+1)) : ℂ :=
  if north then ratio 0 j.succ P / b j else ratio j.succ 0 P * b j
variable {b : HomVec k} {j : Fin (k+1)} {t : ℂ} {north : Bool}

theorem pivot_ne (nj : b j ≠ 0) :
    make north t b (pivot north j) ≠ 0 := by
  cases north <;> simp [make,pivot,front,nj]

theorem make_ne (nb : b ≠ 0) : make north t b ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nb
  exact fun z => pivot_ne (north := north) (t := t) (show b j ≠ 0 from hj)
    (congrFun z (pivot north j))

theorem make_aligned (h : projPt b = f x) : Aligned f x (make north t b) := by
  unfold Aligned
  cases north
  · right
    simpa only [make,Bool.false_eq_true,if_false,tail_front] using h
  · simp only [make,if_true,tail_front]
    by_cases ht : t = 0
    · exact Or.inl (by rw [ht,zero_smul])
    exact Or.inr ((projPt_smul _ ht).trans h)

theorem read_left (nj : b j ≠ 0) :
    readout north j b (projPt (make north t b)) = t := by
  cases north with
  | false =>
    have h : front t b j.succ ≠ 0 := by simpa [front] using nj
    simp only [make,readout,Bool.false_eq_true,if_false,ratio_value h]
    simp only [front,Fin.cons_zero,Fin.cons_succ,div_mul_cancel₀ _ nj]
  | true =>
    have h : front 1 (t • b) 0 ≠ 0 := one_ne_zero
    simp only [make,readout,if_true,ratio_value h]
    simp only [front,Fin.cons_zero,Fin.cons_succ,div_one,Pi.smul_apply,smul_eq_mul,
      mul_div_cancel_right₀ _ nj]

lemma aligned_scalar (nb : b ≠ 0) (h : projPt b = f x) (al : Aligned f x w) :
    ∃ c : ℂ, tail w = c • b := by
  by_cases h₀ : tail w = 0
  · exact ⟨0,by rw [h₀,zero_smul]⟩
  obtain ⟨c,_,eq⟩ := Facts.exists_smul_of_projPt_eq h₀ nb
    ((al.resolve_left h₀).trans h.symm)
  exact ⟨c,eq⟩

lemma exists_make (nj : b j ≠ 0) (h : projPt b = f x) (al : Aligned f x w)
    (np : w (pivot north j) ≠ 0) : ∃ t, projPt (make north t b) = projPt w := by
  have nb : b ≠ 0 := fun z => nj (congrFun z j)
  obtain ⟨c,ec⟩ := aligned_scalar nb h al
  have split : front (w 0) (c • b) = w := by rw [← ec,front_tail]
  cases north with
  | true =>
    have na : w 0 ≠ 0 := np
    refine ⟨c / w 0,?_⟩
    have eq : w 0 • make true (c / w 0) b = w := by
      simp only [make,if_true,← front_scale,mul_one,smul_smul,mul_div_cancel₀ _ na,split]
    exact (projPt_smul _ na).symm.trans (congrArg projPt eq)
  | false =>
    have nc : c ≠ 0 := by
      intro bad
      apply np
      change tail w j = 0
      rw [ec,bad,zero_smul]
      rfl
    refine ⟨w 0 / c,?_⟩
    have eq : c • make false (w 0 / c) b = w := by
      simp only [make,Bool.false_eq_true,if_false,← front_scale,mul_div_cancel₀ _ nc,split]
    exact (projPt_smul _ nc).symm.trans (congrArg projPt eq)

lemma read_right (nj : b j ≠ 0) (h : projPt b = f x) (al : Aligned f x w)
    (np : w (pivot north j) ≠ 0) :
    projPt (make north (readout north j b (projPt w)) b) = projPt w := by
  obtain ⟨a,ea⟩ := exists_make nj h al np
  rw [← ea,read_left nj]
end SmallHodge.Normal.Pencil

namespace SmallHodge.Normal.Pencil
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered Metric
open scoped Topology
variable {n k m d r : ℕ} {T : Arrangement n r d} {f : HSpace n → HSpace k}
  {x : HSpace n} {w : HomVec (k+1)}

lemma front_deriv {E 𝕜 : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜 ℂ]
    {g : E → HomVec k} {a : E → ℂ} {p : E} (ha : DifferentiableAt 𝕜 a p)
    (hg : DifferentiableAt 𝕜 g p) :
    DifferentiableAt 𝕜 (fun y => front (a y) (g y)) p := by
  apply differentiableAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa only [front,Fin.cons_zero] using ha
  | succ j => simpa only [front,Fin.cons_succ] using differentiableAt_pi.mp hg j

lemma make_deriv (north : Bool) {g : HChartSpace d → HomVec k} {a : HChartSpace d → ℂ}
    {p : HChartSpace d} (ha : DifferentiableAt ℂ a p) (hg : DifferentiableAt ℂ g p) :
    DifferentiableAt ℂ (fun y => make north (a y) (g y)) p := by
  cases north
  · exact front_deriv ha hg
  · exact front_deriv (differentiableAt_const _) (ha.smul hg)

lemma readout_deriv {north : Bool} {j : Fin (k+1)}
    {Q : HSpace m → HSpace (k+1)} {g : HSpace m → HomVec k} {p : HSpace m}
    (dQ : DifferentiableAt ℝ Q p) (dg : DifferentiableAt ℝ g p)
    (np : Q p (pivot north j,pivot north j) ≠ 0) (nj : g p j ≠ 0) :
    DifferentiableAt ℝ (fun s => readout north j (g s) (Q s)) p := by
  cases north with
  | false =>
    have a := (ratio_smooth np 0).restrictScalars ℝ
    exact (a.comp p dQ).mul (differentiableAt_pi.mp dg j)
  | true =>
    have a := (ratio_smooth np j.succ).restrictScalars ℝ
    change DifferentiableAt ℝ (fun s => ratio 0 j.succ (Q s) / g s j) p
    simp only [div_eq_mul_inv]
    exact (a.comp p dQ).mul ((differentiableAt_pi.mp dg j).inv nj)
end SmallHodge.Normal.Pencil

namespace SmallHodge.Normal.Pencil
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered Metric
open scoped Topology
variable {n k m d r : ℕ} {T : Arrangement n r d} {f : HSpace n → HSpace k}
  {x : HSpace n} {w : HomVec (k+1)}

abbrev Base (d : ℕ) := HChartSpace (d+1)
abbrev Total (d : ℕ) := HChartSpace ((d+1)+1)

structure Frame (T : Arrangement n r d) (f : HSpace n → HSpace k)
    (x : HSpace n) where
  E : Axial T.B T.Y (d+1) x
  b : Base d → HomVec k
  a : Base d → ℂ
  j : Fin (k+1)
  north : Bool
  ok : ∀ᶠ y in 𝓝 0, y ∈ E.P.U ∧ DifferentiableAt ℂ b y ∧ b y j ≠ 0 ∧
    projPt (b y) = f (projPt (E.P.g y)) ∧ DifferentiableAt ℂ a y

namespace Frame
variable (F : Frame T f x) (e : SegreIndex n (k+1) m)

def alpha (u : Total d) := u 0 + F.a (tail u)
def fiberVec (u : Total d) := make F.north (F.alpha u) (F.b (tail u))
def lift (u : Total d) := tensor e (F.E.P.g (tail u)) (F.fiberVec u)
def decode (H : HSpace n → Base d) (p : HSpace m) : Total d :=
  let y := H (ground e p)
  front (readout F.north F.j (F.b y) (traceMatrix e p) - F.a y) y

lemma lim_tail : Tendsto (tail (k := d)) (𝓝 0) (𝓝 0) :=
  tail_cont.continuousAt.tendsto

lemma valid : ∀ᶠ u in 𝓝 0, tail u ∈ F.E.P.U ∧ DifferentiableAt ℂ F.b (tail u) ∧
    F.b (tail u) F.j ≠ 0 ∧ projPt (F.b (tail u)) = f (projPt (F.E.P.g (tail u))) ∧
    DifferentiableAt ℂ F.a (tail u) :=
  lim_tail.eventually F.ok

lemma known : ∀ᶠ u in 𝓝 0,
    DifferentiableAt ℂ (F.lift e) u ∧ F.lift e u ≠ 0 ∧
    projPt (F.lift e u) ∈ points T f e ∧
    ground e (projPt (F.lift e u)) = projPt (F.E.P.g (tail u)) ∧
    traceMatrix e (projPt (F.lift e u)) = projPt (F.fiberVec u) ∧
    traceMatrix e (projPt (F.lift e u)) (pivot F.north F.j,pivot F.north F.j) ≠ 0 := by
  filter_upwards [F.valid] with u hu
  obtain ⟨mu,db,nj,eq,da⟩ := hu
  obtain ⟨ng,hg⟩ := F.E.P.lift.2.2 _ mu
  have nz : F.fiberVec u ≠ 0 := make_ne (fun t => nj (congrFun t F.j))
  have dt : DifferentiableAt ℂ tail u :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mp differentiableAt_id i.succ
  have dg := ((F.E.P.lift.2.1 _ mu).differentiableAt
    (F.E.P.lift.1.mem_nhds mu)).comp u dt
  have du : DifferentiableAt ℂ (fun y : Total d => y 0) u :=
    differentiableAt_pi.mp differentiableAt_id 0
  have dα : DifferentiableAt ℂ F.alpha u := du.add (da.comp u dt)
  have dv : DifferentiableAt ℂ F.fiberVec u := make_deriv F.north dα (db.comp u dt)
  refine ⟨?_,tensor_ne e ng nz,?_⟩
  · exact differentiableAt_pi.mpr fun i =>
      (differentiableAt_pi.mp dg (e.symm i).1).mul (differentiableAt_pi.mp dv (e.symm i).2)
  · have al : Aligned f (projPt (F.E.P.g (tail u))) (F.fiberVec u) := make_aligned eq
    have tr := read e hg nz
    rw [lift,tensor_proj]
    exact ⟨⟨_,_,hg,nz,al,rfl⟩,tr.1,tr.2,
      by rw [tr.2]; exact (diagonal_iff _ nz _).mpr (pivot_ne nj)⟩

lemma left {H : HSpace n → Base d} (inv : ∀ᶠ y in 𝓝 0, H (projPt (F.E.P.g y)) = y) :
    ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ (F.lift e) u ∧ F.lift e u ≠ 0 ∧
      projPt (F.lift e u) ∈ points T f e ∧ F.decode e H (projPt (F.lift e u)) = u := by
  filter_upwards [F.known e,F.valid,lim_tail.eventually inv] with u ok hu eq
  refine ⟨ok.1,ok.2.1,ok.2.2.1,?_⟩
  simp only [decode,ok.2.2.2.1,ok.2.2.2.2.1,eq,fiberVec,read_left hu.2.2.1,
    alpha,add_sub_cancel_right,front_tail]
end Frame
end SmallHodge.Normal.Pencil

namespace SmallHodge.Normal.Pencil
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered Metric
open scoped Topology
variable {n k m d r : ℕ} {T : Arrangement n r d} {f : HSpace n → HSpace k}
  {x : HSpace n} {w : HomVec (k+1)}

namespace Frame
variable (F : Frame T f x) (e : SegreIndex n (k+1) m)

lemma first (z : HomVec d) (a : ℂ) : front a z 0 = a := rfl

lemma right_point {H : HSpace n → Base d} {p : HSpace m} (hp : p ∈ points T f e)
    (eq : projPt (F.E.P.g (H (ground e p))) = ground e p)
    (nb : F.b (H (ground e p)) F.j ≠ 0)
    (ev : projPt (F.b (H (ground e p))) = f (projPt (F.E.P.g (H (ground e p)))))
    (hit : traceMatrix e p (pivot F.north F.j,pivot F.north F.j) ≠ 0) :
    projPt (F.lift e (F.decode e H p)) = p := by
  obtain ⟨u,w,hu,nw,al,rfl⟩ := hp
  obtain ⟨gr,tr⟩ := read e hu nw
  rw [tr] at hit
  rw [eq,gr] at ev
  rw [gr] at eq nb
  have point := read_right nb ev al ((diagonal_iff _ nw _).mp hit)
  simp only [lift,tensor_proj,decode,gr,tr,tail_front,eq,fiberVec,alpha,first,sub_add_cancel,point]

theorem right {H : HSpace n → Base d} (h0 : H (projPt (F.E.P.g 0)) = 0)
    (inv : ∀ᶠ q in 𝓝 (projPt (F.E.P.g 0)), DifferentiableAt ℝ H q ∧
      (q ∈ T.B → projPt (F.E.P.g (H q)) = q)) :
    ∀ᶠ p in 𝓝 (projPt (F.lift e 0)), DifferentiableAt ℝ (F.decode e H) p ∧
      (p ∈ points T f e → projPt (F.lift e (F.decode e H p)) = p) := by
  have dg : Differentiable ℝ (ground e) :=
    (trace_regular (pairIndex e)).differentiable (by simp)
  have dt : Differentiable ℝ (traceMatrix e) :=
    (trace_regular e).differentiable (by simp)
  let p₀ := projPt (F.lift e 0)
  have center : ground e p₀ = projPt (F.E.P.g 0) := (F.known e).self_of_nhds.2.2.2.1
  have lim : Tendsto (ground e) (𝓝 p₀) (𝓝 (projPt (F.E.P.g 0))) := by
    rw [← center]
    exact (dg _).continuousAt.tendsto
  have limH : Tendsto (H ∘ ground e) (𝓝 p₀) (𝓝 0) := by
    simpa only [h0] using inv.self_of_nhds.1.continuousAt.tendsto.comp lim
  let ij := (pivot F.north F.j,pivot F.north F.j)
  have hit : traceMatrix e p₀ ij ≠ 0 := (F.known e).self_of_nhds.2.2.2.2.2
  have ev := (differentiableAt_pi.mp (dt p₀) ij).continuousAt.eventually_ne hit
  filter_upwards [lim.eventually inv,limH.eventually F.ok,ev] with p hp ok np
  have dy := hp.1.comp p (dg p)
  have db := (ok.2.1.restrictScalars ℝ).comp p dy
  have da := (ok.2.2.2.2.restrictScalars ℝ).comp p dy
  have dv := readout_deriv (north := F.north) (j := F.j) (dt p) db np ok.2.2.1
  exact ⟨front_deriv (dv.sub da) dy,fun mem =>
    F.right_point e mem (hp.2 (mapped e mem)) ok.2.2.1 ok.2.2.2.1 np⟩

theorem chart : ∃ P : LiftChart (points T f e) ((d+1)+1), 0 ∈ P.U ∧ P.g = F.lift e := by
  obtain ⟨H,h0,back,inv⟩ := local_chart_inverse F.E.P F.E.mem
  exact Kummer.realize (F.left e inv) (F.right e h0 back)
end Frame
end SmallHodge.Normal.Pencil

namespace SmallHodge.Normal.Pencil
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered Metric
open scoped Topology
variable {n k m d r : ℕ} {T : Arrangement n r d} {f : HSpace n → HSpace k}
  {x : HSpace n} {w : HomVec (k+1)}
variable (e : SegreIndex n (k+1) m)

def vertical (T : Arrangement n r d) (f : HSpace n → HSpace k) (e : SegreIndex n (k+1) m)
    (a : Fin r) := points T f e ∩ (ground e) ⁻¹' T.Y a

namespace Frame

theorem marks (F : Frame T f x) :
    ∀ᶠ u in 𝓝 0, ∀ a, projPt (F.lift e u) ∈ vertical T f e a ↔
      ∃ i : F.E.A, i.val = a ∧ u (F.E.pos i).succ = 0 := by
  filter_upwards [F.known e,lim_tail.eventually F.E.criterion] with u ok crit
  intro a
  change _ ∈ points T f e ∧ ground e _ ∈ T.Y a ↔ _
  rw [and_iff_right ok.2.2.1,ok.2.2.2.1]
  exact crit a

theorem axial (F : Frame T f x) : Nonempty
    (Axial (points T f e) (vertical T f e) ((d+1)+1) (projPt (F.lift e 0))) := by
  obtain ⟨P,mem,g⟩ := F.chart e
  let pos : F.E.A ↪ Fin ((d+1)+1) :=
    ⟨fun i => (F.E.pos i).succ,fun _ _ eq => F.E.pos.injective (Fin.succ_injective _ eq)⟩
  exact ⟨P,mem,by rw [g],F.E.A,pos,by rw [g]; exact F.marks e⟩
end Frame

theorem has_frame (hf : Lifted T.B f) (hx : x ∈ T.B) (nw : w ≠ 0) (al : Aligned f x w) :
    ∃ F : Frame T f x, projPt (F.lift e 0) = kron e (x,projPt w) := by
  obtain ⟨E⟩ := T.atlas x hx
  obtain ⟨b,hb⟩ := at_chart hf (Subset.rfl : T.B ⊆ T.B) E.P E.mem
  obtain ⟨db,nb,eb⟩ := hb.self_of_nhds
  rw [E.atp] at eb
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nb
  have nj : b 0 j ≠ 0 := hj
  obtain ⟨north,np⟩ : ∃ north, w (pivot north j) ≠ 0 := by
    by_cases h : w 0 = 0
    · obtain ⟨c,eq⟩ := aligned_scalar nb eb al
      have nc : c ≠ 0 := by
        intro z
        apply nw
        rw [← front_tail w,h,eq,z,zero_smul]
        funext i
        cases i using Fin.cases <;> simp [front]
      refine ⟨false,?_⟩
      change tail w j ≠ 0
      rw [eq]
      exact mul_ne_zero nc nj
    exact ⟨true,h⟩
  obtain ⟨a,eq⟩ := exists_make nj eb al np
  have ok : ∀ᶠ y in 𝓝 0, y ∈ E.P.U ∧ DifferentiableAt ℂ b y ∧ b y j ≠ 0 ∧
      projPt (b y) = f (projPt (E.P.g y)) ∧ DifferentiableAt ℂ (fun _ => a) y := by
    filter_upwards [E.P.lift.1.eventually_mem E.mem,hb,
      (differentiableAt_pi.mp db j).continuousAt.eventually_ne nj] with y hy ey n
    exact ⟨hy,ey.1,n,ey.2.2,differentiableAt_const _⟩
  refine ⟨⟨E,b,fun _ => a,j,north,ok⟩,?_⟩
  change projPt (tensor e (E.P.g 0) (make north (0+a) (b 0))) = _
  rw [zero_add,tensor_proj,E.atp,eq]

def total (hf : Lifted T.B f) : Arrangement m r (d+1) where
  B := points T f e
  Y := vertical T f e
  cp := compact_points e hf.on_arrangement
  sub _ := inter_subset_left
  cl a := (compact_points e hf.on_arrangement).isClosed.inter
    ((T.cl a).preimage (trace_regular (pairIndex e)).continuous)
  atlas := by
    rintro _ ⟨x,w,hx,nw,al,rfl⟩
    obtain ⟨F,hF⟩ := has_frame e hf hx nw al
    rw [← hF]
    exact F.axial e
end SmallHodge.Normal.Pencil

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil Metric
open scoped Topology
variable {n m d r l k : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k}

structure Graph (T : Arrangement n r d) (U : Arrangement m l (d+1))
    (s : Fin k → HSpace n → HSpace m) (π : HSpace m → HSpace n)
    (x : HSpace n) (i : Fin k) where
  E : Axial T.B T.Y (d+1) x
  P : LiftChart U.B ((d+1)+1)
  mem : 0 ∈ P.U
  pt : projPt (P.g 0) = s i x
  along : ∀ᶠ u in 𝓝 0, π (projPt (P.g u)) = projPt (E.P.g (Pencil.tail u))
  tags : E.A ↪ Fin l
  marks : ∀ᶠ u in 𝓝 0, ∀ a, projPt (P.g u) ∈ U.Y a ↔
    ∃ v : E.A, tags v = a ∧ u (E.pos v).succ = 0
  g : Fin k → Base d → ℂ
  zero : ∀ j ∈ groupAt s x i, g j 0 = 0
  own : ∀ᶠ y in 𝓝 0, g i y = 0
  roots : ∀ᶠ y in 𝓝 0, ∀ j ∈ groupAt s x i,
    DifferentiableAt ℂ (g j) y ∧ front (g j y) y ∈ P.U ∧
    projPt (P.g (front (g j y) y)) = s j (projPt (E.P.g y))

structure Family (T : Arrangement n r d) (U : Arrangement m l (d+1))
    (s : Fin k → HSpace n → HSpace m) (π : HSpace m → HSpace n) : Prop where
  continuous : Continuous π
  retraction : ∀ i, ∀ x ∈ T.B, π (s i x) = x
  away : ∀ x ∈ T.B, (∀ a, x ∉ T.Y a) → Function.Injective (fun i => s i x)
  atlas : ∀ x ∈ T.B, ∀ i, Nonempty (Graph T U s π x i)

lemma coord_back {a : ℕ} {b : HChartSpace a → HomVec n}
    (hb : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ b z ∧ b z ≠ 0 ∧ projPt (b z) ∈ T.B)
    (E : Axial T.B T.Y (d+1) (projPt (b 0))) :
    ∃ H : HChartSpace a → Base d, Tendsto H (𝓝 0) (𝓝 0) ∧
      ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ H z ∧ H z ∈ E.P.U ∧
        projPt (E.P.g (H z)) = projPt (b z) := by
  obtain ⟨D,dsub,op,mem⟩ := _root_.mem_nhds_iff.mp hb
  have lift : HolLiftInto T.B D b :=
    ⟨op,fun _ v => (dsub v).1.differentiableWithinAt,fun _ v => (dsub v).2⟩
  have inV : projPt (b 0) ∈ E.P.V := by
    have eq : projPt (E.P.g 0) ∈ T.B ∩ E.P.V :=
      E.P.image.subset ⟨_,E.mem,rfl⟩
    rw [E.atp] at eq
    exact eq.2
  let H z := E.P.h (projPt (b z))
  have h0 : H 0 = 0 := (congrArg E.P.h E.atp.symm).trans (E.P.ret 0 E.mem)
  have diff : DifferentiableAt ℂ H 0 := E.P.transition lift mem inV
  refine ⟨H,by simpa only [h0] using diff.continuousAt.tendsto,?_⟩
  have lim := (proj_smooth hb.self_of_nhds.2.1).continuousAt.tendsto.comp
    hb.self_of_nhds.1.continuousAt.tendsto
  filter_upwards [op.eventually_mem mem,lim.eventually (E.P.op.eventually_mem inV)] with z hz v
  exact ⟨E.P.transition lift hz v,E.P.coordinate ⟨(dsub hz).2.2,v⟩⟩

lemma Family.lift (A : Family T U s π) (i) : Lifted T.B (s i) := by
  intro a b hb
  obtain ⟨G⟩ := A.atlas _ hb.self_of_nhds.2.2 i
  obtain ⟨H,lim,ok⟩ := coord_back (T := T) hb G.E
  refine ⟨fun z => G.P.g (front (G.g i (H z)) (H z)),?_⟩
  filter_upwards [ok,lim.eventually G.roots] with z hz r
  obtain ⟨dg,mem,eq⟩ := r i (mem_group.mpr rfl)
  have dp := (G.P.lift.2.1 _ mem).differentiableAt (G.P.lift.1.mem_nhds mem)
  exact ⟨dp.comp z (front_deriv (dg.comp z hz.1) hz.1),(G.P.lift.2.2 _ mem).1,
    eq.trans (congrArg (s i) hz.2.2)⟩

lemma Family.sub (A : Family T U s π) (i) (hx : x ∈ T.B) : s i x ∈ U.B := by
  obtain ⟨G⟩ := A.atlas _ hx i
  rw [← G.pt]
  exact (G.P.lift.2.2 _ G.mem).2

theorem Family.clustered (A : Family T U s π) : Clustered T s := by
  refine ⟨A.lift,?_⟩
  intro x hx i
  obtain ⟨G⟩ := A.atlas x hx i
  refine ⟨G.E,G.g,fun j hj => (G.zero j hj).trans (G.zero i (mem_group.mpr rfl)).symm,?_,?_⟩
  · intro j hj l hl ne
    filter_upwards [G.roots,G.E.P.lift.1.eventually_mem G.E.mem,
      AxialOff (T := T) G.E] with y roots ym ok
    refine ⟨(roots j hj).1.sub (roots l hl).1,?_⟩
    intro hy zero
    have eq := sub_eq_zero.mp (show G.g j y - G.g l y = 0 from zero)
    apply ne
    apply A.away _ (G.E.P.lift.2.2 _ ym).2 (ok hy)
    exact (roots j hj).2.2.symm.trans (by rw [eq]; exact (roots l hl).2.2)
  filter_upwards [G.roots] with y roots
  intro j hj eq
  exact (roots j hj).2.2.symm.trans (by rw [eq]; exact (roots i (mem_group.mpr rfl)).2.2)
end SmallHodge.Normal.Sections

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil Metric
open scoped Topology
variable {n m d r l k : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k}
variable {p : ConePoly ((d+1)+1)} {f : HSpace n → HSpace (d+1)}
  {q : HSpace n → HSpace ((d+1)+p.totalDegree)}
  (e : SegreIndex n ((d+1)+1) m)

def orderedSheets (e : SegreIndex n ((d+1)+1) m)
    (q : HSpace n → HSpace ((d+1)+k)) (i : Fin k) := sectionAt e (labels (d+1) q i)

lemma project_root (h : Global T p f q) (hx : x ∈ T.B) (j : Fin p.totalDegree) :
    traceMatrix e (orderedSheets e q j x) = labels (d+1) q j x := by
  obtain ⟨z,b,nz,_,_,v⟩ := (h.2.2 _ hx).1
  unfold orderedSheets sectionAt
  rw [labels_value j (bundle_ne nz b) v,valueAt,head_bundle,list_bundle]
  exact (Pencil.read e hx (front_ne _ nz)).2

lemma separated (h : Global T p f q) (hx : x ∈ T.B) (ok : ∀ a, x ∉ T.Y a) :
    Function.Injective (fun j => orderedSheets e q j x) := by
  obtain ⟨z,b,nz,_,_,v⟩ := (h.2.2 _ hx).1
  have inj := (h.2.2 _ hx).2 _ (bundle_ne nz b) v ok
  rw [list_bundle] at inj
  intro i j eq
  have hit := congrArg (traceMatrix e) eq
  change traceMatrix e (orderedSheets e q i x) = traceMatrix e (orderedSheets e q j x) at hit
  rw [project_root e h hx,project_root e h hx,labels_value i (bundle_ne nz b) v,
    labels_value j (bundle_ne nz b) v,valueAt,valueAt,head_bundle,list_bundle] at hit
  exact inj (front_unique nz hit)
set_option maxHeartbeats 1100000 in
lemma seed_graph (h : Global T p f q) (hp : Good p) (hx : x ∈ T.B) (i : Fin p.totalDegree) :
    Nonempty (Graph T (total e (h.lifted_tail hp)) (orderedSheets e q) (ground e) x i) := by
  obtain ⟨E⟩ := T.atlas x hx
  obtain ⟨v,hv⟩ := at_chart h.2.1 (Subset.rfl : T.B ⊆ T.B) E.P E.mem
  let b (y : Base d) := head (d+1) p.totalDegree (v y)
  let a (j : Fin p.totalDegree) (y : Base d) := list (d+1) p.totalDegree (v y) j
  let g (j : Fin p.totalDegree) := a j - a i
  have reg : ∀ᶠ y in 𝓝 0, y ∈ E.P.U ∧ DifferentiableAt ℂ b y ∧ b y ≠ 0 ∧
      projPt (b y) = f (projPt (E.P.g y)) ∧ (∀ j, DifferentiableAt ℂ (a j) y) ∧
      (∀ j, labels (d+1) q j (projPt (E.P.g y)) = projPt (front (a j y) (b y))) := by
    filter_upwards [hv,E.P.lift.1.eventually_mem E.mem] with y hy my
    have good := (h.2.2 _ (E.P.lift.2.2 _ my).2).1
    rw [← hy.2.2] at good
    obtain ⟨nz,eq,_⟩ := datum hp hy.2.1 good
    exact ⟨my,(head _ _).differentiableAt.comp _ hy.1,nz,eq,
      fun j => differentiableAt_pi.mp ((list (d+1) p.totalDegree).differentiableAt.comp _ hy.1) j,
      fun j => labels_value j hy.2.1 hy.2.2⟩
  obtain ⟨_,db,nz,_,_,at0⟩ := reg.self_of_nhds
  obtain ⟨t,nt⟩ := Function.ne_iff.mp nz
  have nt' : b 0 t ≠ 0 := nt
  have ok : ∀ᶠ y in 𝓝 0, y ∈ E.P.U ∧ DifferentiableAt ℂ b y ∧ b y t ≠ 0 ∧
      projPt (b y) = f (projPt (E.P.g y)) ∧ DifferentiableAt ℂ (a i) y := by
    filter_upwards [reg,(differentiableAt_pi.mp db t).continuousAt.eventually_ne nt'] with y r ny
    exact ⟨r.1,r.2.1,ny,r.2.2.2.1,r.2.2.2.2.1 i⟩
  let F : Frame T f x := ⟨E,b,a i,t,false,ok⟩
  obtain ⟨P,mem,lift⟩ := F.chart e
  rw [E.atp] at at0
  have zero (j) (hj : j ∈ groupAt (orderedSheets e q) x i) : g j 0 = 0 := by
    have eq := congrArg (traceMatrix e) (mem_group.mp hj)
    rw [project_root e h hx,project_root e h hx,at0,at0] at eq
    exact sub_eq_zero.mpr (front_unique nz eq)
  have through (j) (hj : j ∈ groupAt (orderedSheets e q) x i) :
      ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ (g j) y ∧ front (g j y) y ∈ P.U ∧
        projPt (P.g (front (g j y) y)) = orderedSheets e q j (projPt (E.P.g y)) := by
    have der : DifferentiableAt ℂ (g j) 0 :=
      (reg.self_of_nhds.2.2.2.2.1 j).sub (reg.self_of_nhds.2.2.2.2.1 i)
    have ct : DifferentiableAt ℂ (fun y => front (g j y) y) 0 := front_deriv der differentiableAt_id
    have z : front (g j 0) (0 : HomVec d) = 0 := by
      rw [zero j hj]
      funext l
      cases l using Fin.cases <;> simp [front]
    have lim : Tendsto (fun y => front (g j y) y) (𝓝 0) (𝓝 0) := by
      simpa only [z] using ct.continuousAt.tendsto
    filter_upwards [reg,lim.eventually (P.lift.1.eventually_mem mem)] with y r my
    refine ⟨(r.2.2.2.2.1 j).sub (r.2.2.2.2.1 i),my,?_⟩
    rw [lift,orderedSheets,sectionAt,r.2.2.2.2.2]
    change projPt (tensor e (E.P.g (Pencil.tail (front (g j y) y)))
      (front (g j y + a i (Pencil.tail (front (g j y) y)))
        (b (Pencil.tail (front (g j y) y))))) = _
    rw [tail_front,show g j y + a i y = a j y from sub_add_cancel _ _,tensor_proj]
  refine ⟨E,P,mem,?_,?_,⟨fun u => u.val,fun _ _ t => Subtype.ext t⟩,?_,g,zero,
    Eventually.of_forall (fun y => sub_self (a i y)),eventually_all.mpr (fun j =>
      eventually_all.mpr (through j))⟩
  · rw [lift]
    change projPt (tensor e (E.P.g 0) (front (0+a i 0) (b 0))) = _
    rw [zero_add,tensor_proj,E.atp,orderedSheets,sectionAt,at0]
  · rw [lift]
    exact (F.known e).mono fun _ r => r.2.2.2.1
  · rw [lift]
    exact F.marks e

theorem seed (h : Global T p f q) (hp : Good p) :
    Family T (total e (h.lifted_tail hp)) (orderedSheets e q) (ground e) :=
  ⟨(trace_regular (pairIndex e)).continuous,
    fun i _ hx => (label_mem h hp e i hx).2,
    fun _ hx => separated e h hx,fun _ hx => seed_graph e h hp hx⟩
end SmallHodge.Normal.Sections

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil Metric
open scoped Topology
variable {n m d r l k : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k}

def Resolved (T : Arrangement n r d) (U : Arrangement m l (d+1))
    (s : Fin k → HSpace n → HSpace m) : Prop :=
  ∃ (a b : ℕ) (V : Arrangement a b (d+1)) (w : HSpace a → HSpace m),
    Lifted V.B w ∧ w '' V.B = U.B ∧
    ∀ y ∈ V.B, (∀ g, y ∉ V.Y g) →
      (∀ j, w y ∉ U.Y j) ∧ ∀ i, w y ∉ s i '' T.B

def Eliminate : Prop :=
  ∀ {n m d r l k : ℕ} {T : Arrangement n r d} {U : Arrangement m l (d+1)}
    {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n},
    (∀ j, IsPreconnected (T.Y j)) → Family T U s π → Resolved T U s
variable {p : ConePoly ((d+1)+1)} {f : HSpace n → HSpace (d+1)}
  {q : HSpace n → HSpace ((d+1)+p.totalDegree)}

lemma refine_global (h : Global T p f q) {z} (ι : Fin z ≃ T.Pieces) :
    Global (T.refineBy ι) p f q := by
  refine ⟨h.1,h.2.1,?_⟩
  intro x hx
  obtain ⟨a,b⟩ := h.2.2 _ hx
  exact ⟨a,fun v nv eq off => b _ nv eq ((T.avoid ι _).mp off)⟩

lemma refine_connected {z} (ι : Fin z ≃ T.Pieces) (j) :
    IsPreconnected ((T.refineBy ι).Y j) := by
  change IsPreconnected (ι j).2.val
  obtain ⟨x,_,eq⟩ := (ι j).2.property
  rw [← eq]
  exact isPreconnected_connectedComponentIn
set_option maxHeartbeats 1200000 in
lemma Eliminate.arranged (elim : Eliminate) (h : Global T p f q) (hp : Good p)
    (conn : ∀ j, IsPreconnected (T.Y j)) : MarkedModel p := by
  let e := slotPair n ((d+1)+1)
  obtain ⟨a,b,V,w,hol,onto,safe⟩ := elim conn (seed e h hp)
  have img : w '' V.B = points T f e := onto
  have inside : MapsTo w V.B (points T f e) := fun _ hy => img.subset ⟨_,hy,rfl⟩
  have good := (projected (T := T) (f := f) e).2.comp hol inside
  refine ⟨a,b,V,traceMatrix e ∘ w,?_,?_⟩
  · intro u hu
    obtain ⟨z,hz,zu⟩ := covers e h.1 hu
    obtain ⟨y,hy,rfl⟩ := img.symm.subset hz
    exact ⟨y,hy,zu⟩
  intro z hz
  obtain ⟨v,hv⟩ := good _ z hz
  refine ⟨v,?_⟩
  filter_upwards [hz,hv] with y hy a
  refine ⟨a.1,a.2.1,a.2.2,?_⟩
  intro off zero
  have mem := inside hy.2.2
  obtain ⟨i,eq⟩ := zero_is_section h hp e mem a.2.1 a.2.2 zero
  exact (safe _ hy.2.2 off).2 i ⟨_,mapped e mem,eq.symm⟩

theorem Eliminate.separate (elim : Eliminate) : SeparateSections := by
  rintro d p hp ⟨n,r,T,f,q,h⟩
  letI : Finite T.Pieces := T.pieces_finite
  letI : Fintype T.Pieces := Fintype.ofFinite _
  let ι : Fin (Fintype.card T.Pieces) ≃ T.Pieces := (Fintype.equivFin _).symm
  exact elim.arranged (refine_global h ι) hp (refine_connected ι)

theorem Eliminate.powers (elim : Eliminate) : PowerBases := elim.separate.powers
end SmallHodge.Normal.Sections

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil Metric
open scoped Topology
variable {n m d r l k : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k}

lemma Graph.self_axis (G : Graph T U s π x i) (A : Family T U s π) :
    ∀ᶠ u in 𝓝 0, projPt (G.P.g u) ∈ s i '' T.B ↔ u 0 = 0 := by
  filter_upwards [G.P.lift.1.eventually_mem G.mem,G.along,
    Frame.lim_tail.eventually G.roots,Frame.lim_tail.eventually G.own,
    Frame.lim_tail.eventually (G.E.P.lift.1.eventually_mem G.E.mem)] with u um along roots own bm
  obtain ⟨_,v,hv⟩ := roots i (mem_group.mpr rfl)
  rw [own] at v hv
  constructor
  · rintro ⟨y,hy,eq⟩
    have val := along.symm.trans ((congrArg π eq.symm).trans (A.retraction _ _ hy))
    rw [val,eq] at hv
    have hit := (G.P.ret _ um).symm.trans
      ((congrArg G.P.h hv.symm).trans (G.P.ret _ v))
    exact congrFun hit 0
  · intro zero
    refine ⟨_,(G.E.P.lift.2.2 _ bm).2,hv.symm.trans ?_⟩
    rw [← zero,front_tail]

lemma Family.closed (A : Family T U s π) (i) : IsClosed (s i '' T.B) :=
  (T.cp.image_of_continuousOn (A.lift i).on_arrangement).isClosed

lemma Family.unique (A : Family T U s π) (none : ∀ x ∈ T.B, Function.Injective (fun j => s j x))
    (hx : x ∈ T.B) {j} (act : s i x ∈ s j '' T.B) : j = i := by
  obtain ⟨z,hz,eq⟩ := act
  have zx : z = x :=
    (A.retraction _ _ hz).symm.trans ((congrArg π eq).trans (A.retraction _ _ hx))
  subst z
  exact none _ hx eq

lemma near_chart {d' : ℕ} {B : Set (HSpace m)} {z : HSpace m} (P : LiftChart B d')
    (mem : 0 ∈ P.U) (pt : projPt (P.g 0) = z) :
    Tendsto (fun y => projPt (P.g y)) (𝓝 0) (𝓝 z) := by
  rw [← pt]
  exact (P.smooth mem).continuousAt.tendsto

theorem axial_aux {ι : Type} [Fintype ι] {h j : ℕ}
    {B : Set (HSpace m)} {Y : Fin h → Set (HSpace m)} {z : HSpace m} (P : LiftChart B j)
    (mem : 0 ∈ P.U) (pt : projPt (P.g 0) = z)
    (key : ι → Fin h) (pos : ι → Fin j)
    (inj : Function.Injective key) (one : Function.Injective pos)
    (marks : ∀ᶠ u in 𝓝 0, ∀ a, projPt (P.g u) ∈ Y a ↔
      ∃ v, key v = a ∧ u (pos v) = 0) : Nonempty (Axial B Y j z) := by
  classical
  let W := Finset.univ.image key
  have has (i : W) : ∃ v, key v = i.val := by
    obtain ⟨v,_,e⟩ := Finset.mem_image.mp i.property
    exact ⟨v,e⟩
  choose read hr using has
  have ri : Function.Injective read := fun a b h =>
    Subtype.ext ((hr a).symm.trans ((congrArg key h).trans (hr b)))
  refine ⟨P,mem,pt,W,⟨pos ∘ read,one.comp ri⟩,?_⟩
  filter_upwards [marks] with u hu
  intro a
  rw [hu]
  constructor
  · rintro ⟨v,rfl,eq⟩
    let i : W := ⟨key v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
    have id : read i = v := inj (hr i)
    exact ⟨i,rfl,show u (pos (read i)) = 0 by rwa [id]⟩
  rintro ⟨i,rfl,z⟩
  exact ⟨read i,hr i,z⟩
end SmallHodge.Normal.Sections

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil Metric
open scoped Topology
variable {n m d r l k : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k}

def together {m l k : ℕ} (B : Fin l → Set (HSpace m)) (C : Fin k → Set (HSpace m)) :
    Fin (l+k) → Set (HSpace m) :=
  (Sum.elim B C) ∘ (finSumFinEquiv : Fin l ⊕ Fin k ≃ Fin (l+k)).symm

lemma along_left {m l k : ℕ} (B : Fin l → Set (HSpace m)) (C : Fin k → Set (HSpace m))
    (j : Fin l) : together B C (finSumFinEquiv (.inl j)) = B j := by
  simp [together]

lemma along_right {m l k : ℕ} (B : Fin l → Set (HSpace m)) (C : Fin k → Set (HSpace m))
    (j : Fin k) : together B C (finSumFinEquiv (.inr j)) = C j := by
  simp [together]

lemma apart (a : Fin l) (b : Fin k) : Fin.castAdd k a ≠ Fin.natAdd l b := by
  intro h
  have eq := congrArg Fin.val h
  change a.val = l + b.val at eq
  omega

lemma apart' (a : Fin l) (b : Fin k) : Fin.natAdd l b ≠ Fin.castAdd k a := (apart a b).symm

def finished (T : Arrangement n r d) (U : Arrangement m l (d+1))
    (s : Fin k → HSpace n → HSpace m) :=
  together U.Y (fun j => s j '' T.B)

lemma Family.omit (A : Family T U s π) {p : HSpace m} (hp : p ∈ U.B)
    (absent : ∀ j, p ∉ s j '' T.B) :
    Nonempty (Axial U.B (finished T U s) ((d+1)+1) p) := by
  obtain ⟨E⟩ := U.atlas _ hp
  let σ : Fin l ⊕ Fin k ≃ Fin (l+k) := finSumFinEquiv
  let key (j : E.A) := σ (.inl j.val)
  have inj : Function.Injective key := fun _ _ e => Subtype.ext (Sum.inl.inj (σ.injective e))
  refine axial_aux E.P E.mem E.atp key E.pos inj E.pos.injective ?_
  have ev : ∀ j, ∀ᶠ u in 𝓝 0, projPt (E.P.g u) ∉ s j '' T.B := fun j =>
    (near_chart E.P E.mem E.atp).eventually ((A.closed j).isOpen_compl.eventually_mem (absent j))
  filter_upwards [E.criterion,eventually_all.mpr ev] with u crit away
  intro a
  obtain ⟨j,rfl⟩ := σ.surjective a
  cases j with
  | inl j =>
    simp [finished,together,key,σ,crit]
  | inr j =>
    simp [finished,together,key,σ,away j,apart]
set_option maxHeartbeats 920000 in
lemma Family.add (A : Family T U s π) (none : ∀ x ∈ T.B, Function.Injective (fun j => s j x))
    (hx : x ∈ T.B) (i) :
    Nonempty (Axial U.B (finished T U s) ((d+1)+1) (s i x)) := by
  obtain ⟨G⟩ := A.atlas _ hx i
  let σ : Fin l ⊕ Fin k ≃ Fin (l+k) := finSumFinEquiv
  let key (j : Option G.E.A) := j.elim (σ (.inr i)) (fun v => σ (.inl (G.tags v)))
  let pos (j : Option G.E.A) := j.elim (0 : Fin ((d+1)+1)) (fun v => (G.E.pos v).succ)
  have inj : Function.Injective key := by
    intro a b eq
    cases a <;> cases b <;> simp [key] at eq ⊢ <;> assumption
  have one : Function.Injective pos := by
    intro a b eq
    cases a <;> cases b <;> simp [pos] at eq ⊢ <;> first | assumption | exact Fin.succ_ne_zero _ eq.symm
  refine axial_aux G.P G.mem G.pt key pos inj one ?_
  have ev : ∀ j, ∀ᶠ u in 𝓝 0, projPt (G.P.g u) ∈ s j '' T.B ↔ i = j ∧ u 0 = 0 := by
    intro j
    by_cases eq : i = j
    · subst j
      simpa using G.self_axis A
    have out : s i x ∉ s j '' T.B := fun mem => eq (A.unique none hx mem).symm
    filter_upwards [(near_chart G.P G.mem G.pt).eventually
      ((A.closed j).isOpen_compl.eventually_mem out)] with y hy
    exact iff_of_false hy (fun h => eq h.1)
  filter_upwards [G.marks,eventually_all.mpr ev] with u crit away
  intro a
  obtain ⟨j,rfl⟩ := σ.surjective a
  cases j with
  | inl j =>
    simp [finished,together,key,pos,σ,crit,Option.exists,apart']
  | inr j =>
    simp [finished,together,key,pos,σ,away j,Option.exists,apart]

def Family.done (A : Family T U s π) (none : ∀ x ∈ T.B, Function.Injective (fun j => s j x)) :
    Arrangement m (l+k) (d+1) where
  B := U.B
  Y := finished T U s
  cp := U.cp
  sub i := by
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin k ≃ Fin (l+k)).surjective i
    cases j with
    | inl j => rw [finished,along_left]; exact U.sub j
    | inr j =>
      rw [finished,along_right]
      rintro _ ⟨x,hx,rfl⟩
      exact A.sub j hx
  cl i := by
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin l ⊕ Fin k ≃ Fin (l+k)).surjective i
    cases j with
    | inl j => rw [finished,along_left]; exact U.cl j
    | inr j => rw [finished,along_right]; exact A.closed j
  atlas := by
    intro p hp
    by_cases hit : ∃ i, p ∈ s i '' T.B
    · obtain ⟨i,x,hx,rfl⟩ := hit
      exact A.add none hx i
    exact A.omit hp (not_exists.mp hit)

theorem Family.solve (A : Family T U s π) (none : ∀ x ∈ T.B, Function.Injective (fun j => s j x)) :
    Resolved T U s := by
  refine ⟨m,l+k,A.done none,id,?_,Set.image_id _,?_⟩
  · intro a b hb
    exact ⟨b,hb.mono fun _ h => ⟨h.1,h.2.1,rfl⟩⟩
  intro y _ h
  change ∀ a, y ∉ finished T U s a at h
  constructor
  · intro j
    exact fun t => h (finSumFinEquiv (.inl j)) (by rw [finished,along_left]; exact t)
  intro j
  exact fun t => h (finSumFinEquiv (.inr j)) (by rw [finished,along_right]; exact t)
end SmallHodge.Normal.Sections

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil Metric
open scoped Topology
variable {n m d r l k : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k}
variable {a : Fin r}

def locusAt (T : Arrangement n r d) (s : Fin k → HSpace n → HSpace m)
    (i : Fin k) (a : Fin r) := s i '' T.Y a

lemma Family.center_closed (A : Family T U s π) (i) (a) : IsCompact (locusAt T s i a) :=
  (T.compact a).image_of_continuousOn ((A.lift i).on_arrangement.mono (T.sub a))

lemma Family.center_inside (A : Family T U s π) (i) (a) : locusAt T s i a ⊆ U.B := by
  rintro _ ⟨x,hx,rfl⟩
  exact A.sub i (T.sub a hx)

lemma Graph.center_axis (G : Graph T U s π x i) (A : Family T U s π) (v : G.E.A) :
    ∀ᶠ u in 𝓝 0, projPt (G.P.g u) ∈ locusAt T s i v.val ↔
      u 0 = 0 ∧ u (G.E.pos v).succ = 0 := by
  filter_upwards [G.self_axis A,G.along,Frame.lim_tail.eventually G.E.criterion]
    with u axis along crit
  constructor
  · rintro ⟨y,hy,eq⟩
    refine ⟨axis.mp ⟨y,T.sub _ hy,eq⟩,?_⟩
    have ey := along.symm.trans ((congrArg π eq.symm).trans (A.retraction _ _ (T.sub _ hy)))
    obtain ⟨b,be,bz⟩ := (crit v.val).mp (ey.symm ▸ hy)
    have t : b = v := Subtype.ext be
    subst b
    exact bz
  · rintro ⟨h,z⟩
    obtain ⟨y,hy,eq⟩ := axis.mpr h
    refine ⟨y,?_,eq⟩
    have ey := along.symm.trans ((congrArg π eq.symm).trans (A.retraction _ _ hy))
    rw [← ey]
    exact (crit v.val).mpr ⟨v,rfl,z⟩

theorem Family.center_charts (A : Family T U s π) (i) (a) :
    HasCharts (locusAt T s i a) d := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨G⟩ := A.atlas x (T.sub a hx) i
  let v : G.E.A := ⟨a,(G.E.active a).mpr hx⟩
  let j : Bool → Fin ((d+1)+1) := fun t => if t then 0 else (G.E.pos v).succ
  have inj : Function.Injective j := by
    intro b c t
    cases b <;> cases c <;> simp [j] at t ⊢
    exact Fin.succ_ne_zero _ t.symm
  let Q : Total d →L[ℂ] (Bool → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (j b)
  have onto : Function.Surjective Q := by
    intro w
    refine ⟨Function.extend j w 0,?_⟩
    funext t
    exact inj.extend_apply w 0 t
  have test : ∀ᶠ u in 𝓝 0, projPt (G.P.g u) ∈ locusAt T s i a ↔ Q u = 0 := by
    filter_upwards [G.center_axis A v] with u atU
    change projPt (G.P.g u) ∈ locusAt T s i v.val ↔ _
    rw [atU]
    exact ⟨fun h => funext fun b => by cases b; exact h.2; exact h.1,
      fun e => ⟨congrFun e true,congrFun e false⟩⟩
  have ready := chart_kernel (A.center_inside i a) G.mem Q onto test
  rw [show (d+1)+1 - Fintype.card Bool = d by simp] at ready
  obtain ⟨C,mem,eq⟩ := ready
  have h : projPt (C.g 0) ∈ locusAt T s i a ∩ C.V :=
    C.image.subset ⟨0,mem,rfl⟩
  rw [eq,G.pt] at h
  exact ⟨C,h.2⟩

theorem Family.center_smooth (A : Family T U s π) (i) (a) (hc : IsConnected (T.Y a)) :
    SmoothProj m d (locusAt T s i a) :=
  SmallHodge.Chow.smooth_of_charts (A.center_charts i a) (A.center_closed i a)
    (hc.image _ ((A.lift i).on_arrangement.mono (T.sub a)))
end SmallHodge.Normal.Sections

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r k : ℕ} {B Y : Set (HSpace n)}
  {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}

def Independent (a b : HomVec m) : Prop :=
  ∀ u v : ℂ, (∀ i, u * a i + v * b i = 0) → u = 0 ∧ v = 0

lemma annihilate {u v a b s t : ℂ} (nz : ¬ (u = 0 ∧ v = 0))
    (line : s * v - t * u = 0) (zero : u * a + v * b = 0) :
    s * a + t * b = 0 := by
  by_cases h : u = 0
  · have nv : v ≠ 0 := fun e => nz ⟨h,e⟩
    apply mul_left_cancel₀ nv
    linear_combination t * zero + a * line
  apply mul_left_cancel₀ h
  linear_combination s * zero - b * line
set_option maxHeartbeats 780000 in
theorem independent (sm : SmoothProj n d Y) (reg : RegularOn Y d F)
    (mem : 0 ∈ P.U) (atY : projPt (P.g 0) ∈ Y)
    (j l : Fin ((d+1)+1)) (a b : HomVec m)
    (factor : ∀ i, ∀ w : Total d,
      fderiv ℂ (value (F i) ∘ P.g) 0 w = w j * a i + w l * b i) :
    Independent a b := by
  intro u v zero
  by_contra nz
  let V := ℂ × HChartSpace ((d+1)+1)
  let L : V →ₗ[ℂ] ℂ :=
    { toFun := fun w => w.2 j * v - w.2 l * u
      map_add' := by
        intro s t
        change (s.2 j + t.2 j) * v - (s.2 l + t.2 l) * u = _
        ring
      map_smul' := by
        intro c s
        change c * s.2 j * v - c * s.2 l * u = c * (s.2 j * v - s.2 l * u)
        ring }
  let K := LinearMap.ker L
  have big : d+2 ≤ Module.finrank ℂ K := by
    have dim := L.finrank_range_add_finrank_ker
    have upper := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_self] at upper
    have total : Module.finrank ℂ V = d+3 := by
      simp [V,HChartSpace,Module.finrank_prod]
      <;> omega
    rw [total] at dim
    unfold K
    omega
  obtain ⟨Q,w,hw,eq⟩ := pointed sm (z := P.g 0) ⟨(P.lift.2.2 _ mem).1,atY⟩
  have test := reg Q w hw
  rw [eq] at test
  have rad : ∀ i, fderiv ℂ (value (F i)) (P.g 0) (P.g 0) = 0 := by
    apply (test _).mpr
    exact ⟨(1,0),by simp [tangent,augmented_apply,eq]⟩
  let J := (tangent P 0).toLinearMap.comp K.subtype
  have inj : Function.Injective J := by
    have t : Function.Injective (tangent P 0) := augmented_injective (P.lift.2.2 _ mem).1
      (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds mem)) (P.inj _ mem)
    exact t.comp Subtype.val_injective
  have sub : J.range ≤ (tangent Q w).toLinearMap.range := by
    rintro _ ⟨w',rfl⟩
    apply (test _).mp
    intro i
    have dg := P.lift.2.1.differentiableAt (P.lift.1.mem_nhds mem)
    have de := ((diff_value (F i) _).hasFDerivAt.comp 0 dg.hasFDerivAt).fderiv
    have dh : fderiv ℂ (value (F i)) (P.g 0) (fderiv ℂ P.g 0 w'.val.2) = 0 := by
      have h := factor i w'.val.2
      rw [de] at h
      exact h.trans (annihilate nz (show w'.val.2 j * v - w'.val.2 l * u = 0 from w'.property)
        (zero i))
    change fderiv ℂ (value (F i)) (P.g 0) (tangent P 0 w'.val) = 0
    rw [tangent,augmented_apply,map_add,map_smul,rad,dh,smul_zero,add_zero]
  have le := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,tangent_rank hw] at le
  omega
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r k : ℕ} {B Y : Set (HSpace n)}
  {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}

lemma along_axis {g : Base d → ℂ} {j : Fin (d+1)}
    (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ g y ∧ (y j = 0 → g y = 0)) :
    ∃ a : Base d → ℂ, ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ a y ∧ y j * a y = g y := by
  obtain ⟨U,sub,op,mem⟩ := _root_.mem_nhds_iff.mp h
  let Q : Base d →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have ne : fderiv ℂ Q 0 ≠ 0 := by
    rw [Q.hasFDerivAt.fderiv]
    intro eq
    have val := DFunLike.congr_fun eq (1 : Base d)
    exact one_ne_zero (show (1:ℂ) = 0 from val)
  exact transverse_division (σ := Q) op mem (fun _ _ => Q.differentiableAt)
    (fun _ => ⟨Q.contDiff.contDiffAt,ne⟩) (fun _ t => (sub t).1) (fun _ t => (sub t).2)

def erase (j : Fin (d+1)) : Base d →L[ℂ] Base d :=
  ContinuousLinearMap.pi fun i => if i = j then 0 else ContinuousLinearMap.proj i

lemma erase_apply (j i : Fin (d+1)) (y : Base d) :
    erase j y i = if i = j then 0 else y i := by
  by_cases eq : i = j <;> simp [erase,eq]

lemma erase_of_zero {j : Fin (d+1)} {y : Base d} (hj : y j = 0) :
    erase j y = y := by
  funext i
  rw [erase_apply]
  split
  · subst i
    exact hj.symm
  rfl

lemma from_axes {g : Base d → ℂ} {j l : Fin (d+1)}
    (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ g y ∧ (y j = 0 → y l = 0 → g y = 0)) :
    ∃ a b : Base d → ℂ, ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ a y ∧
      DifferentiableAt ℂ b y ∧ y j * a y + y l * b y = g y := by
  have lim : Tendsto (erase l) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (erase l).continuous.tendsto 0
  have res : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ (g ∘ erase l) y ∧
      (y j = 0 → (g ∘ erase l) y = 0) := by
    filter_upwards [lim.eventually h] with y hy
    exact ⟨hy.1.comp y (erase l).differentiableAt,fun z =>
      hy.2 (by simp [erase_apply,z]) (by simp [erase_apply])⟩
  have rem : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ (g - g ∘ erase l) y ∧
      (y l = 0 → (g - g ∘ erase l) y = 0) := by
    filter_upwards [h,res] with y hy r
    exact ⟨hy.1.sub r.1,fun z => by simp [erase_of_zero z]⟩
  obtain ⟨a,ha⟩ := along_axis res
  obtain ⟨b,hb⟩ := along_axis rem
  refine ⟨a,b,?_⟩
  filter_upwards [ha,hb] with y da db
  exact ⟨da.1,db.1,by rw [da.2,db.2,Pi.sub_apply]; abel⟩

lemma jet {d : ℕ} {g a b : Base d → ℂ} {j l : Fin (d+1)}
    (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ a y ∧
      DifferentiableAt ℂ b y ∧ y j * a y + y l * b y = g y)
    (w : Base d) : fderiv ℂ g 0 w = w j * a 0 + w l * b 0 := by
  let Q (i : Fin (d+1)) : Base d →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have e : g =ᶠ[𝓝 0] ((Q j : Base d → ℂ) * a + (Q l : Base d → ℂ) * b) :=
    h.mono fun _ t => t.2.2.symm
  have left := (Q j).hasFDerivAt.mul h.self_of_nhds.1.hasFDerivAt
  have right := (Q l).hasFDerivAt.mul h.self_of_nhds.2.1.hasFDerivAt
  rw [e.fderiv_eq,(left.add right).fderiv]
  simp only [map_zero,zero_mul,zero_add,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  change a 0 * w j + b 0 * w l = _
  ring
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r k : ℕ} {B Y : Set (HSpace n)}
  {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}

def forms (F : Fin (m+1) → ConePoly n) (z : HomVec n) : HomVec m :=
  fun i => value (F i) z

structure SplittingAt (P : LiftChart B ((d+1)+1)) (F : Fin (m+1) → ConePoly n)
    (j l : Fin ((d+1)+1)) where
  a : Total d → HomVec m
  b : Total d → HomVec m
  ind : Independent (a 0) (b 0)
  split : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ a y ∧ DifferentiableAt ℂ b y ∧
    forms F (P.g y) = y j • a y + y l • b y

lemma factor_chart (sm : SmoothProj n d Y) (reg : RegularOn Y d F)
    (cut : CutBy Y F) (mem : 0 ∈ P.U) {j l : Fin ((d+1)+1)}
    (hit : ∀ᶠ u in 𝓝 0, projPt (P.g u) ∈ Y ↔ u j = 0 ∧ u l = 0) :
    Nonempty (SplittingAt P F j l) := by
  have valid : ∀ i, ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ (value (F i) ∘ P.g) y ∧
      (y j = 0 → y l = 0 → value (F i) (P.g y) = 0) := by
    intro i
    filter_upwards [hit,P.lift.1.eventually_mem mem] with u hu um
    have dg := P.lift.2.1.differentiableAt (P.lift.1.mem_nhds um)
    exact ⟨(diff_value _ _).comp u dg,fun ej el =>
      (cut _ (P.lift.2.2 _ um).1).mp (hu.mpr ⟨ej,el⟩) i⟩
  choose a b good using fun i => from_axes (g := value (F i) ∘ P.g) (j := j) (l := l) (valid i)
  refine ⟨fun y i => a i y,fun y i => b i y,
    independent sm reg mem (hit.self_of_nhds.mpr ⟨rfl,rfl⟩) j l _ _ (fun i => jet (good i)),?_⟩
  filter_upwards [eventually_all.mpr good] with y hy
  exact ⟨differentiableAt_pi.mpr (fun i => (hy i).1),
    differentiableAt_pi.mpr (fun i => (hy i).2.1),funext fun i => (hy i).2.2.symm⟩
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r k s : ℕ} {B Y : Set (HSpace n)}
  {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}

structure RegularCenter (B Y : Set (HSpace n)) (d : ℕ)
    (F : Fin (m+1) → ConePoly n) : Prop where
  cp : IsCompact B
  charts : HasCharts B ((d+1)+1)
  sub : Y ⊆ B
  sm : SmoothProj n d Y
  hom : ∃ k : ℕ, ∀ i, (F i).IsHomogeneous k
  cut : CutBy Y F
  reg : RegularOn Y d F

theorem choose_center {Y : Set (HSpace n)} (cp : IsCompact B) (ch : HasCharts B ((d+1)+1))
    (sub : Y ⊆ B) (sm : SmoothProj n d Y) :
    ∃ (m : ℕ) (F : Fin (m+1) → ConePoly n), RegularCenter B Y d F := by
  obtain ⟨e,c,F,_,hom,cut,reg⟩ := regular_equations sm (e := 1) one_pos
  cases c with
  | zero =>
    obtain ⟨p,hp⟩ := sm.2.1.nonempty
    obtain ⟨Q,mq⟩ := ch _ (sub hp)
    obtain ⟨u,eu⟩ := Q.coordinate ⟨sub hp,mq⟩
    obtain ⟨i,_⟩ := restricted_detect sm (F := F) reg (by omega) Q u (by rw [eu]; exact hp)
    exact Fin.elim0 i
  | succ c =>
    exact ⟨c,F,cp,ch,sub,sm,⟨_,hom⟩,cut,reg⟩
variable (e : SegreIndex n m s)

def graphOver (e : SegreIndex n m s) (B : Set (HSpace n)) (F : Fin (m+1) → ConePoly n) :
    Set (HSpace s) :=
  {p | ∃ z : HomVec n, z ≠ 0 ∧ projPt z ∈ B ∧ forms F z ≠ 0 ∧
    p = kron e (projPt z,projPt (forms F z))}

def space (e : SegreIndex n m s) (B : Set (HSpace n)) (F : Fin (m+1) → ConePoly n) :=
  closure (graphOver e B F)

lemma graph_info (C : RegularCenter B Y d F) {z : HomVec n} (nz : z ≠ 0) :
    forms F z = 0 ↔ projPt z ∈ Y := by
  rw [C.cut _ nz]
  exact ⟨fun e i => congrFun e i,fun h => funext h⟩

lemma contained (C : RegularCenter B Y d F) :
    space e B F ⊆ kron e '' (B ×ˢ (Branch.ambient m).S) := by
  apply closure_minimal
  · rintro _ ⟨z,nz,hz,nf,rfl⟩
    exact ⟨_,⟨hz,⟨_,nf,rfl⟩⟩,rfl⟩
  exact ((C.cp.prod (Branch.ambient m).compact).image (kron e).continuous).isClosed

lemma compact_space (C : RegularCenter B Y d F) : IsCompact (space e B F) :=
  ((C.cp.prod (Branch.ambient m).compact).image (kron e).continuous).of_isClosed_subset
    isClosed_closure (contained e C)

lemma space_rep (C : RegularCenter B Y d F) {p} (hp : p ∈ space e B F) :
    ∃ z : HomVec n, ∃ w : HomVec m, z ≠ 0 ∧ projPt z ∈ B ∧ w ≠ 0 ∧
      p = projPt (tensor e z w) := by
  obtain ⟨⟨x,q⟩,hx,h⟩ := contained e C hp
  obtain ⟨w,nw,ew⟩ := hx.2
  obtain ⟨P,mem⟩ := C.charts _ hx.1
  obtain ⟨u,eu⟩ := P.coordinate ⟨hx.1,mem⟩
  refine ⟨_,_,(P.lift.2.2 _ u).1,(P.lift.2.2 _ u).2,nw,h.symm.trans ?_⟩
  change projPt (P.g (P.h x)) = x at eu
  change projPt w = q at ew
  rw [tensor_proj,eu,ew]

lemma maps_ground (C : RegularCenter B Y d F) : MapsTo (ground e) (space e B F) B := by
  intro p hp
  obtain ⟨z,w,nz,hz,nw,rfl⟩ := space_rep e C hp
  rwa [(tensor_read e nz nw).1]

lemma lift_ground (C : RegularCenter B Y d F) : Lifted (space e B F) (ground e) := by
  have h : TensorSupport (pairIndex e) (space e B F) := by
    intro p hp
    obtain ⟨z,w,nz,_,nw,rfl⟩ := space_rep e C hp
    refine ⟨w,z,nw,nz,?_⟩
    apply congrArg projPt
    funext l
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective l
    change tensor e _ _ (e (i,j)) = tensor (pairIndex e) _ _ (pairIndex e (j,i))
    rw [tensor_apply,tensor_apply,mul_comm]
  exact h.lift
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d : ℕ} {a b w : HomVec m} {u v : ℂ}

abbrev Ix (m : ℕ) := Fin (m+1) × Fin (m+1) × Fin (m+1)

def det (i : Ix m) (b : HomVec m) (Q : HSpace m) : ℂ :=
  Q (i.1,i.2.2) * b i.2.1 - Q (i.2.1,i.2.2) * b i.1

def slope (i : Ix m) (a b : HomVec m) (Q : HSpace m) := -det i a Q / det i b Q

lemma Independent.first (h : Independent a b) : a ≠ 0 := by
  intro z
  exact one_ne_zero (h 1 0 (by simp [z])).1

lemma Independent.swap (h : Independent a b) : Independent b a := by
  intro u v e
  exact (h v u (fun i => (add_comm _ _).trans (e i))).symm

lemma Independent.nonzero (h : Independent a b) (t : ℂ) : a + t • b ≠ 0 := by
  intro z
  exact one_ne_zero (h 1 t (fun i => by rw [one_mul]; exact congrFun z i)).1

lemma Independent.pivot (h : Independent a b) (nw : w ≠ 0) :
    (∃ i, det i b (projPt w) ≠ 0) ∨ (∃ i, det i a (projPt w) ≠ 0) := by
  by_contra! no
  obtain ⟨p,np⟩ := Function.ne_iff.mp nw
  have t : projPt w (p,p) ≠ 0 := (diagonal_iff _ nw p).mpr np
  have e (j) : b p * a j + (-a p) * b j = 0 := by
    apply mul_left_cancel₀ t
    have H := no.2 (p,j,p)
    have K := no.1 (p,j,p)
    change projPt w (p,p) * a j - projPt w (j,p) * a p = 0 at H
    change projPt w (p,p) * b j - projPt w (j,p) * b p = 0 at K
    linear_combination b p * H - a p * K
  have za : a p = 0 := neg_eq_zero.mp (h _ _ e).2
  apply h.first
  funext j
  have H := no.2 (p,j,p)
  change projPt w (p,p) * a j - projPt w (j,p) * a p = 0 at H
  simpa [za,t] using H

lemma det_linear (i : Ix m) (eq : w = u • a + v • b) :
    u * det i a (projPt w) + v * det i b (projPt w) = 0 := by
  calc
    _ = projPt w (i.1,i.2.2) * (u * a i.2.1 + v * b i.2.1) -
      projPt w (i.2.1,i.2.2) * (u * a i.1 + v * b i.1) := by unfold det; ring
    _ = projPt w (i.1,i.2.2) * w i.2.1 - projPt w (i.2.1,i.2.2) * w i.1 := by
      rw [show u * a i.2.1 + v * b i.2.1 = w i.2.1 from (congrFun eq _).symm,
        show u * a i.1 + v * b i.1 = w i.1 from (congrFun eq _).symm]
    _ = 0 := by unfold projPt; ring

theorem slope_value {i : Ix m} (eq : w = u • a + v • b)
    (nw : w ≠ 0) (den : det i b (projPt w) ≠ 0) :
    u ≠ 0 ∧ u * slope i a b (projPt w) = v := by
  have h := det_linear i eq
  have hn : u ≠ 0 := by
    intro bad
    rw [bad,zero_mul,zero_add] at h
    have zv := (mul_eq_zero.mp h).resolve_right den
    exact nw (by rw [eq,bad,zv,zero_smul,zero_smul,zero_add])
  refine ⟨hn,?_⟩
  rw [slope,← mul_div_assoc,div_eq_iff den]
  linear_combination -h

lemma recover_slope {i : Ix m} (t : ℂ) (nw : a + t • b ≠ 0)
    (den : det i b (projPt (a + t • b)) ≠ 0) :
    slope i a b (projPt (a + t • b)) = t := by
  simpa only [one_mul] using (slope_value (u := 1) (v := t) (a := a) (b := b)
    (by rw [one_smul]) nw den).2
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d : ℕ} {a b w : HomVec m} {u v : ℂ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {y : E} {Q : E → HSpace m} {A B : E → HomVec m} {i : Ix m}

lemma det_smooth (i : Ix m) (dQ : DifferentiableAt ℝ Q y) (db : DifferentiableAt ℝ B y) :
    DifferentiableAt ℝ (fun x => det i (B x) (Q x)) y :=
  ((differentiableAt_pi.mp dQ (i.1,i.2.2)).mul
    (differentiableAt_pi.mp db i.2.1)).sub ((differentiableAt_pi.mp dQ (i.2.1,i.2.2)).mul
      (differentiableAt_pi.mp db i.1))

lemma slope_smooth (dQ : DifferentiableAt ℝ Q y)
    (da : DifferentiableAt ℝ A y) (db : DifferentiableAt ℝ B y)
    (den : det i (B y) (Q y) ≠ 0) :
    DifferentiableAt ℝ (fun x => slope i (A x) (B x) (Q x)) y := by
  simp only [slope,div_eq_mul_inv]
  exact (det_smooth i dQ da).neg.mul ((det_smooth i dQ db).inv den)
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r k s : ℕ} {B Y : Set (HSpace n)}
  {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}

theorem closure_identity {M : Type} [TopologicalSpace M] [T2Space M]
    {A : Set M} {x : M} {g : M → M}
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧ (y ∈ A → g y = y)) :
    ∀ᶠ y in 𝓝 x, y ∈ closure A → g y = y := by
  filter_upwards [h.eventually_nhds] with y hy
  intro mem
  haveI : NeBot (𝓝[A] y) := mem_closure_iff_nhdsWithin_neBot.mp mem
  have l : Tendsto g (𝓝[A] y) (𝓝 (g y)) := hy.self_of_nhds.1.continuousWithinAt
  have r : Tendsto g (𝓝[A] y) (𝓝 y) := by
    have idt : Tendsto id (𝓝[A] y) (𝓝 y) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine idt.congr' ?_
    filter_upwards [self_mem_nhdsWithin,hy.filter_mono nhdsWithin_le_nhds] with z za hz
    exact (hz.2 za).symm
  exact tendsto_nhds_unique l r

lemma chart_closure {A : Set (HSpace s)} {g : Total d → HomVec s} {H : HSpace s → Total d}
    (good : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ g u ∧ g u ≠ 0 ∧
      projPt (g u) ∈ closure A ∧ H (projPt (g u)) = u)
    (reg : ∀ᶠ p in 𝓝 (projPt (g 0)), DifferentiableAt ℝ H p ∧
      (p ∈ A → projPt (g (H p)) = p)) :
    ∃ P : LiftChart (closure A) ((d+1)+1), 0 ∈ P.U ∧ P.g = g := by
  have h0 := good.self_of_nhds.2.2.2
  have lim : Tendsto H (𝓝 (projPt (g 0))) (𝓝 0) := by
    simpa only [h0] using reg.self_of_nhds.1.continuousAt.tendsto
  have ev : ∀ᶠ p in 𝓝 (projPt (g 0)), ContinuousAt (fun q => projPt (g (H q))) p ∧
      (p ∈ A → projPt (g (H p)) = p) := by
    filter_upwards [reg,lim.eventually good] with p hp ok
    exact ⟨((proj_smooth ok.2.1).continuousAt.comp ok.1.continuousAt).comp hp.1.continuousAt,hp.2⟩
  refine Kummer.realize good ?_
  filter_upwards [reg,closure_identity ev] with p hp ok
  exact ⟨hp.1,ok⟩

lemma forms_deriv (F : Fin (m+1) → ConePoly n) : Differentiable ℂ (forms F) :=
  fun z => differentiableAt_pi.mpr fun i => diff_value (F i) z

lemma der_tensor {a : Base d → HomVec n} {b : Base d → HomVec m} {u : Base d}
    (e : SegreIndex n m s) (da : DifferentiableAt ℂ a u) (db : DifferentiableAt ℂ b u) :
    DifferentiableAt ℂ (fun v => tensor e (a v) (b v)) u :=
  differentiableAt_pi.mpr fun i =>
    (differentiableAt_pi.mp da (e.symm i).1).mul (differentiableAt_pi.mp db (e.symm i).2)
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r k s : ℕ} {B Y : Set (HSpace n)}
  {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}
variable (e : SegreIndex n m s)

lemma point_read {z : HomVec n} {w : HomVec m} (nz : z ≠ 0) (nw : w ≠ 0) :
    ground e (kron e (projPt z,projPt w)) = projPt z ∧
    traceMatrix e (kron e (projPt z,projPt w)) = projPt w := by
  rw [← tensor_proj]
  exact tensor_read _ nz nw

lemma ordinary_value (C : RegularCenter B Y d F) {p : HSpace s} (hp : p ∈ graphOver e B F)
    {z : HomVec n} (nz : z ≠ 0) (eq : projPt z = ground e p) :
    kron e (projPt z,projPt (forms F z)) = p := by
  obtain ⟨w,nw,hw,nf,rfl⟩ := hp
  rw [(point_read e nw nf).1] at eq
  obtain ⟨k,hom⟩ := C.hom
  have hit : projPt (forms F z) = projPt (forms F w) := projectTuple_eq hom nz nw eq
  rw [eq,hit]

lemma dg : Differentiable ℝ (ground e) := (trace_regular (pairIndex e)).differentiable (by simp)
lemma dt : Differentiable ℝ (traceMatrix e) := (trace_regular e).differentiable (by simp)
set_option maxHeartbeats 980000 in
theorem off_value (C : RegularCenter B Y d F) {p : HSpace s} (hp : p ∈ space e B F)
    {z : HomVec n} (nz : z ≠ 0) (eq : projPt z = ground e p) (nf : forms F z ≠ 0) :
    kron e (projPt z,projPt (forms F z)) = p := by
  have q := maps_ground e C hp
  obtain ⟨L,mem⟩ := C.charts _ q
  obtain ⟨u,eu⟩ := L.coordinate ⟨q,mem⟩
  obtain ⟨H,h0,back,_⟩ := local_chart_inverse L u
  rw [eu] at h0 back
  let read := H ∘ ground e
  let w := L.g ∘ read
  let g (t : HSpace s) := kron e (projPt (w t),projPt (forms F (w t)))
  have we : projPt (w p) = ground e p := by
    simp only [w,read,Function.comp_apply,h0,eu]
  have wn : w p ≠ 0 := by
    simp only [w,read,Function.comp_apply,h0]
    exact (L.lift.2.2 _ u).1
  have clear : ground e p ∉ Y := fun h => nf ((graph_info C nz).mpr (eq.symm ▸ h))
  have nf0 : forms F (w p) ≠ 0 := fun h => clear (we ▸ (graph_info C wn).mp h)
  have lim := (dg e p).continuousAt.tendsto
  have hr : Tendsto read (𝓝 p) (𝓝 (L.h (ground e p))) := by
    simpa only [h0] using back.self_of_nhds.1.continuousAt.tendsto.comp lim
  have ev : ∀ᶠ t in 𝓝 p, ContinuousAt w t ∧ (ground e t ∈ B → projPt (w t) = ground e t) := by
    filter_upwards [lim.eventually back,hr.eventually (L.lift.1.eventually_mem u)] with t b v
    have ct := (L.lift.2.1.differentiableAt (L.lift.1.mem_nhds v)).continuousAt
    exact ⟨ct.comp (b.1.continuousAt.comp (dg e t).continuousAt),b.2⟩
  have reg : ∀ᶠ t in 𝓝 p, ContinuousAt g t ∧ (t ∈ graphOver e B F → g t = t) := by
    have cw := ev.self_of_nhds.1
    have cf := (forms_deriv F (w p)).continuousAt.comp cw
    filter_upwards [ev,cw.eventually_ne wn,cf.eventually_ne nf0] with t a nw nf'
    have d1 := (proj_smooth nw).continuousAt.comp a.1
    have d2 := (proj_smooth nf').continuousAt.comp ((forms_deriv F (w t)).continuousAt.comp a.1)
    exact ⟨(kron e).continuous.continuousAt.comp (d1.prodMk d2),fun m =>
      ordinary_value e C m nw (a.2 (maps_ground e C (subset_closure m)))⟩
  have fix := (closure_identity reg).self_of_nhds hp
  obtain ⟨k,hom⟩ := C.hom
  have hit : projPt (forms F z) = projPt (forms F (w p)) :=
    projectTuple_eq hom nz wn (eq.trans we.symm)
  rw [hit,eq,← we]
  exact fix

def outward (e : SegreIndex n m s) (P : LiftChart B ((d+1)+1)) (F : Fin (m+1) → ConePoly n)
    (u : Total d) := tensor e (P.g u) (forms F (P.g u))

theorem outward_near (mem : 0 ∈ P.U) (nf : forms F (P.g 0) ≠ 0) :
    ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ (outward e P F) u ∧ outward e P F u ≠ 0 ∧
      projPt (outward e P F u) ∈ graphOver e B F ∧
      ground e (projPt (outward e P F u)) = projPt (P.g u) := by
  have c := (forms_deriv F _).continuousAt.comp
    (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds mem)).continuousAt
  filter_upwards [P.lift.1.eventually_mem mem,c.eventually_ne nf] with y hy ny
  obtain ⟨ng,hg⟩ := P.lift.2.2 _ hy
  have dg := P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hy)
  exact ⟨der_tensor e dg ((forms_deriv F _).comp y dg),tensor_ne e ng ny,
    ⟨_,ng,hg,ny,tensor_proj _ _ _⟩,(tensor_read e ng ny).1⟩
set_option maxHeartbeats 760000 in
theorem outward_chart (C : RegularCenter B Y d F) (mem : 0 ∈ P.U)
    (nf : forms F (P.g 0) ≠ 0) :
    ∃ L : LiftChart (space e B F) ((d+1)+1), 0 ∈ L.U ∧ L.g = outward e P F := by
  obtain ⟨H,h0,back,inv⟩ := local_chart_inverse P mem
  have ok := outward_near e mem nf
  let z := projPt (outward e P F 0)
  have g0 : ground e z = projPt (P.g 0) := ok.self_of_nhds.2.2.2
  have lim : Tendsto (ground e) (𝓝 z) (𝓝 (projPt (P.g 0))) := by
    rw [← g0]
    exact (dg e z).continuousAt.tendsto
  have hr : Tendsto (H ∘ ground e) (𝓝 z) (𝓝 0) := by
    simpa only [h0] using back.self_of_nhds.1.continuousAt.tendsto.comp lim
  refine chart_closure (A := graphOver e B F) (H := H ∘ ground e) ?_ ?_
  · filter_upwards [ok,inv] with u a b
    exact ⟨a.1,a.2.1,subset_closure a.2.2.1,(congrArg H a.2.2.2).trans b⟩
  filter_upwards [lim.eventually back,hr.eventually (P.lift.1.eventually_mem mem)] with p hp hm
  refine ⟨hp.1.comp p (dg e p),?_⟩
  intro mem
  rw [outward,tensor_proj]
  exact ordinary_value e C mem (P.lift.2.2 _ hm).1 (hp.2 (maps_ground e C (subset_closure mem)))
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r k s : ℕ} {B Y : Set (HSpace n)}
  {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}
variable {j l : Fin (d+1)} {u : Base d} {t c : ℂ}

def put (l : Fin (d+1)) (u : Base d) (v : ℂ) : Base d :=
  fun i => if i = l then v else u i

@[simp] lemma put_same : put l u t l = t := if_pos rfl

lemma put_other (ne : j ≠ l) : put l u t j = u j := if_neg ne

@[simp] lemma put_old : put l u (u l) = u := by
  funext i
  by_cases e : i = l <;> simp [put,e]

def bend (j l : Fin (d+1)) (c : ℂ) (u : Base d) := put l u (u j * (u l + c))

lemma bend_zero (j l : Fin (d+1)) (c : ℂ) : bend j l c 0 = 0 := by
  simp only [bend,Pi.zero_apply,zero_mul]
  exact put_old (u := (0 : Base d)) (l := l)

lemma bend_left : put l (bend j l c u) (u l + c - c) = u := by
  funext i
  by_cases e : i = l <;> simp [put,bend,e]

lemma bend_right (ne : j ≠ l) (eq : u j * t = u l) :
    bend j l c (put l u (t - c)) = u := by
  simp only [bend,put_other ne,put_same,sub_add_cancel,eq]
  funext i
  by_cases e : i = l <;> simp [put,e]

lemma put_deriv {E 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 ℂ] {a : E → Base d} {b : E → ℂ} {x : E}
    (l : Fin (d+1)) (da : DifferentiableAt 𝕜 a x) (db : DifferentiableAt 𝕜 b x) :
    DifferentiableAt 𝕜 (fun y => put l (a y) (b y)) x := by
  apply differentiableAt_pi.mpr
  intro i
  by_cases e : i = l
  · simpa only [put,e,if_true] using db
  simpa only [put,if_neg e] using differentiableAt_pi.mp da i

lemma bend_diff (j l : Fin (d+1)) (c : ℂ) : Differentiable ℂ (bend j l c) := by
  intro u
  have val (i : Fin (d+1)) : DifferentiableAt ℂ (fun x : Base d => x i) u :=
    differentiableAt_pi.mp differentiableAt_id i
  exact put_deriv l differentiableAt_id ((val j).mul ((val l).add_const c))

lemma bend_lim (j l : Fin (d+1)) (c : ℂ) : Tendsto (bend j l c) (𝓝 0) (𝓝 0) := by
  simpa only [bend_zero] using (bend_diff j l c 0).continuousAt.tendsto

lemma extend_axis {M : Type} [TopologicalSpace M] {g : Base d → M}
    {V : Set M} {x : Base d}
    (reg : ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧ (y j ≠ 0 → g y ∈ V)) :
    ∀ᶠ y in 𝓝 x, g y ∈ closure V := by
  filter_upwards [reg.eventually_nhds] with y hy
  by_cases n : y j ≠ 0
  · exact subset_closure (hy.self_of_nhds.2 n)
  have z := not_ne_iff.mp n
  have ct : ContinuousAt (fun t : ℂ => put j y t) 0 :=
    (put_deriv (𝕜 := ℂ) j (differentiableAt_const y) differentiableAt_id).continuousAt
  have lim : Tendsto (fun t : ℂ => put j y t) (𝓝[≠] 0) (𝓝 y) := by
    have e : put j y 0 = y := by rw [← z,put_old]
    simpa only [e] using (ct.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)).tendsto
  refine mem_closure_of_tendsto (hy.self_of_nhds.1.tendsto.comp lim) ?_
  filter_upwards [lim.eventually hy,self_mem_nhdsWithin] with t h ht
  exact h.2 (by rw [put_same];exact ht)
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r k s : ℕ} {B Y : Set (HSpace n)}
  {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}
variable {j l : Fin ((d+1)+1)}
  (e : SegreIndex n m s)

namespace SplittingAt
variable (D : SplittingAt P F j l)

def swapped : SplittingAt P F l j where
  a := D.b
  b := D.a
  ind := D.ind.swap
  split := D.split.mono fun _ h =>
    ⟨h.2.1,h.1,h.2.2.trans (add_comm _ _)⟩

def direction (c : ℂ) (u : Total d) : HomVec m :=
  D.a (bend j l c u) + (u l + c) • D.b (bend j l c u)

def lift (e : SegreIndex n m s) (c : ℂ) (u : Total d) :=
  tensor e (P.g (bend j l c u)) (D.direction c u)

lemma at_zero (c : ℂ) : D.direction c 0 = D.a 0 + c • D.b 0 := by
  simp [direction,bend_zero]

lemma lift_zero (c : ℂ) :
    projPt (D.lift e c 0) = kron e (projPt (P.g 0),projPt (D.a 0 + c • D.b 0)) := by
  rw [lift,tensor_proj,at_zero,bend_zero]

lemma variation (c : ℂ) :
    ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ (D.direction c) u ∧ D.direction c u ≠ 0 := by
  have smooth : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ (D.direction c) u := by
    filter_upwards [(bend_lim j l c).eventually D.split] with u a
    have dl : DifferentiableAt ℂ (fun y : Total d => y l) u :=
      differentiableAt_pi.mp differentiableAt_id l
    have dy := bend_diff j l c u
    exact (a.1.comp u dy).add ((dl.add_const c).smul (a.2.1.comp u dy))
  have nz : D.direction c 0 ≠ 0 := by rw [at_zero]; exact D.ind.nonzero c
  exact smooth.and (smooth.self_of_nhds.continuousAt.eventually_ne nz)

lemma factored (ne : j ≠ l) (c : ℂ) :
    ∀ᶠ u in 𝓝 0, forms F (P.g (bend j l c u)) = u j • D.direction c u := by
  filter_upwards [(bend_lim j l c).eventually D.split] with u h
  rw [h.2.2,direction,smul_add,smul_smul]
  simp only [bend,put_other ne,put_same]

lemma prepared (mem : 0 ∈ P.U) (ne : j ≠ l) (c : ℂ) :
    ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ (D.lift e c) u ∧ D.lift e c u ≠ 0 ∧
      ground e (projPt (D.lift e c u)) = projPt (P.g (bend j l c u)) ∧
      traceMatrix e (projPt (D.lift e c u)) = projPt (D.direction c u) ∧
      (u j ≠ 0 → projPt (D.lift e c u) ∈ graphOver e B F) := by
  filter_upwards [(bend_lim j l c).eventually (P.lift.1.eventually_mem mem),
    D.variation c,D.factored ne c] with u hu a eq
  obtain ⟨ng,hg⟩ := P.lift.2.2 _ hu
  have dg := (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hu)).comp u (bend_diff j l c u)
  obtain ⟨fst,snd⟩ := tensor_read e ng a.2
  refine ⟨der_tensor e dg a.1,tensor_ne e ng a.2,fst,snd,?_⟩
  intro nz
  exact ⟨_,ng,hg,by rw [eq]; exact smul_ne_zero nz a.2,by rw [eq,projPt_smul _ nz,lift,tensor_proj]⟩

lemma inside (mem : 0 ∈ P.U) (ne : j ≠ l) (c : ℂ) :
    ∀ᶠ u in 𝓝 0, projPt (D.lift e c u) ∈ space e B F := by
  apply extend_axis (j := j)
  filter_upwards [D.prepared e mem ne c] with u h
  exact ⟨(proj_smooth h.2.1).continuousAt.comp h.1.continuousAt,h.2.2.2.2⟩
end SplittingAt
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r k s : ℕ} {B Y : Set (HSpace n)}
  {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}
variable {j l : Fin ((d+1)+1)} (e : SegreIndex n m s)

namespace SplittingAt
variable (D : SplittingAt P F j l)

def angle (i : Ix m) (u : Total d) (p : HSpace s) :=
  slope i (D.a u) (D.b u) (traceMatrix e p)

def inverse (i : Ix m) (c : ℂ) (H : HSpace n → Total d) (p : HSpace s) : Total d :=
  let u := H (ground e p)
  put l u (D.angle e i u p - c)

lemma no_center (C : RegularCenter B Y d F) {p : HSpace s} (hp : p ∈ graphOver e B F) :
    ground e p ∉ Y := by
  obtain ⟨z,nz,_,nf,rfl⟩ := hp
  rw [(point_read e nz nf).1]
  exact fun hy => nf ((graph_info C nz).mpr hy)
set_option maxHeartbeats 860000 in
theorem inverse_point (C : RegularCenter B Y d F) (ne : j ≠ l)
    {i : Ix m} {p : HSpace s} (hp : p ∈ graphOver e B F)
    {u : Total d} (mem : u ∈ P.U) (eq : projPt (P.g u) = ground e p)
    (sl : forms F (P.g u) = u j • D.a u + u l • D.b u)
    (hit : det i (D.b u) (traceMatrix e p) ≠ 0) (c : ℂ) :
    projPt (D.lift e c (put l u (D.angle e i u p - c))) = p := by
  have nz := (P.lift.2.2 _ mem).1
  have nf : forms F (P.g u) ≠ 0 := fun z =>
    no_center e C hp (eq ▸ (graph_info C nz).mp z)
  have pt := ordinary_value e C hp nz eq
  have tr : traceMatrix e p = projPt (forms F (P.g u)) :=
    (congrArg (traceMatrix e) pt.symm).trans (point_read e nz nf).2
  rw [tr] at hit
  have a : u j ≠ 0 ∧ u j * D.angle e i u p = u l := by
    rw [angle,tr]
    exact slope_value sl nf hit
  have hom : forms F (P.g u) = u j • (D.a u + D.angle e i u p • D.b u) := by
    rw [smul_add,smul_smul,a.2,sl]
  rw [lift,tensor_proj,direction,bend_right ne a.2,put_same,sub_add_cancel]
  exact (congrArg (fun w => kron e (projPt (P.g u),w))
    ((projPt_smul _ a.1).symm.trans (congrArg projPt hom.symm))).trans pt
set_option maxHeartbeats 1100000 in
theorem backwards (C : RegularCenter B Y d F) (ne : j ≠ l) (mem : 0 ∈ P.U)
    {H : HSpace n → Total d} (h0 : H (projPt (P.g 0)) = 0)
    (back : ∀ᶠ t in 𝓝 (projPt (P.g 0)), DifferentiableAt ℝ H t ∧
      (t ∈ B → projPt (P.g (H t)) = t))
    {p : HSpace s} (base : ground e p = projPt (P.g 0)) {i : Ix m}
    (hit : det i (D.b 0) (traceMatrix e p) ≠ 0) (c : ℂ) :
    ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ (D.inverse e i c H) y ∧
      (y ∈ graphOver e B F → projPt (D.lift e c (D.inverse e i c H y)) = y) := by
  let R := H ∘ ground e
  have lim : Tendsto (ground e) (𝓝 p) (𝓝 (projPt (P.g 0))) := by
    rw [← base]
    exact (dg e p).continuousAt.tendsto
  have dp : DifferentiableAt ℝ R p := by
    have a := back.self_of_nhds.1
    rw [← base] at a
    exact a.comp p (dg e p)
  have r0 : R p = 0 := (congrArg H base).trans h0
  have limR : Tendsto R (𝓝 p) (𝓝 0) := by simpa only [r0] using dp.continuousAt.tendsto
  have db : DifferentiableAt ℝ D.b (R p) := by
    rw [r0]
    exact D.split.self_of_nhds.2.1.restrictScalars ℝ
  have nh : det i (D.b (R p)) (traceMatrix e p) ≠ 0 := by rwa [r0]
  have keep := (det_smooth i (dt e p) (db.comp p dp)).continuousAt.eventually_ne nh
  filter_upwards [lim.eventually back,limR.eventually D.split,
    limR.eventually (P.lift.1.eventually_mem mem),keep] with y h reg my ok
  have dr : DifferentiableAt ℝ R y := h.1.comp y (dg e y)
  have da := (reg.1.restrictScalars ℝ).comp y dr
  have db := (reg.2.1.restrictScalars ℝ).comp y dr
  have θ := slope_smooth (i := i) (dt e y) da db ok
  exact ⟨put_deriv l dr (θ.sub_const c),fun hy =>
    D.inverse_point e C ne hy my (h.2 (maps_ground e C (subset_closure hy))) reg.2.2 ok c⟩
set_option maxHeartbeats 1100000 in
theorem forwards (mem : 0 ∈ P.U) (ne : j ≠ l) {H : HSpace n → Total d}
    (inv : ∀ᶠ u in 𝓝 0, H (projPt (P.g u)) = u) {i : Ix m} (c : ℂ)
    (hit : det i (D.b 0) (traceMatrix e (projPt (D.lift e c 0))) ≠ 0) :
    ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ (D.lift e c) y ∧ D.lift e c y ≠ 0 ∧
      projPt (D.lift e c y) ∈ space e B F ∧ D.inverse e i c H (projPt (D.lift e c y)) = y := by
  have ok := D.prepared e mem ne c
  have c0 := ok.self_of_nhds
  let R (u : Total d) := traceMatrix e (projPt (D.lift e c u))
  have dR : DifferentiableAt ℝ R 0 :=
    (dt e _).comp _ (((proj_smooth c0.2.1).differentiableAt one_ne_zero).comp _
      (c0.1.restrictScalars ℝ))
  have db : DifferentiableAt ℝ (D.b ∘ bend j l c) 0 := by
    have b : DifferentiableAt ℂ D.b (bend j l c 0) := by
      rw [bend_zero]
      exact D.split.self_of_nhds.2.1
    exact (b.comp _ (bend_diff _ _ _ _)).restrictScalars ℝ
  have h : det i ((D.b ∘ bend j l c) 0) (R 0) ≠ 0 := by
    rw [Function.comp_apply,bend_zero]
    exact hit
  have keep := (det_smooth i dR db).continuousAt.eventually_ne h
  filter_upwards [ok,D.inside e mem ne c,(bend_lim j l c).eventually inv,
    D.variation c,keep] with y hy my eq nz den
  refine ⟨hy.1,hy.2.1,my,?_⟩
  have val : slope i (D.a (bend j l c y)) (D.b (bend j l c y)) (R y) = y l + c := by
    have er : R y = projPt (D.direction c y) := hy.2.2.2.1
    rw [er] at den ⊢
    exact recover_slope (y l + c) nz.2 den
  simp only [inverse,angle,hy.2.2.1,eq]
  change put l (bend j l c y) (slope i _ _ (R y) - c) = y
  rw [val,bend_left]

lemma has_pivot (mem : 0 ∈ P.U) (c : ℂ) :
    ∃ i, det i (D.b 0) (traceMatrix e (projPt (D.lift e c 0))) ≠ 0 := by
  have n := D.ind.nonzero c
  have ex : ∃ i, det i (D.b 0) (projPt (D.a 0 + c • D.b 0)) ≠ 0 := by
    rcases D.ind.pivot n with a|⟨i,b⟩
    · exact a
    refine ⟨i,fun z => b ?_⟩
    have h := det_linear (a := D.a 0) (b := D.b 0) (u := 1) (v := c) i
      (show D.a 0 + c • D.b 0 = 1 • D.a 0 + c • D.b 0 by rw [one_smul])
    simpa [z] using h
  rw [lift_zero,(point_read e (P.lift.2.2 _ mem).1 n).2]
  exact ex

theorem chart (C : RegularCenter B Y d F) (ne : j ≠ l) (mem : 0 ∈ P.U) (c : ℂ) :
    ∃ L : LiftChart (space e B F) ((d+1)+1), 0 ∈ L.U ∧ L.g = D.lift e c := by
  obtain ⟨H,h0,back,inv⟩ := local_chart_inverse P mem
  obtain ⟨i,hit⟩ := D.has_pivot e mem c
  have base := (D.prepared e mem ne c).self_of_nhds.2.2.1
  rw [bend_zero] at base
  exact chart_closure (D.forwards e mem ne inv c hit) (D.backwards e C ne mem h0 back base hit c)
end SplittingAt
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r k s : ℕ} {B Y : Set (HSpace n)}
  {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}
variable {j l : Fin ((d+1)+1)} (e : SegreIndex n m s)

namespace SplittingAt
variable (D : SplittingAt P F j l)
set_option maxHeartbeats 960000 in
theorem above (C : RegularCenter B Y d F) (ne : j ≠ l) (mem : 0 ∈ P.U)
    {p : HSpace s} (hp : p ∈ space e B F) (base : ground e p = projPt (P.g 0))
    {i : Ix m} (hit : det i (D.b 0) (traceMatrix e p) ≠ 0) :
    ∃ c, projPt (D.lift e c 0) = p := by
  obtain ⟨H,h0,back,_⟩ := local_chart_inverse P mem
  let c := D.angle e i 0 p
  have hp0 : D.inverse e i c H p = 0 := by
    change put l (H (ground e p)) (D.angle e i (H (ground e p)) p - c) = 0
    rw [base,h0,show D.angle e i 0 p = c from rfl,sub_self]
    exact put_old (u := (0 : Total d)) (l := l)
  have valid := D.backwards e C ne mem h0 back base hit c
  have lim : Tendsto (D.inverse e i c H) (𝓝 p) (𝓝 0) := by
    simpa only [hp0] using valid.self_of_nhds.1.continuousAt.tendsto
  let G y := projPt (D.lift e c (D.inverse e i c H y))
  have ev : ∀ᶠ y in 𝓝 p, ContinuousAt G y ∧ (y ∈ graphOver e B F → G y = y) := by
    filter_upwards [valid,lim.eventually (D.prepared e mem ne c)] with y h a
    exact ⟨((proj_smooth a.2.1).continuousAt.comp a.1.continuousAt).comp h.1.continuousAt,h.2⟩
  have val := (closure_identity ev).self_of_nhds hp
  exact ⟨c,by simpa only [G,hp0] using val⟩

theorem covers (C : RegularCenter B Y d F) (ne : j ≠ l) (mem : 0 ∈ P.U)
    {p : HSpace s} (hp : p ∈ space e B F) (base : ground e p = projPt (P.g 0)) :
    (∃ c, projPt (D.lift e c 0) = p) ∨
    (∃ c, projPt (D.swapped.lift e c 0) = p) := by
  obtain ⟨z,w,nz,hz,nw,eq⟩ := space_rep e C hp
  have read : traceMatrix e p = projPt w := by rw [eq,(tensor_read e nz nw).2]
  rcases D.ind.pivot nw with ⟨i,hi⟩|⟨i,hi⟩
  · exact Or.inl (D.above e C ne mem hp base (i := i) (by rwa [read]))
  exact Or.inr (D.swapped.above e C ne.symm mem hp base (i := i)
    (by rw [read]; exact hi))
end SplittingAt
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r k s : ℕ} {B Y : Set (HSpace n)}
  {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}

theorem upper {P : LiftChart B (d+1)} (mem : 0 ∈ P.U) {V : Set (Base d)}
    {S : Set (HSpace n)} (sub : S ⊆ B) (cl : IsClosed V)
    (near : ∀ᶠ u in 𝓝 0, projPt (P.g u) ∈ S → u ∈ V) :
    ∀ᶠ u in 𝓝 0, projPt (P.g u) ∈ closure S → u ∈ V := by
  obtain ⟨O,hO,op,here⟩ := _root_.mem_nhds_iff.mp ((P.lift.1.eventually_mem mem).and near)
  filter_upwards [op.eventually_mem here] with u hu
  intro hc
  by_contra hv
  have inside : O ∩ Vᶜ ⊆ P.U := fun _ h => (hO h.1).1
  obtain ⟨W,ow,eq⟩ := P.relative_open (op.inter cl.isOpen_compl) inside
  have hit : projPt (P.g u) ∈ W := (eq.subset ⟨u,⟨hu,hv⟩,rfl⟩).2
  obtain ⟨x,xw,xs⟩ := _root_.mem_closure_iff.mp hc W ow hit
  obtain ⟨v,hv,e⟩ := eq.symm.subset (show x ∈ B ∩ W from ⟨sub xs,xw⟩)
  exact hv.2 ((hO hv.1).2 (by rw [show projPt (P.g v) = x from e]; exact xs))

theorem lower {P : LiftChart B (d+1)} (mem : 0 ∈ P.U) {V : Set (Base d)}
    {S : Set (HSpace n)} {j : Fin (d+1)}
    (st : ∀ u ∈ V, ∀ t, put j u t ∈ V)
    (near : ∀ᶠ u in 𝓝 0, u ∈ V → u j ≠ 0 → projPt (P.g u) ∈ S) :
    ∀ᶠ u in 𝓝 0, u ∈ V → projPt (P.g u) ∈ closure S := by
  filter_upwards [near.eventually_nhds,P.lift.1.eventually_mem mem] with u h um
  intro hu
  by_cases nz : u j ≠ 0
  · exact subset_closure (h.self_of_nhds hu nz)
  have ct : ContinuousAt (fun t : ℂ => put j u t) 0 :=
    (put_deriv (𝕜 := ℂ) j (differentiableAt_const u) differentiableAt_id).continuousAt
  have lim : Tendsto (fun t : ℂ => put j u t) (𝓝[≠] 0) (𝓝 u) := by
    have e : put j u 0 = u := by rw [← not_ne_iff.mp nz,put_old]
    simpa only [e] using (ct.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)).tendsto
  have l : Tendsto (fun t => projPt (P.g (put j u t))) (𝓝[≠] 0) (𝓝 (projPt (P.g u))) :=
    (P.smooth um).continuousAt.tendsto.comp lim
  refine mem_closure_of_tendsto l ?_
  filter_upwards [lim.eventually h,self_mem_nhdsWithin] with t het ne
  exact het (st u hu t) (by rw [put_same]; exact ne)

theorem strict_of {ι : Type} [Finite ι] {P : LiftChart B (d+1)} (mem : 0 ∈ P.U)
    {j : Fin (d+1)} {S : Set (HSpace n)} (sub : S ⊆ B)
    (pos : ι → Fin (d+1)) (diff : ∀ i, pos i ≠ j) (Q : ι → Prop)
    (near : ∀ᶠ u in 𝓝 0, projPt (P.g u) ∈ S ↔ u j ≠ 0 ∧ ∃ i, Q i ∧ u (pos i) = 0) :
    ∀ᶠ u in 𝓝 0, projPt (P.g u) ∈ closure S ↔ ∃ i, Q i ∧ u (pos i) = 0 := by
  let V := {u : Base d | ∃ i, Q i ∧ u (pos i) = 0}
  have eq : V = ⋃ i, ⋃ (_ : Q i), {u : Base d | u (pos i) = 0} := by
    ext u
    simp [V]
  have cl : IsClosed V := by
    rw [eq]
    exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
      isClosed_eq (continuous_apply _) continuous_const
  have st : ∀ u ∈ V, ∀ t, put j u t ∈ V := by
    rintro u ⟨i,hi,ex⟩ t
    exact ⟨i,hi,by rw [put_other (diff i),ex]⟩
  have up := upper mem sub cl (near.mono fun _ h p => (h.mp p).2)
  have lo := lower mem st (S := S) (near.mono fun _ h m nz => h.mpr ⟨nz,m⟩)
  filter_upwards [up,lo] with u h g
  exact ⟨h,g⟩
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d s t r : ℕ} {U : Arrangement n t (d+1)} {Y : Set (HSpace n)}
  {P : LiftChart U.B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}
  {j l : Fin ((d+1)+1)} (e : SegreIndex n m s)

def raw (e : SegreIndex n m s) (U : Arrangement n t (d+1)) (Y : Set (HSpace n))
    (F : Fin (m+1) → ConePoly n) (a : Fin t) :=
  {p ∈ space e U.B F | ground e p ∉ Y ∧ ground e p ∈ U.Y a}

def strict (e : SegreIndex n m s) (U : Arrangement n t (d+1)) (Y : Set (HSpace n))
    (F : Fin (m+1) → ConePoly n) (a : Fin t) :=
  closure (raw e U Y F a)

def exceptional (e : SegreIndex n m s) (U : Arrangement n t (d+1)) (Y : Set (HSpace n))
    (F : Fin (m+1) → ConePoly n) :=
  space e U.B F ∩ (ground e) ⁻¹' Y

def newMarks (e : SegreIndex n m s) (U : Arrangement n t (d+1)) (Y : Set (HSpace n))
    (F : Fin (m+1) → ConePoly n) :=
  together (strict e U Y F) (fun _ : Fin 1 => exceptional e U Y F)

def Old (a : Fin t) : Fin (t+1) := finSumFinEquiv (.inl a)
def Extra (t : ℕ) : Fin (t+1) := finSumFinEquiv (.inr (0 : Fin 1))

theorem old_inj : Function.Injective (Old (t := t)) := by
  intro i j eq
  exact Sum.inl.inj ((finSumFinEquiv : Fin t ⊕ Fin 1 ≃ Fin (t+1)).injective eq)

theorem old_ne (a : Fin t) : Old a ≠ Extra t := by
  intro eq
  have h := (finSumFinEquiv : Fin t ⊕ Fin 1 ≃ Fin (t+1)).injective eq
  contradiction

theorem cases_of_tag (a : Fin (t+1)) : (∃ j, a = Old j) ∨ a = Extra t := by
  obtain ⟨b,rfl⟩ := (finSumFinEquiv : Fin t ⊕ Fin 1 ≃ Fin (t+1)).surjective a
  cases b with
  | inl j => exact Or.inl ⟨j,rfl⟩
  | inr j =>
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact Or.inr rfl

lemma marked_old (a : Fin t) : newMarks e U Y F (Old a) = strict e U Y F a :=
  along_left _ _ _

lemma marked_new : newMarks e U Y F (Extra t) = exceptional e U Y F :=
  along_right _ _ 0

lemma strict_closed (a : Fin t) : IsClosed (strict e U Y F a) := isClosed_closure

lemma strict_sub (a : Fin t) : strict e U Y F a ⊆ space e U.B F :=
  closure_minimal (fun _ h => h.1) isClosed_closure

lemma marks_sub (a : Fin (t+1)) : newMarks e U Y F a ⊆ space e U.B F := by
  rcases cases_of_tag a with ⟨b,rfl⟩|rfl
  · rw [marked_old]; exact strict_sub e b
  rw [marked_new]
  exact inter_subset_left

lemma marks_closed (C : RegularCenter U.B Y d F) (a : Fin (t+1)) :
    IsClosed (newMarks e U Y F a) := by
  rcases cases_of_tag a with ⟨b,rfl⟩|rfl
  · rw [marked_old]; exact strict_closed e b
  rw [marked_new]
  have cl := (SmallNerve.isCompact_of_projAlg C.sm.1).isClosed
  exact isClosed_closure.inter (cl.preimage (dg e).continuous)

lemma old_if_away {p : HSpace s} (hp : p ∈ space e U.B F) (out : ground e p ∉ Y) (a : Fin t) :
    p ∈ newMarks e U Y F (Old a) ↔ ground e p ∈ U.Y a := by
  rw [marked_old]
  have sub : strict e U Y F a ⊆ (ground e) ⁻¹' U.Y a :=
    closure_minimal (fun _ h => h.2.2) ((U.cl a).preimage (dg e).continuous)
  exact ⟨fun h => sub h,fun h => subset_closure (show p ∈ raw e U Y F a from ⟨hp,out,h⟩)⟩

lemma away_down {p : HSpace s} (hp : p ∈ space e U.B F)
    (off : ∀ a, p ∉ newMarks e U Y F a) :
    ground e p ∉ Y ∧ ∀ a, ground e p ∉ U.Y a := by
  have no : ground e p ∉ Y := fun h =>
    off (Extra t) (by rw [marked_new]; exact ⟨hp,h⟩)
  exact ⟨no,fun a h => off (Old a) ((old_if_away e hp no a).mpr h)⟩
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d s t r : ℕ} {U : Arrangement n t (d+1)} {Y : Set (HSpace n)}
  {P : LiftChart U.B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}
  {j l : Fin ((d+1)+1)} (e : SegreIndex n m s)

structure TagChart (U : Arrangement n t (d+1)) (P : LiftChart U.B ((d+1)+1)) where
  len : ℕ
  A : Finset (Fin len)
  tags : A ↪ Fin t
  pos : A ↪ Fin ((d+1)+1)
  marked : ∀ᶠ y in 𝓝 0, ∀ a, projPt (P.g y) ∈ U.Y a ↔
    ∃ i : A, tags i = a ∧ y (pos i) = 0

def remains (j l : Fin ((d+1)+1)) (c : ℂ) (i : Fin ((d+1)+1)) :=
  i ≠ j ∧ (i = l → c = 0)

lemma bent_vanish (ne : j ≠ l) (c : ℂ) :
    ∀ᶠ u in 𝓝 (0 : Total d), ∀ i, u j ≠ 0 →
      (bend j l c u i = 0 ↔ remains j l c i ∧ u i = 0) := by
  have fresh : ∀ᶠ u in 𝓝 (0 : Total d), u l + c = 0 → c = 0 := by
    by_cases h : c = 0
    · exact Eventually.of_forall (fun _ _ => h)
    have ct : ContinuousAt (fun u : Total d => u l + c) 0 :=
      ((continuous_apply _).add continuous_const).continuousAt
    have n : (0 : Total d) l + c ≠ 0 := by simpa using h
    exact (ct.eventually_ne n).mono (fun _ k e => (k e).elim)
  filter_upwards [fresh] with u hu
  intro i hit
  by_cases a : i = j
  · subst i
    simp [bend,put_other ne,hit,remains]
  by_cases b : i = l
  · subst i
    rw [bend,put_same,mul_eq_zero,or_iff_right hit]
    refine ⟨fun e => ⟨⟨ne.symm,fun _ => hu e⟩,by simpa [hu e] using e⟩,?_⟩
    exact fun h => by rw [h.2,h.1.2 rfl,zero_add]
  simp [bend,put_other b,remains,a,b]

namespace SplittingAt
variable (D : SplittingAt P F j l)

lemma test_axes (mem : 0 ∈ P.U) (ne : j ≠ l)
    (hit : ∀ᶠ y in 𝓝 0, projPt (P.g y) ∈ Y ↔ y j = 0 ∧ y l = 0) (c : ℂ) :
    ∀ᶠ u in 𝓝 0, ground e (projPt (D.lift e c u)) ∈ Y ↔ u j = 0 := by
  filter_upwards [D.prepared e mem ne c,(bend_lim j l c).eventually hit] with u h eq
  rw [h.2.2.1,eq]
  simp only [bend,put_other ne,put_same]
  exact ⟨And.left,fun z => ⟨z,by rw [z,zero_mul]⟩⟩

lemma mark_new (mem : 0 ∈ P.U) (ne : j ≠ l)
    (hit : ∀ᶠ y in 𝓝 0, projPt (P.g y) ∈ Y ↔ y j = 0 ∧ y l = 0) (c : ℂ) :
    ∀ᶠ u in 𝓝 0, projPt (D.lift e c u) ∈ newMarks e U Y F (Extra t) ↔ u j = 0 := by
  filter_upwards [D.inside e mem ne c,D.test_axes e mem ne hit c] with u inside eq
  rw [marked_new]
  exact ⟨fun h => eq.mp h.2,fun z => ⟨inside,eq.mpr z⟩⟩
set_option maxHeartbeats 1250000 in
lemma mark_old (C : RegularCenter U.B Y d F) (mem : 0 ∈ P.U) (ne : j ≠ l)
    (hit : ∀ᶠ y in 𝓝 0, projPt (P.g y) ∈ Y ↔ y j = 0 ∧ y l = 0) (Q : TagChart U P)
    (c : ℂ) (a : Fin t) :
    ∀ᶠ u in 𝓝 0, projPt (D.lift e c u) ∈ newMarks e U Y F (Old a) ↔
      ∃ i : {v : Q.A // remains j l c (Q.pos v)}, Q.tags i.val = a ∧ u (Q.pos i.val) = 0 := by
  obtain ⟨M,mom,meq⟩ := D.chart e C ne mem c
  let K := {v : Q.A // remains j l c (Q.pos v)}
  let S := raw e U Y F a
  have sub : S ⊆ space e U.B F := fun _ h => h.1
  have near : ∀ᶠ u in 𝓝 0, projPt (M.g u) ∈ S ↔ u j ≠ 0 ∧
      ∃ i : K, Q.tags i.val = a ∧ u (Q.pos i.val) = 0 := by
    filter_upwards [D.inside e mem ne c,D.test_axes e mem ne hit c,D.prepared e mem ne c,
      (bend_lim j l c).eventually Q.marked,bent_vanish ne c] with u um ex pre crit eq
    rw [meq]
    constructor
    · intro h
      have n : u j ≠ 0 := fun z => h.2.1 (ex.mpr z)
      have act : ground e (projPt (D.lift e c u)) ∈ U.Y a := h.2.2
      rw [pre.2.2.1] at act
      obtain ⟨v,key,zero⟩ := (crit a).mp act
      have good := (eq (Q.pos v) n).mp zero
      exact ⟨n,⟨v,good.1⟩,key,good.2⟩
    rintro ⟨n,i,key,zero⟩
    refine ⟨um,fun h => n (ex.mp h),?_⟩
    rw [pre.2.2.1]
    exact (crit a).mpr ⟨_,key,(eq _ n).mpr ⟨i.property,zero⟩⟩
  have result := strict_of mom sub (fun i : K => Q.pos i.val)
    (fun i => i.property.1) (fun i => Q.tags i.val = a) near
  rw [meq] at result
  rw [marked_old]
  exact result
end SplittingAt
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d s t r : ℕ} {U : Arrangement n t (d+1)} {Y : Set (HSpace n)}
  {P : LiftChart U.B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}
  {j l : Fin ((d+1)+1)} (e : SegreIndex n m s)
set_option maxHeartbeats 1400000 in
theorem marks_as_axes {ι : Type} [Fintype ι]
    {B : Set (HSpace n)} {A : Fin (t+1) → Set (HSpace n)}
    {z : HSpace n} (M : LiftChart B ((d+1)+1))
    (m : 0 ∈ M.U) (pt : projPt (M.g 0) = z)
    (key : ι → Fin t) (pos : ι → Fin ((d+1)+1))
    (inj : Function.Injective key) (one : Function.Injective pos)
    (away : ∀ i, pos i ≠ j)
    (new : ∀ᶠ u in 𝓝 0, projPt (M.g u) ∈ A (Extra t) ↔ u j = 0)
    (old : ∀ a, ∀ᶠ u in 𝓝 0, projPt (M.g u) ∈ A (Old a) ↔
        ∃ i, key i = a ∧ u (pos i) = 0) : Nonempty (Axial B A ((d+1)+1) z) := by
  classical
  let K : Option ι → Fin (t+1)
    | none => Extra t
    | some i => Old (key i)
  let J : Option ι → Fin ((d+1)+1)
    | none => j
    | some i => pos i
  have ki : Function.Injective K := by
    rintro (_|a) (_|b) h
    · rfl
    · exact ((old_ne (key b)) h.symm).elim
    · exact ((old_ne (key a)) h).elim
    exact congrArg some (inj (old_inj h))
  have ji : Function.Injective J := by
    rintro (_|a) (_|b) h
    · rfl
    · exact ((away b) h.symm).elim
    · exact ((away a) h).elim
    exact congrArg some (one h)
  refine axial_aux M m pt K J ki ji ?_
  filter_upwards [new,eventually_all.mpr old] with u neu pre
  intro a
  rcases cases_of_tag a with ⟨w,rfl⟩|rfl
  · rw [pre]
    constructor
    · rintro ⟨i,eq,h⟩
      exact ⟨some i,congrArg Old eq,h⟩
    rintro ⟨(_|i),eq,h⟩
    · exact ((old_ne w) eq.symm).elim
    exact ⟨i,old_inj eq,h⟩
  rw [neu]
  constructor
  · exact fun h => ⟨none,rfl,h⟩
  rintro ⟨(_|i),eq,h⟩
  · exact h
  exact ((old_ne (key i)) eq).elim

namespace SplittingAt
variable (D : SplittingAt P F j l)

theorem marked_chart (C : RegularCenter U.B Y d F) (mem : 0 ∈ P.U) (ne : j ≠ l)
    (hit : ∀ᶠ y in 𝓝 0, projPt (P.g y) ∈ Y ↔ y j = 0 ∧ y l = 0)
    (Q : TagChart U P) (c : ℂ) :
    Nonempty (Axial (space e U.B F) (newMarks e U Y F) ((d+1)+1)
        (projPt (D.lift e c 0))) := by
  classical
  obtain ⟨M,m,eq⟩ := D.chart e C ne mem c
  let K := {v : Q.A // remains j l c (Q.pos v)}
  refine marks_as_axes (j := j) M m (by rw [eq])
    (fun i : K => Q.tags i.val) (fun i => Q.pos i.val)
    (fun _ _ h => Subtype.ext (Q.tags.injective h))
    (fun _ _ h => Subtype.ext (Q.pos.injective h)) (fun i => i.property.1) ?_ ?_
  · rw [eq]
    exact D.mark_new e mem ne hit c
  intro a
  rw [eq]
  exact D.mark_old e C mem ne hit Q c a
end SplittingAt

def Ready (U : Arrangement n t (d+1)) (Y : Set (HSpace n)) : Prop :=
  ∀ x ∈ Y, ∃ P : LiftChart U.B ((d+1)+1), 0 ∈ P.U ∧ projPt (P.g 0) = x ∧
    Nonempty (TagChart U P) ∧ ∃ j l : Fin ((d+1)+1), j ≠ l ∧
    (∀ᶠ u in 𝓝 0, projPt (P.g u) ∈ Y ↔ u j = 0 ∧ u l = 0)

lemma off_marks (C : RegularCenter U.B Y d F) (mem : 0 ∈ P.U)
    (nf : forms F (P.g 0) ≠ 0) :
    ∀ᶠ u in 𝓝 0, ∀ a, projPt (outward e P F u) ∈ newMarks e U Y F a ↔
      ∃ b, Old b = a ∧ projPt (P.g u) ∈ U.Y b := by
  filter_upwards [outward_near e mem nf] with u ok
  have g := ok.2.2.1
  have no := SplittingAt.no_center e C g
  intro a
  rcases cases_of_tag a with ⟨b,rfl⟩|rfl
  · rw [old_if_away e (subset_closure g) no,ok.2.2.2]
    constructor
    · exact fun h => ⟨b,rfl,h⟩
    rintro ⟨i,eq,h⟩
    rwa [← old_inj eq]
  rw [marked_new]
  constructor
  · exact fun h => (no h.2).elim
  rintro ⟨b,eq,_⟩
  exact (old_ne b eq).elim
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d s t r : ℕ} {U : Arrangement n t (d+1)} {Y : Set (HSpace n)}
  {P : LiftChart U.B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}
  {j l : Fin ((d+1)+1)} (e : SegreIndex n m s)

theorem charts_off (C : RegularCenter U.B Y d F)
    {p : HSpace s} (hp : p ∈ space e U.B F) (out : ground e p ∉ Y) :
    Nonempty (Axial (space e U.B F) (newMarks e U Y F) ((d+1)+1) p) := by
  obtain ⟨E⟩ := U.atlas _ (maps_ground e C hp)
  have nz := (E.P.lift.2.2 _ E.mem).1
  have nf : forms F (E.P.g 0) ≠ 0 := fun eq => out (E.atp ▸ (graph_info C nz).mp eq)
  obtain ⟨M,mem,meq⟩ := outward_chart e C E.mem nf
  have pt : projPt (M.g 0) = p := by
    rw [meq,outward,tensor_proj]
    exact off_value e C hp nz E.atp nf
  refine axial_aux M mem pt (fun v : E.A => Old v.val) (fun v => E.pos v)
    (fun _ _ h => Subtype.ext (old_inj h)) E.pos.injective ?_
  filter_upwards [off_marks e (U := U) C E.mem nf,E.criterion] with u h crit
  intro a
  rw [meq,h]
  constructor
  · rintro ⟨b,rfl,hb⟩
    obtain ⟨i,eq,z⟩ := (crit b).mp hb
    exact ⟨i,congrArg Old eq,z⟩
  rintro ⟨i,eq,z⟩
  exact ⟨i.val,eq,(crit _).mpr ⟨i,rfl,z⟩⟩

theorem atlas (C : RegularCenter U.B Y d F) (ok : Ready U Y)
    (p : HSpace s) (hp : p ∈ space e U.B F) :
    Nonempty (Axial (space e U.B F) (newMarks e U Y F) ((d+1)+1) p) := by
  by_cases hit : ground e p ∈ Y
  · obtain ⟨P,mem,pt,⟨Q⟩,j,l,ne,axes⟩ := ok _ hit
    obtain ⟨D⟩ := factor_chart C.sm C.reg C.cut mem axes
    rcases D.covers e C ne mem hp pt.symm with ⟨c,h⟩|⟨c,h⟩
    · rw [← h]
      exact D.marked_chart e C mem ne axes Q c
    rw [← h]
    exact D.swapped.marked_chart e C mem ne.symm
      (axes.mono fun _ t => t.trans and_comm) Q c
  exact charts_off e C hp hit

def transform (C : RegularCenter U.B Y d F) (ok : Ready U Y) :
    Arrangement s (t+1) (d+1) where
  B := space e U.B F
  Y := newMarks e U Y F
  cp := compact_space e C
  sub := marks_sub e
  cl := marks_closed e C
  atlas := atlas e C ok

theorem onto_space (C : RegularCenter U.B Y d F) (ok : Ready U Y) :
    ground e '' space e U.B F = U.B := by
  refine Subset.antisymm (maps_ground e C).image_subset ?_
  intro x hx
  by_cases hit : x ∈ Y
  · obtain ⟨P,mem,pt,_,j,l,ne,axes⟩ := ok _ hit
    obtain ⟨D⟩ := factor_chart C.sm C.reg C.cut mem axes
    refine ⟨_,(D.inside e mem ne 0).self_of_nhds,?_⟩
    rw [(D.prepared e mem ne 0).self_of_nhds.2.2.1,bend_zero,pt]
  obtain ⟨E⟩ := U.atlas x hx
  have nz := (E.P.lift.2.2 _ E.mem).1
  have nf : forms F (E.P.g 0) ≠ 0 := fun eq => hit (E.atp ▸ (graph_info C nz).mp eq)
  have h := (outward_near e E.mem nf).self_of_nhds
  exact ⟨_,subset_closure h.2.2.1,h.2.2.2.trans E.atp⟩
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Blow SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r l k q b : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k} {a : Fin r}
  {F : Fin (q+1) → ConePoly m}

def tag (G : Graph T U s π x i) : TagChart U G.P where
  len := r
  A := G.E.A
  tags := G.tags
  pos := ⟨fun v => (G.E.pos v).succ, fun _ _ h => G.E.pos.injective (Fin.succ_injective _ h)⟩
  marked := G.marks

theorem Family.ready (A : Family T U s π) (i : Fin k) (a : Fin r) :
    Blow.Ready U (locusAt T s i a) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨G⟩ := A.atlas x (T.sub _ hx) i
  let v : G.E.A := ⟨a,(G.E.active a).mpr hx⟩
  refine ⟨G.P,G.mem,G.pt,⟨tag G⟩,(G.E.pos v).succ,0,Fin.succ_ne_zero _,?_⟩
  exact (G.center_axis A v).mono fun _ h => h.trans and_comm

theorem Family.center_regular (A : Family T U s π) (i : Fin k) (a : Fin r)
    (hc : IsConnected (T.Y a)) :
    ∃ (q : ℕ) (F : Fin (q+1) → ConePoly m), RegularCenter U.B (locusAt T s i a) d F := by
  apply choose_center U.cp _ (A.center_inside i a) (A.center_smooth i a hc)
  intro p hp
  obtain ⟨E⟩ := U.atlas _ hp
  have m : projPt (E.P.g 0) ∈ U.B ∩ E.P.V := E.P.image.subset ⟨0,E.mem,rfl⟩
  rw [E.atp] at m
  exact ⟨E.P,m.2⟩

theorem dense_outside (hx : x ∈ T.B) (a : Fin r) :
    NeBot (𝓝[T.B \ T.Y a] x) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  by_cases h : x ∈ T.Y a
  · obtain ⟨E⟩ := T.atlas x hx
    let v : E.A := ⟨a,(E.active a).mpr h⟩
    have dense : ∀ᶠ y in 𝓝 0, projPt (E.P.g y) ∈ closure (T.B \ T.Y a) := by
      refine extend_axis (j := E.pos v) ?_
      filter_upwards [E.P.lift.1.eventually_mem E.mem,E.criterion] with y mem crit
      refine ⟨(E.P.smooth mem).continuousAt,fun nz => ⟨(E.P.lift.2.2 _ mem).2,?_⟩⟩
      intro hy
      obtain ⟨u,eq,z⟩ := (crit a).mp hy
      have id : u = v := Subtype.ext eq
      exact nz (id ▸ z)
    rw [← E.atp]
    exact dense.self_of_nhds
  exact subset_closure ⟨hx,h⟩

theorem local_limit (a : Fin r) (E : Axial T.B T.Y (d+1) x)
    (H : Base d → HSpace b) (f : HSpace n → HSpace b)
    (reg : ∀ᶠ y in 𝓝 0, ContinuousAt H y ∧
      (projPt (E.P.g y) ∉ T.Y a → f (projPt (E.P.g y)) = H y)) :
    ∀ᶠ y in 𝓝 0, limUnder (𝓝[T.B \ T.Y a] (projPt (E.P.g y))) f = H y := by
  filter_upwards [E.P.lift.1.eventually_mem E.mem,reg.eventually_nhds] with y mem near
  let p := projPt (E.P.g y)
  have h : p ∈ T.B ∩ E.P.V := E.P.image.subset ⟨y,mem,rfl⟩
  haveI := dense_outside (T := T) h.1 a
  have hv : ∀ᶠ z in 𝓝[T.B \ T.Y a] p, z ∈ T.B ∩ E.P.V := by
    filter_upwards [self_mem_nhdsWithin,
      (E.P.op.eventually_mem h.2).filter_mono nhdsWithin_le_nhds] with z hz v
    exact ⟨hz.1,v⟩
  have lim : Tendsto E.P.h (𝓝[T.B \ T.Y a] p) (𝓝 y) := by
    have lim' := E.P.cont p h
    rw [ContinuousWithinAt,show E.P.h p = y from E.P.ret _ mem] at lim'
    exact lim'.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hv))
  have t : Tendsto f (𝓝[T.B \ T.Y a] p) (𝓝 (H y)) := by
    refine (near.self_of_nhds.1.tendsto.comp lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin,hv,lim.eventually near] with z hz v r
    have eq := (E.P.coordinate v).2
    rw [eq] at r
    exact (r.2 hz.2).symm
  exact t.limUnder_eq
variable (e : SegreIndex m q b)

def pointLift (e : SegreIndex m q b) (F : Fin (q+1) → ConePoly m) (p : HSpace m) :=
  kron e (p,projPt (forms F (Ordered.repr p)))

def lifted (e : SegreIndex m q b) (T : Arrangement n r d) (a : Fin r)
    (F : Fin (q+1) → ConePoly m) (s : Fin k → HSpace n → HSpace m) (j : Fin k) (x : HSpace n) :=
  limUnder (𝓝[T.B \ T.Y a] x) (pointLift e F ∘ s j)

lemma forced_value {B Y : Set (HSpace m)} (C : RegularCenter B Y d F)
    {p : HSpace b} (hp : p ∈ space e B F) (out : ground e p ∉ Y) :
    pointLift e F (ground e p) = p := by
  obtain ⟨z,w,nz,_,nw,eq⟩ := space_rep e C hp
  have info := Ordered.repr_eq nz (show projPt z = ground e p by rw [eq,(tensor_read e nz nw).1])
  have nf : forms F (Ordered.repr (ground e p)) ≠ 0 := fun h =>
    out (info.2 ▸ (graph_info C info.1).mp h)
  have claim := off_value e C hp info.1 info.2 nf
  rw [info.2] at claim
  exact claim

lemma Family.center_base (A : Family T U s π) {y : HSpace n} (hy : y ∈ T.B)
    {j : Fin k} (h : s j y ∈ locusAt T s i a) :
    y ∈ T.Y a ∧ j ∈ groupAt s y i := by
  obtain ⟨z,hz,eq⟩ := h
  have v : z = y := (A.retraction i _ (T.sub _ hz)).symm.trans
    ((congrArg π eq).trans (A.retraction _ _ hy))
  subst z
  exact ⟨hz,mem_group.mpr eq.symm⟩

lemma Family.local_value (A : Family T U s π) (E : Axial T.B T.Y (d+1) x)
    (C : RegularCenter U.B (locusAt T s i a) d F)
    (j : Fin k) (H : Base d → HSpace b)
    (reg : ∀ᶠ y in 𝓝 0, ContinuousAt H y ∧ H y ∈ space e U.B F ∧
      ground e (H y) = s j (projPt (E.P.g y))) :
    ∀ᶠ y in 𝓝 0, lifted e T a F s j (projPt (E.P.g y)) = H y := by
  refine local_limit a E H (pointLift e F ∘ s j) ?_
  filter_upwards [E.P.lift.1.eventually_mem E.mem,reg] with y mem h
  refine ⟨h.1,fun out => ?_⟩
  have no : ground e (H y) ∉ locusAt T s i a := by
    rw [h.2.2]
    exact fun inside => out (A.center_base (E.P.lift.2.2 _ mem).2 inside).1
  rw [Function.comp_apply,← h.2.2]
  exact forced_value e C h.2.1 no
end SmallHodge.Normal.Sections

namespace SmallHodge.Normal.Blow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Sections SmallHodge.Descent.Projection
open scoped Topology
variable {n m d s t r : ℕ} {U : Arrangement n t (d+1)} {Y : Set (HSpace n)}
  {B : Set (HSpace n)} {P : LiftChart B ((d+1)+1)} {F : Fin (m+1) → ConePoly n}
  {j l : Fin ((d+1)+1)} (e : SegreIndex n m s)

namespace SplittingAt
variable (D : SplittingAt P F j l)

lemma angle_at (mem : 0 ∈ P.U) {i : Ix m} (c : ℂ)
    (den : det i (D.b 0) (traceMatrix e (projPt (D.lift e c 0))) ≠ 0) :
    slope i (D.a 0) (D.b 0) (traceMatrix e (projPt (D.lift e c 0))) = c := by
  have nz := D.ind.nonzero c
  rw [D.lift_zero e,(point_read e (P.lift.2.2 _ mem).1 nz).2] at den ⊢
  exact recover_slope c nz den

theorem direction_inj (mem : 0 ∈ P.U) :
    Function.Injective (fun c => projPt (D.lift e c 0)) := by
  intro c t eq
  obtain ⟨h,hit⟩ := D.has_pivot e mem c
  change projPt (D.lift e c 0) = projPt (D.lift e t 0) at eq
  have a := D.angle_at e mem c hit
  rw [eq] at a hit
  exact a.symm.trans (D.angle_at e mem t hit)
end SplittingAt
end SmallHodge.Normal.Blow

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Blow SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r l k q b : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k} {a : Fin r}
  {F : Fin (q+1) → ConePoly m}

def ConstantGroup (T : Arrangement n r d) (s : Fin k → HSpace n → HSpace m)
    (a : Fin r) (i : Fin k) : Prop :=
  ∀ x ∈ T.Y a, ∀ z ∈ T.Y a, groupAt s x i = groupAt s z i

theorem ConstantGroup.rebase (H : ConstantGroup T s a i) {j : Fin k}
    (hx : x ∈ T.Y a) (hj : j ∈ groupAt s x i) :
    locusAt T s j a = locusAt T s i a ∧ ConstantGroup T s a j := by
  have same (y) (hy : y ∈ T.Y a) : s j y = s i y :=
    mem_group.mp (by rw [← H _ hx _ hy]; exact hj)
  have eq (y) (hy : y ∈ T.Y a) : groupAt s y j = groupAt s y i := by
    ext t
    rw [mem_group,mem_group,same y hy]
  constructor
  · exact Set.image_congr same
  intro y hy z hz
  rw [eq _ hy,eq _ hz,H _ hy _ hz]

lemma front_zero (d : ℕ) : front (0 : ℂ) (0 : Base d) = 0 := by
  funext i
  cases i using Fin.cases <;> rfl

lemma front_limit {g : Base d → ℂ} (dg : DifferentiableAt ℂ g 0) (zero : g 0 = 0) :
    Tendsto (fun y => front (g y) y) (𝓝 0) (𝓝 0) := by
  have l := (front_deriv dg (differentiableAt_id (x := (0 : Base d)))).continuousAt.tendsto
  change Tendsto (fun y => front (g y) y) (𝓝 0) (𝓝 (front (g 0) (0 : Base d))) at l
  rwa [zero,front_zero] at l

lemma turns (j : Fin (d+1)) (c z : ℂ) (y : Base d) :
    bend j.succ 0 c (front (z-c) y) = front (y j * z) y := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [bend,put_same]
    change y j * (z-c+c) = y j * z
    rw [sub_add_cancel]
  | succ h =>
    exact put_other (Fin.succ_ne_zero h)

lemma tail_bend (j : Fin (d+1)) (c : ℂ) (u : Total d) :
    Pencil.tail (bend j.succ 0 c u) = Pencil.tail u := by
  funext i
  exact put_other (u := u) (t := u j.succ * (u 0 + c)) (Fin.succ_ne_zero i)

theorem Graph.quotients (G : Graph T U s π x i)
    (v : G.E.A) (same : ConstantGroup T s v.val i) :
    ∃ h : Fin k → Base d → ℂ, (∀ᶠ y in 𝓝 0, h i y = 0) ∧
      (∀ᶠ y in 𝓝 0, ∀ j ∈ groupAt s x i,
        DifferentiableAt ℂ (h j) y ∧ y (G.E.pos v) * h j y = G.g j y) := by
  classical
  have split (j : Fin k) : ∃ f : Base d → ℂ, (j = i → ∀ᶠ y in 𝓝 0, f y = 0) ∧
      (j ∈ groupAt s x i → ∀ᶠ y in 𝓝 0,
        DifferentiableAt ℂ f y ∧ y (G.E.pos v) * f y = G.g j y) := by
    by_cases own : j = i
    · subst j
      refine ⟨0,fun _ => Eventually.of_forall (fun _ => rfl),fun _ => ?_⟩
      filter_upwards [G.own] with y h
      exact ⟨differentiableAt_const _,by simp [h]⟩
    by_cases hj : j ∈ groupAt s x i
    · have van : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ (G.g j) y ∧
          (y (G.E.pos v) = 0 → G.g j y = 0) := by
        filter_upwards [G.roots,G.E.criterion,G.own] with y r ht hi
        obtain ⟨dj,mj,ej⟩ := r j hj
        obtain ⟨_,mi,ei⟩ := r i (mem_group.mpr rfl)
        refine ⟨dj,fun z => ?_⟩
        have hy := (ht v.val).mpr ⟨v,rfl,z⟩
        have hx := (G.E.active v.val).mp v.property
        have h : s j (projPt (G.E.P.g y)) = s i (projPt (G.E.P.g y)) :=
          mem_group.mp (by rw [← same x hx _ hy]; exact hj)
        have r := ej.trans (h.trans ei.symm)
        have w := (G.P.ret _ mj).symm.trans ((congrArg G.P.h r).trans (G.P.ret _ mi))
        exact (show G.g j y = G.g i y from congrFun w 0).trans hi
      obtain ⟨f,hf⟩ := along_axis van
      exact ⟨f,fun h => (own h).elim,fun _ => hf⟩
    exact ⟨0,fun h => (own h).elim,fun h => (hj h).elim⟩
  choose h a b using split
  refine ⟨h,a i rfl,?_⟩
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j ∈ groupAt s x i
  · exact (b j hj).mono fun _ h _ => h
  exact Eventually.of_forall fun _ m => (hj m).elim
variable (e : SegreIndex m q b)
  (G : Graph T U s π x i) (v : G.E.A)
  (D : SplittingAt G.P F (G.E.pos v).succ 0)

lemma Graph.divided_value (A : Family T U s π)
    (C : RegularCenter U.B (locusAt T s i v.val) d F)
    (j : Fin k) (hj : j ∈ groupAt s x i) (h : Base d → ℂ)
    (div : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ h y ∧ y (G.E.pos v) * h y = G.g j y) :
    ∀ᶠ y in 𝓝 0, lifted e T v.val F s j (projPt (G.E.P.g y)) =
      projPt (D.lift e (h 0) (front (h y - h 0) y)) := by
  have t : Tendsto (fun y => front (h y - h 0) y) (𝓝 0) (𝓝 0) :=
    front_limit (div.self_of_nhds.1.sub_const _) (sub_self _)
  refine A.local_value e G.E C j _ ?_
  have ne := Fin.succ_ne_zero (G.E.pos v)
  filter_upwards [t.eventually (D.prepared e G.mem ne (h 0)),
    t.eventually (D.inside e G.mem ne (h 0)),div,G.roots] with y ok mem dh roots
  refine ⟨?_,mem,?_⟩
  · have cf : ContinuousAt (fun w => front (h w - h 0) w) y :=
      (front_deriv (dh.1.sub_const (h 0)) differentiableAt_id).continuousAt
    have cr := ((proj_smooth ok.2.1).continuousAt.comp ok.1.continuousAt).tendsto.comp cf.tendsto
    exact cr
  rw [ok.2.2.1,turns,dh.2]
  exact (roots j hj).2.2

lemma Graph.divided_at (A : Family T U s π)
    (C : RegularCenter U.B (locusAt T s i v.val) d F)
    (j : Fin k) (hj : j ∈ groupAt s x i) (h : Base d → ℂ)
    (div : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ h y ∧ y (G.E.pos v) * h y = G.g j y) :
    lifted e T v.val F s j x = projPt (D.lift e (h 0) 0) := by
  have eq := (G.divided_value e v D A C j hj h div).self_of_nhds
  rwa [G.E.atp,sub_self,front_zero] at eq

lemma Graph.origin_value (A : Family T U s π)
    (C : RegularCenter U.B (locusAt T s i v.val) d F) :
    lifted e T v.val F s i x = projPt (D.lift e 0 0) := by
  refine G.divided_at e v D A C i (mem_group.mpr rfl) (fun _ => 0) ?_
  filter_upwards [G.own] with y h
  exact ⟨differentiableAt_const _,by simp [h]⟩

lemma Graph.outer_value (A : Family T U s π)
    {t : Fin k} (C : RegularCenter U.B (locusAt T s t a) d F)
    (G : Graph T U s π x i)
    (out : s i x ∉ locusAt T s t a)
    (j : Fin k) (hj : j ∈ groupAt s x i) :
    ∀ᶠ y in 𝓝 0, lifted e T a F s j (projPt (G.E.P.g y)) =
      projPt (outward e G.P F (front (G.g j y) y)) := by
  have nz := (G.P.lift.2.2 _ G.mem).1
  have nf : forms F (G.P.g 0) ≠ 0 := fun h => out (G.pt ▸ (graph_info C nz).mp h)
  have t := front_limit (G.roots.self_of_nhds j hj).1 (G.zero j hj)
  refine A.local_value e G.E C j _ ?_
  filter_upwards [t.eventually (outward_near e G.mem nf),G.roots] with y ok roots
  have cf : ContinuousAt (fun w => front (G.g j w) w) y :=
    (front_deriv (roots j hj).1 differentiableAt_id).continuousAt
  have cr := ((proj_smooth ok.2.1).continuousAt.comp ok.1.continuousAt).tendsto.comp cf.tendsto
  exact ⟨cr,subset_closure ok.2.2.1,ok.2.2.2.trans (roots j hj).2.2⟩
end SmallHodge.Normal.Sections

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Blow SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r l k q b : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k} {a : Fin r}
  {F : Fin (q+1) → ConePoly m}
variable (e : SegreIndex m q b)

theorem Family.on_space (A : Family T U s π)
    (C : RegularCenter U.B (locusAt T s i a) d F) (same : ConstantGroup T s a i)
    (j : Fin k) (hx : x ∈ T.B) :
    lifted e T a F s j x ∈ space e U.B F ∧ ground e (lifted e T a F s j x) = s j x := by
  obtain ⟨G⟩ := A.atlas _ hx j
  by_cases hit : s j x ∈ locusAt T s i a
  · have h := A.center_base hx hit
    have eq (z) (hz : z ∈ T.Y a) : s j z = s i z := by
      apply mem_group.mp
      rw [← same x h.1 z hz]
      exact h.2
    have ident : locusAt T s j a = locusAt T s i a := Set.image_congr eq
    let v : G.E.A := ⟨a,(G.E.active a).mpr h.1⟩
    have cc : RegularCenter U.B (locusAt T s j v.val) d F := by
      change RegularCenter U.B (locusAt T s j a) d F
      rwa [ident]
    have axes := (G.center_axis A v).mono fun _ h => h.trans and_comm
    obtain ⟨D⟩ := factor_chart cc.sm cc.reg cc.cut G.mem axes
    have fix := G.origin_value e v D A cc
    change lifted e T a F s j x = _ at fix
    rw [fix]
    have ne := Fin.succ_ne_zero (G.E.pos v)
    refine ⟨(D.inside e G.mem ne 0).self_of_nhds,?_⟩
    rw [(D.prepared e G.mem ne 0).self_of_nhds.2.2.1,bend_zero,G.pt]
  have nz := (G.P.lift.2.2 _ G.mem).1
  have nf : forms F (G.P.g 0) ≠ 0 := fun h => hit (G.pt ▸ (graph_info C nz).mp h)
  have known := (outward_near e G.mem nf).self_of_nhds
  have eq := (G.outer_value e A C hit j (mem_group.mpr rfl)).self_of_nhds
  rw [G.E.atp,G.own.self_of_nhds,front_zero] at eq
  rw [eq]
  exact ⟨subset_closure known.2.2.1,known.2.2.2.trans G.pt⟩

theorem Family.subgroup (A : Family T U s π)
    (C : RegularCenter U.B (locusAt T s i a) d F) (same : ConstantGroup T s a i)
    (hx : x ∈ T.B) (j : Fin k) :
    groupAt (lifted e T a F s) x j ⊆ groupAt s x j := by
  intro t ht
  have eq := congrArg (ground e) (mem_group.mp ht)
  rw [(A.on_space e C same _ hx).2,(A.on_space e C same _ hx).2] at eq
  exact mem_group.mpr eq
end SmallHodge.Normal.Sections

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Blow SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r l k q b : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k} {a : Fin r}
  {F : Fin (q+1) → ConePoly m}
variable (e : SegreIndex m q b)

def replaceTag (G : Graph T U s π x i) (v : G.E.A) (w : G.E.A) :=
  if w = v then Extra l else Old (G.tags w)

theorem replace_inj (G : Graph T U s π x i) (v : G.E.A) :
    Function.Injective (replaceTag G v) := by
  intro j k h
  unfold replaceTag at h
  split_ifs at h with hj hk hk
  · exact hj.trans hk.symm
  · exact (old_ne _ h.symm).elim
  · exact (old_ne _ h).elim
  exact G.tags.injective (old_inj h)

lemma Graph.remains_iff (G : Graph T U s π x i) (v w : G.E.A) :
    remains (G.E.pos v).succ 0 0 ((tag G).pos w) ↔ w ≠ v := by
  change ((G.E.pos w).succ ≠ (G.E.pos v).succ ∧
    ((G.E.pos w).succ = 0 → (0 : ℂ) = 0)) ↔ w ≠ v
  constructor
  · exact fun h eq => h.1 (congrArg (fun u => (G.E.pos u).succ) eq)
  exact fun h => ⟨fun eq => h (G.E.pos.injective (Fin.succ_injective _ eq)),fun _ => rfl⟩

theorem Graph.divided_marks (G : Graph T U s π x i)
    (A : Family T U s π) (v : G.E.A)
    (D : SplittingAt G.P F (G.E.pos v).succ 0)
    (C : RegularCenter U.B (locusAt T s i v.val) d F) :
    ∀ᶠ u in 𝓝 0, ∀ a, projPt (D.lift e 0 u) ∈ newMarks e U (locusAt T s i v.val) F a ↔
      ∃ w : G.E.A, replaceTag G v w = a ∧ u (G.E.pos w).succ = 0 := by
  have hit := (G.center_axis A v).mono fun _ h => h.trans and_comm
  have ne := Fin.succ_ne_zero (G.E.pos v)
  have h₁ := D.mark_new e G.mem ne hit 0
  have h₂ := eventually_all.mpr (D.mark_old e C G.mem ne hit (tag G) 0)
  filter_upwards [h₁,h₂] with u m n
  intro a
  rcases cases_of_tag a with ⟨b,rfl⟩|rfl
  · rw [n]
    constructor
    · rintro ⟨⟨w,hw⟩,eq,z⟩
      have p (t : G.E.A) (h : t ≠ v) : replaceTag G v t = Old (G.tags t) := if_neg h
      exact ⟨w,(p w ((G.remains_iff v w).mp hw)).trans (congrArg Old eq),z⟩
    rintro ⟨w,eq,z⟩
    by_cases h : w = v
    · rw [replaceTag,if_pos h] at eq
      exact (old_ne b eq.symm).elim
    rw [replaceTag,if_neg h] at eq
    exact ⟨⟨w,(G.remains_iff v w).mpr h⟩,old_inj eq,z⟩
  rw [m]
  constructor
  · exact fun z => ⟨v,by rw [replaceTag,if_pos rfl],z⟩
  rintro ⟨w,eq,z⟩
  by_cases h : w = v
  · subst w
    exact z
  rw [replaceTag,if_neg h] at eq
  exact (old_ne _ eq).elim

lemma Graph.outer_marks {t : Fin k}
    (C : RegularCenter U.B (locusAt T s t a) d F) (G : Graph T U s π x i)
    (out : s i x ∉ locusAt T s t a) :
    ∀ᶠ u in 𝓝 0, ∀ z, projPt (outward e G.P F u) ∈ newMarks e U (locusAt T s t a) F z ↔
      ∃ v : G.E.A, Old (G.tags v) = z ∧ u (G.E.pos v).succ = 0 := by
  have nz := (G.P.lift.2.2 _ G.mem).1
  have nf : forms F (G.P.g 0) ≠ 0 := fun eq => out (G.pt ▸ (graph_info C nz).mp eq)
  filter_upwards [off_marks e (U := U) C G.mem nf,G.marks] with u h crit
  intro z
  rw [h]
  constructor
  · rintro ⟨b,rfl,mem⟩
    obtain ⟨v,eq,hv⟩ := (crit b).mp mem
    exact ⟨v,congrArg Old eq,hv⟩
  rintro ⟨v,eq,hv⟩
  exact ⟨G.tags v,eq,(crit _).mpr ⟨v,rfl,hv⟩⟩

theorem Family.outer_graph (A : Family T U s π) (C : RegularCenter U.B (locusAt T s i a) d F)
    (same : ConstantGroup T s a i) (hx : x ∈ T.B) {j : Fin k}
    (out : s j x ∉ locusAt T s i a) :
    Nonempty (Graph T (transform e C (A.ready i a)) (lifted e T a F s)
      (π ∘ ground e) x j) := by
  obtain ⟨G⟩ := A.atlas _ hx j
  have nz := (G.P.lift.2.2 _ G.mem).1
  have nf : forms F (G.P.g 0) ≠ 0 := fun h => out (G.pt ▸ (graph_info C nz).mp h)
  obtain ⟨M,m,eq⟩ := outward_chart e C G.mem nf
  have sub := A.subgroup e C same hx j
  refine ⟨G.E,M,m,?_,?_,⟨fun v => Old (G.tags v),old_inj.comp G.tags.injective⟩,
    ?_,G.g,fun w hw => G.zero w (sub hw),G.own,?_⟩
  · have val := (G.outer_value e A C out j (mem_group.mpr rfl)).self_of_nhds
    rw [G.E.atp,G.own.self_of_nhds,front_zero] at val
    rw [eq]
    exact val.symm
  · filter_upwards [outward_near e G.mem nf,G.along] with u h k
    rw [eq,Function.comp_apply,h.2.2.2]
    exact k
  · rw [eq]
    exact G.outer_marks e C out
  refine eventually_all.mpr fun w => ?_
  by_cases hw : w ∈ groupAt (lifted e T a F s) x j
  · have t := front_limit (G.roots.self_of_nhds _ (sub hw)).1 (G.zero w (sub hw))
    filter_upwards [G.roots,t.eventually (M.lift.1.eventually_mem m),
      G.outer_value e A C out w (sub hw)] with y r my val
    intro _
    refine ⟨(r _ (sub hw)).1,my,?_⟩
    rw [eq]
    exact val.symm
  exact Eventually.of_forall fun _ h => (hw h).elim

theorem Family.inner_graph (A : Family T U s π) (C : RegularCenter U.B (locusAt T s i a) d F)
    (same : ConstantGroup T s a i) (hx : x ∈ T.Y a) :
    Nonempty (Graph T (transform e C (A.ready i a)) (lifted e T a F s)
      (π ∘ ground e) x i) := by
  obtain ⟨G⟩ := A.atlas _ (T.sub a hx) i
  let v : G.E.A := ⟨a,(G.E.active _).mpr hx⟩
  have ne := Fin.succ_ne_zero (G.E.pos v)
  have hit := (G.center_axis A v).mono fun _ h => h.trans and_comm
  obtain ⟨D⟩ := factor_chart C.sm C.reg C.cut G.mem
    (j := (G.E.pos v).succ) (l := 0) hit
  obtain ⟨M,m,eq⟩ := D.chart e C ne G.mem 0
  have sub := A.subgroup e C same (T.sub a hx) i
  obtain ⟨h,own,div⟩ := G.quotients v same
  have org := G.origin_value e v D A C
  have z (j) (hj : j ∈ groupAt (lifted e T a F s) x i) : h j 0 = 0 := by
    have ht := G.divided_at e v D A C j (sub hj) (h j) (div.mono fun _ d => d j (sub hj))
    exact D.direction_inj e G.mem (ht.symm.trans ((mem_group.mp hj).trans org))
  refine ⟨G.E,M,m,?_,?_,⟨replaceTag G v,replace_inj G v⟩,?_,h,z,own,?_⟩
  · rw [eq]
    exact org.symm
  · filter_upwards [D.prepared e G.mem ne 0,
      (bend_lim (G.E.pos v).succ 0 (0 : ℂ)).eventually G.along] with u prep along
    rw [eq,Function.comp_apply,prep.2.2.1,along,tail_bend]
  · rw [eq]
    exact G.divided_marks e A v D C
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j ∈ groupAt (lifted e T a F s) x i
  · have d := div.mono fun _ r => r j (sub hj)
    have t := front_limit d.self_of_nhds.1 (z j hj)
    filter_upwards [d,t.eventually (M.lift.1.eventually_mem m),
      G.divided_value e v D A C j (sub hj) (h j) d] with y r my val
    intro _
    refine ⟨r.1,my,?_⟩
    rw [z j hj,sub_zero] at val
    rw [eq]
    exact val.symm
  exact Eventually.of_forall fun _ u => (hj u).elim

theorem Family.modified (A : Family T U s π) (C : RegularCenter U.B (locusAt T s i a) d F)
    (same : ConstantGroup T s a i) :
    Family T (transform e C (A.ready i a)) (lifted e T a F s) (π ∘ ground e) := by
  refine ⟨A.continuous.comp (dg e).continuous,?_,?_,?_⟩
  · intro j x hx
    rw [Function.comp_apply,(A.on_space e C same j hx).2,A.retraction _ _ hx]
  · intro x hx out j k eq
    apply A.away x hx out
    have p := congrArg (ground e) eq
    change ground e (lifted e T a F s j x) = ground e (lifted e T a F s k x) at p
    rw [(A.on_space e C same j hx).2,(A.on_space e C same k hx).2] at p
    exact p
  intro x hx j
  by_cases hit : s j x ∈ locusAt T s i a
  · have h := A.center_base hx hit
    obtain ⟨eq,c⟩ := same.rebase h.1 h.2
    have cc : RegularCenter U.B (locusAt T s j a) d F := by rwa [eq]
    have trans : transform e C (A.ready i a) = transform e cc (A.ready j a) := by
      have te : ∀ {X Y : Set (HSpace m)} (h : X = Y)
          (cx : RegularCenter U.B X d F) (cy : RegularCenter U.B Y d F)
          (rx : Blow.Ready U X) (ry : Blow.Ready U Y),
          transform e cx rx = transform e cy ry := by
        intro X Y h cx cy rx ry
        subst Y
        rfl
      exact te eq.symm _ _ _ _
    rw [trans]
    exact A.inner_graph e cc c h.1
  exact A.outer_graph e C same hx hit

theorem Family.descend (A : Family T U s π) (C : RegularCenter U.B (locusAt T s i a) d F)
    (same : ConstantGroup T s a i)
    (done : Resolved T (transform e C (A.ready i a)) (lifted e T a F s)) :
    Resolved T U s := by
  obtain ⟨d',r',V,w,lift,onto,off⟩ := done
  have map : MapsTo w V.B (space e U.B F) := by
    intro y hy
    have h : w y ∈ w '' V.B := ⟨y,hy,rfl⟩
    rw [onto] at h
    exact h
  refine ⟨d',r',V,ground e ∘ w,(lift_ground e C).comp lift map,?_,?_⟩
  · rw [Set.image_comp,onto]
    exact onto_space e C (A.ready i a)
  intro y hy good
  obtain ⟨out,av⟩ := off y hy good
  have md := map hy
  have down := away_down e (U := U) (Y := locusAt T s i a) md out
  refine ⟨down.2,?_⟩
  rintro j ⟨x,hx,eq⟩
  have h := A.on_space e C same j hx
  change s j x = ground e (w y) at eq
  apply av j
  refine ⟨x,hx,?_⟩
  have p := forced_value e C h.1
  rw [h.2,eq] at p
  exact (p down.1).symm.trans (forced_value e C md down.1)
end SmallHodge.Normal.Sections

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Blow SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r l k q b : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k} {a : Fin r}
  {F : Fin (q+1) → ConePoly m}

def TestAt (B : Set (HSpace m)) (p : HSpace m) (f : HSpace m → ℂ) : Prop :=
  ∀ {t : ℕ} (g : HChartSpace t → HomVec m),
    (∀ᶠ u in 𝓝 0, DifferentiableAt ℂ g u ∧ g u ≠ 0 ∧ projPt (g u) ∈ B) →
    projPt (g 0) = p → ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ (fun y => f (projPt (g y))) u

lemma TestAt.read {B : Set (HSpace m)} {p : HSpace m} {t : ℕ}
    (M : LiftChart B t) (mem : 0 ∈ M.U) (pt : projPt (M.g 0) = p) (j : Fin t) :
    TestAt B p (fun z => M.h z j) := by
  intro k g hg eq
  obtain ⟨W,sub,op,zero⟩ := _root_.mem_nhds_iff.mp hg
  have lift : HolLiftInto B W g :=
    ⟨op,fun _ v => (sub v).1.differentiableWithinAt,fun _ v => (sub v).2⟩
  have near : projPt (g 0) ∈ M.V := by
    rw [eq,← pt]
    exact (M.image.subset ⟨0,mem,rfl⟩).2
  have t := (proj_smooth hg.self_of_nhds.2.1).continuousAt.tendsto.comp
    hg.self_of_nhds.1.continuousAt.tendsto
  filter_upwards [op.eventually_mem zero,t.eventually (M.op.eventually_mem near)] with u mu nu
  exact differentiableAt_pi.mp (M.transition lift mu nu) j

lemma TestAt.back {B : Set (HSpace m)} {Z : Set (HSpace b)} {p : HSpace b}
    {f : HSpace m → ℂ} {w : HSpace b → HSpace m}
    (ok : TestAt B (w p) f) (h : Lifted Z w) (toB : MapsTo w Z B) :
    TestAt Z p (f ∘ w) := by
  intro t g hg pt
  obtain ⟨c,hc⟩ := h _ g hg
  have localC : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ c u ∧ c u ≠ 0 ∧ projPt (c u) ∈ B := by
    filter_upwards [hc,hg] with y h k
    exact ⟨h.1,h.2.1,by rw [h.2.2]; exact toB k.2.2⟩
  have eq : projPt (c 0) = w p := hc.self_of_nhds.2.2.trans (congrArg w pt)
  filter_upwards [ok c localC eq,hc.eventually_nhds] with y d near
  exact d.congr_of_eventuallyEq (near.mono fun _ v => (congrArg f v.2.2).symm)

def ray (d : ℕ) (t : ℂ) : Base d := fun _ => t

lemma ray_reg (d : ℕ) : Differentiable ℂ (ray d) := by
  intro t
  exact differentiableAt_pi.mpr fun _ => differentiableAt_id

lemma ray_lim (d : ℕ) : Tendsto (ray d) (𝓝 0) (𝓝 0) :=
  (ray_reg d 0).continuousAt.tendsto

def curve (E : Axial T.B T.Y (d+1) x) (t : ℂ) := projPt (E.P.g (ray d t))

def measured (E : Axial T.B T.Y (d+1) x) (s : Fin k → HSpace n → HSpace m)
    (i j : Fin k) (f : HSpace m → ℂ) (t : ℂ) :=
  f (s j (curve E t)) - f (s i (curve E t))

def Bound (T : Arrangement n r d) (U : Arrangement m l (d+1))
    (s : Fin k → HSpace n → HSpace m) (a : Fin r) (i j : Fin k) (N : ℕ) : Prop :=
  i = j ∨ T.Y a = ∅ ∨ ∃ x ∈ T.Y a,
    s j x ≠ s i x ∨
    ∃ (E : Axial T.B T.Y (d+1) x) (f : HSpace m → ℂ),
      TestAt U.B (s i x) f ∧ analyticOrderAt (measured E s i j f) 0 ≤ N

lemma ray_away (E : Axial T.B T.Y (d+1) x) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), curve E t ∈ T.B ∧ ∀ a, curve E t ∉ T.Y a := by
  have t := (ray_lim d).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  filter_upwards [self_mem_nhdsWithin,t.eventually (E.P.lift.1.eventually_mem E.mem),
    t.eventually E.criterion] with y n m crit
  refine ⟨(E.P.lift.2.2 _ m).2,?_⟩
  intro a ha
  obtain ⟨v,_,z⟩ := (crit a).mp ha
  exact n (show y = 0 from z)

theorem Family.finite_bound (A : Family T U s π) (a : Fin r) (i j : Fin k) :
    ∃ N : ℕ, Bound T U s a i j N := by
  by_cases ne : i = j
  · exact ⟨0,Or.inl ne⟩
  rcases Set.eq_empty_or_nonempty (T.Y a) with empty|⟨x,hx⟩
  · exact ⟨0,Or.inr (Or.inl empty)⟩
  by_cases eq : s j x = s i x
  · obtain ⟨G⟩ := A.atlas x (T.sub a hx) i
    let f : HSpace m → ℂ := fun z => G.P.h z 0
    have fin : analyticOrderAt (measured G.E s i j f) 0 ≠ ⊤ := by
      intro top
      have z := (analyticOrderAt_eq_top.mp top).filter_mono
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
      have w := ((ray_lim d).eventually G.roots).filter_mono
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
      obtain ⟨t,⟨mem,off⟩,zero,rt⟩ := ((ray_away G.E).and (z.and w)).exists
      obtain ⟨_,mj,ej⟩ := rt j (mem_group.mpr eq)
      obtain ⟨_,mi,ei⟩ := rt i (mem_group.mpr rfl)
      change G.P.h (s j (projPt (G.E.P.g (ray d t)))) 0 -
        G.P.h (s i (projPt (G.E.P.g (ray d t)))) 0 = 0 at zero
      rw [← ej,← ei,G.P.ret _ mj,G.P.ret _ mi] at zero
      have id : G.g j (ray d t) = G.g i (ray d t) := sub_eq_zero.mp zero
      apply ne
      apply A.away _ mem off
      exact ei.symm.trans (by rw [← id]; exact ej)
    obtain ⟨N,hN⟩ := ENat.ne_top_iff_exists.mp fin
    exact ⟨N,Or.inr (Or.inr ⟨x,hx,Or.inr ⟨G.E,f,TestAt.read G.P G.mem G.pt 0,
      hN.symm.le⟩⟩)⟩
  exact ⟨0,Or.inr (Or.inr ⟨x,hx,Or.inl eq⟩)⟩

lemma Bound.transfer {V : Arrangement b q (d+1)} {s' : Fin k → HSpace n → HSpace b}
    {w : HSpace b → HSpace m} {j : Fin k} {N : ℕ}
    (h : Bound T U s a i j N) (hw : Lifted V.B w) (sub : MapsTo w V.B U.B)
    (eq : ∀ j, ∀ y ∈ T.B, w (s' j y) = s j y) : Bound T V s' a i j N := by
  rcases h with eqi|empty|⟨x,hx,live⟩
  · exact Or.inl eqi
  · exact Or.inr (Or.inl empty)
  refine Or.inr (Or.inr ⟨x,hx,?_⟩)
  rcases live with ne|⟨E,f,test,val⟩
  · left
    intro h
    apply ne
    rw [← eq _ _ (T.sub a hx),← eq i _ (T.sub a hx),h]
  right
  refine ⟨E,f ∘ w,?_,?_⟩
  · refine TestAt.back ?_ hw sub
    rwa [eq _ _ (T.sub a hx)]
  have hit : measured E s' i j (f ∘ w) =ᶠ[𝓝 0] measured E s i j f := by
    filter_upwards [(ray_lim d).eventually (E.P.lift.1.eventually_mem E.mem)] with t mt
    have inside : curve E t ∈ T.B := (E.P.lift.2.2 _ mt).2
    rw [measured,measured,Function.comp_apply,Function.comp_apply,eq _ _ inside,eq _ _ inside]
  rwa [analyticOrderAt_congr hit]

lemma order_drop {L g a b : ℂ → ℂ} {N : ℕ}
    (h : L =ᶠ[𝓝 0] ((g * a) * b)) (hg : AnalyticAt ℂ g 0)
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (z : a 0 = 0)
    (finite : analyticOrderAt L 0 ≤ N) :
    ∃ n : ℕ, n < N ∧ analyticOrderAt g 0 ≤ n := by
  rw [analyticOrderAt_congr h,analyticOrderAt_mul (hg.mul ha) hb,analyticOrderAt_mul hg ha] at finite
  have p : 1 ≤ analyticOrderAt a 0 := Order.one_le_iff_ne_zero.mpr (ha.analyticOrderAt_ne_zero.mpr z)
  have up (x y : ENat) : x ≤ x + y := by
    have zy : (0 : ENat) ≤ y := bot_le
    simpa only [add_zero] using add_le_add (le_refl x) zy
  have s : analyticOrderAt g 0 + 1 ≤ (N : ENat) :=
    (add_le_add le_rfl p).trans ((up _ _).trans finite)
  obtain ⟨m,eq,hm⟩ := ENat.le_natCast_iff.mp ((up _ _).trans s)
  rw [eq,← Nat.cast_add_one] at s
  exact ⟨m,Nat.cast_le.mp s,eq.le⟩
variable {j : Fin k}

lemma reset_front (z : ℂ) (y : Base d) : put 0 (front z y) 0 = front 0 y := by
  funext i
  cases i using Fin.cases with
  | zero => rw [put_same]; rfl
  | succ i => rw [put_other (Fin.succ_ne_zero i)]; rfl

lemma Graph.factor_test (G : Graph T U s π x i) (hj : j ∈ groupAt s x i)
    {f : HSpace m → ℂ} (test : TestAt U.B (s i x) f) :
    ∃ q : Base d → ℂ, ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ q y ∧
      f (s j (projPt (G.E.P.g y))) - f (s i (projPt (G.E.P.g y))) = G.g j y * q y := by
  let R (u : Total d) := f (projPt (G.P.g u))
  let Z (u : Total d) := put 0 u 0
  have dr : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ R u := by
    apply test G.P.g _ G.pt
    filter_upwards [G.P.lift.1.eventually_mem G.mem] with u hu
    exact ⟨G.P.lift.2.1.differentiableAt (G.P.lift.1.mem_nhds hu),G.P.lift.2.2 u hu⟩
  have dz : Differentiable ℂ Z := fun _ =>
    put_deriv 0 differentiableAt_id (differentiableAt_const _)
  have at0 : Z 0 = 0 := put_old (u := (0 : Total d)) (l := 0)
  have lim : Tendsto Z (𝓝 0) (𝓝 0) := by
    simpa only [at0] using (dz 0).continuousAt.tendsto
  have crit : ∀ᶠ u in 𝓝 0, DifferentiableAt ℂ (fun v => R v - R (Z v)) u ∧
      (u 0 = 0 → R u - R (Z u) = 0) := by
    filter_upwards [dr,lim.eventually dr] with u du dv
    refine ⟨du.sub (dv.comp u (dz u)),fun h => ?_⟩
    have id : Z u = u := by
      change put 0 u 0 = u
      exact (congrArg (put 0 u) h).symm.trans put_old
    rw [id,sub_self]
  obtain ⟨L,hL⟩ := along_axis (j := 0) crit
  let J (y : Base d) := front (G.g j y) y
  have t : Tendsto J (𝓝 0) (𝓝 0) :=
    front_limit (G.roots.self_of_nhds j hj).1 (G.zero j hj)
  refine ⟨L ∘ J,?_⟩
  filter_upwards [G.roots,G.own,t.eventually hL] with y r own fac
  obtain ⟨dj,_,ej⟩ := r j hj
  have ei := (r i (mem_group.mpr rfl)).2.2
  rw [own] at ei
  have dj' : DifferentiableAt ℂ J y := front_deriv dj differentiableAt_id
  refine ⟨fac.1.comp y dj',?_⟩
  have id : Z (J y) = front 0 y := reset_front _ _
  have hit : J y 0 * L (J y) = R (J y) - R (Z (J y)) := fac.2
  rw [id] at hit
  rw [← ej,← ei]
  exact hit.symm

lemma change_base (E B : Axial T.B T.Y (d+1) x) :
    ∃ H : ℂ → Base d, H 0 = 0 ∧ AnalyticAt ℂ H 0 ∧
      (∀ᶠ t in 𝓝 0, projPt (B.P.g (H t)) = curve E t) := by
  let K (y : Base d) := B.P.h (projPt (E.P.g y))
  have init : K 0 = 0 := by
    exact (congrArg B.P.h (E.atp.trans B.atp.symm)).trans (B.P.ret _ B.mem)
  have v : x ∈ B.P.V := by
    have hit : projPt (B.P.g 0) ∈ T.B ∩ B.P.V := B.P.image.subset ⟨_,B.mem,rfl⟩
    rw [B.atp] at hit
    exact hit.2
  have good : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ K y ∧
      projPt (B.P.g (K y)) = projPt (E.P.g y) := by
    filter_upwards [E.P.lift.1.eventually_mem E.mem,
      (near_chart E.P E.mem E.atp).eventually (B.P.op.eventually_mem v)] with y mem hit
    exact ⟨B.P.transition E.P.lift mem hit,(B.P.coordinate ⟨(E.P.lift.2.2 _ mem).2,hit⟩).2⟩
  refine ⟨K ∘ ray d,init,?_,((ray_lim d).eventually good).mono fun _ h => h.2⟩
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(ray_lim d).eventually good] with t h
  exact h.1.comp t (ray_reg d t)

lemma limit_zero {H : ℂ → Base d} (z : H 0 = 0) (a : AnalyticAt ℂ H 0) :
    Tendsto H (𝓝 0) (𝓝 0) := by simpa only [z] using a.continuousAt.tendsto

lemma compose_at {g : Base d → ℂ} {H : ℂ → Base d} (z : H 0 = 0) (a : AnalyticAt ℂ H 0)
    (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ g y) : AnalyticAt ℂ (fun t => g (H t)) 0 := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(limit_zero z a).eventually h,Complex.analyticAt_iff_eventually_differentiableAt.mp a]
    with t dh dt
  exact dh.comp t dt
variable (e : SegreIndex m q b)
set_option maxHeartbeats 1000000 in
theorem Graph.shorter_order (G : Graph T U s π x i) (v : G.E.A)
    (hj : j ∈ groupAt s x i) {h : Base d → ℂ}
    (div : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ h y ∧ y (G.E.pos v) * h y = G.g j y)
    (E : Axial T.B T.Y (d+1) x) {f : HSpace m → ℂ}
    (ok : TestAt U.B (s i x) f) {N : ℕ} (bound : analyticOrderAt (measured E s i j f) 0 ≤ N)
    {H : ℂ → Base d} (z : H 0 = 0) (an : AnalyticAt ℂ H 0)
    (eq : ∀ᶠ t in 𝓝 0, projPt (G.E.P.g (H t)) = curve E t) :
    ∃ w : ℕ, w < N ∧ analyticOrderAt (fun t => h (H t)) 0 ≤ w := by
  obtain ⟨m,fac⟩ := G.factor_test hj ok
  let A (t : ℂ) := H t (G.E.pos v)
  have ha : AnalyticAt ℂ A 0 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.mp an] with t d
    exact differentiableAt_pi.mp d _
  have id : measured E s i j f =ᶠ[𝓝 0] (((fun t => h (H t)) * A) * (fun t => m (H t))) := by
    have lim := limit_zero z an
    filter_upwards [eq,lim.eventually div,lim.eventually fac] with t hit d l
    unfold measured
    rw [← hit,l.2,← d.2,Pi.mul_apply,Pi.mul_apply]
    change A t * h (H t) * m (H t) = _
    rw [mul_comm (A t)]
  exact order_drop id (compose_at z an (div.mono fun _ a => a.1)) ha
    (compose_at z an (fac.mono fun _ a => a.1)) (by unfold A; rw [z]; rfl) bound

theorem Graph.recover_measure (A : Family T U s π)
    (G : Graph T U s π x i) (v : G.E.A) (D : SplittingAt G.P F (G.E.pos v).succ 0)
    (C : RegularCenter U.B (locusAt T s i v.val) d F)
    (M : LiftChart (space e U.B F) ((d+1)+1)) (mem : 0 ∈ M.U)
    (mEq : M.g = D.lift e 0)
    (hj : j ∈ groupAt s x i) {h : Base d → ℂ}
    (div : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ h y ∧ y (G.E.pos v) * h y = G.g j y)
    (zero : h 0 = 0) (E : Axial T.B T.Y (d+1) x)
    {H : ℂ → Base d} (lim : Tendsto H (𝓝 0) (𝓝 0))
    (eq : ∀ᶠ t in 𝓝 0, projPt (G.E.P.g (H t)) = curve E t) :
    measured E (lifted e T v.val F s) i j (fun p => M.h p 0) =ᶠ[𝓝 0] fun t => h (H t) := by
  have d₀ : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ (fun _ : Base d => (0 : ℂ)) y ∧
      y (G.E.pos v) * 0 = G.g i y := by
    filter_upwards [G.own] with u h
    exact ⟨differentiableAt_const _,by rw [h,mul_zero]⟩
  have ti : Tendsto (fun y : Base d => front 0 y) (𝓝 0) (𝓝 0) :=
    front_limit (g := fun _ => 0) (differentiableAt_const _) rfl
  have tj := front_limit div.self_of_nhds.1 zero
  have ui := G.divided_value e v D A C i (mem_group.mpr rfl) (fun _ => 0) d₀
  have uj := G.divided_value e v D A C j hj h div
  filter_upwards [eq,lim.eventually ui,lim.eventually uj,
    lim.eventually (ti.eventually (M.lift.1.eventually_mem mem)),
    lim.eventually (tj.eventually (M.lift.1.eventually_mem mem))] with t hit vi vj mi mj
  rw [zero,sub_zero,← mEq] at vj
  rw [sub_zero,← mEq] at vi
  unfold measured
  rw [← hit,vj,vi]
  exact (congrArg₂ (fun (s t : Total d) => s 0 - t 0) (M.ret _ mj) (M.ret _ mi)).trans
    (sub_zero (h (H t)))
set_option maxHeartbeats 1600000 in
theorem Bound.strict (A : Family T U s π)
    (C : RegularCenter U.B (locusAt T s i a) d F)
    (same : ConstantGroup T s a i)
    (hx : x ∈ T.Y a) (hj : j ∈ groupAt s x i) (ne : j ≠ i)
    {N : ℕ} (bound : Bound T U s a i j N) :
    ∃ w : ℕ, w < N ∧ Bound T (transform e C (A.ready i a)) (lifted e T a F s) a i j w := by
  rcases bound with eq|emp|⟨y,hy,r⟩
  · exact (ne eq.symm).elim
  · rw [emp] at hx
    exact False.elim hx
  have live : j ∈ groupAt s y i := by rw [← same x hx y hy]; exact hj
  rcases r with out|⟨E,f,test,fb⟩
  · exact (out (mem_group.mp live)).elim
  obtain ⟨G⟩ := A.atlas y (T.sub a hy) i
  let v : G.E.A := ⟨a,(G.E.active _).mpr hy⟩
  obtain ⟨h,_,roots⟩ := G.quotients v same
  have div := roots.mono fun _ r => r j live
  obtain ⟨H,z,an,id⟩ := change_base E G.E
  obtain ⟨w,lt,bd⟩ := G.shorter_order v live div E test fb z an id
  refine ⟨w,lt,Or.inr (Or.inr ⟨y,hy,?_⟩)⟩
  by_cases coincide : lifted e T a F s j y = lifted e T a F s i y
  · right
    have hit := (G.center_axis A v).mono fun _ h => h.trans and_comm
    obtain ⟨D⟩ := factor_chart C.sm C.reg C.cut G.mem
      (j := (G.E.pos v).succ) (l := 0) hit
    have org := G.origin_value e v D A C
    have val := G.divided_at e v D A C j live (h j) div
    have eq : h j 0 = 0 := D.direction_inj e G.mem (val.symm.trans (coincide.trans org))
    obtain ⟨M,mem,mEq⟩ := D.chart e C (Fin.succ_ne_zero _) G.mem 0
    refine ⟨E,fun p => M.h p 0,TestAt.read M mem ?_ 0,?_⟩
    · rw [mEq]
      exact org.symm
    have sameVal := G.recover_measure e A v D C M mem mEq live div eq E (limit_zero z an) id
    exact (analyticOrderAt_congr sameVal).le.trans bd
  exact Or.inl coincide
end SmallHodge.Normal.Sections

namespace SmallHodge.Normal.Sections
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
  SmallHodge.Splitting SmallHodge.Descent SmallHodge.Branch SmallHodge.Padding
  SmallHodge.Normal.Contact SmallHodge.Normal.Kummer SmallHodge.Normal.Ordered
  SmallHodge.Normal.Pencil SmallHodge.Normal.Blow SmallHodge.Descent.Projection
open scoped Topology
variable {n m d r l k q b : ℕ}
  {T : Arrangement n r d} {U : Arrangement m l (d+1)}
  {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n}
  {x : HSpace n} {i : Fin k} {a : Fin r}
  {F : Fin (q+1) → ConePoly m}

def Weighs (T : Arrangement n r d) (U : Arrangement m l (d+1))
    (s : Fin k → HSpace n → HSpace m) (W : Fin r × Fin k × Fin k → ℕ) : Prop :=
  ∀ t : Fin r × Fin k × Fin k, Bound T U s t.1 t.2.1 t.2.2 (W t)
set_option maxHeartbeats 1700000 in
theorem Family.by_weight (T : Arrangement n r d) (k : ℕ) (conn : ∀ a, IsPreconnected (T.Y a))
    (N : ℕ) :
    ∀ {m l : ℕ} {U : Arrangement m l (d+1)}
      {s : Fin k → HSpace n → HSpace m} {π : HSpace m → HSpace n},
      Family T U s π → ∀ W, Weighs T U s W → (∑ t, W t) ≤ N → Resolved T U s := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m l U s π A W weight total
    by_contra failure
    apply failure
    apply A.solve
    intro x hx j i eq
    by_contra ne
    obtain ⟨y,a,hy,⟨u,hu,une⟩,same⟩ := A.clustered.center conn hx ne eq
    have cg : ConstantGroup T s a i := fun z hz t ht => (same z hz).trans (same t ht).symm
    obtain ⟨q,F,C⟩ := A.center_regular i a ⟨⟨y,hy⟩,conn a⟩
    let e := slotPair m q
    let V := transform e C (A.ready i a)
    let s' := lifted e T a F s
    let t₀ : Fin r × Fin k × Fin k := (a,i,u)
    have old : Bound T U s a i u (W t₀) := weight t₀
    obtain ⟨w,lt,ok⟩ := Bound.strict e A C cg hy hu une old
    let W' (t : Fin r × Fin k × Fin k) := if t = t₀ then w else W t
    have down : W' t₀ = w := if_pos rfl
    have other (t) (h : t ≠ t₀) : W' t = W t := if_neg h
    have good : Weighs T V s' W' := by
      intro t
      by_cases hit : t = t₀
      · subst t
        rw [down]
        exact ok
      rw [other t hit]
      exact (weight t).transfer (lift_ground e C) (maps_ground e C) fun j _ h =>
        (A.on_space e C cg j h).2
    have lowers : (∑ t, W' t) < ∑ t, W t := by
      apply Finset.sum_lt_sum
      · intro t _
        by_cases h : t = t₀
        · subst t
          rw [down]
          exact lt.le
        rw [other t h]
      refine ⟨t₀,Finset.mem_univ _,?_⟩
      rw [down]
      exact lt
    have solved := ih _ (lowers.trans_le total) (A.modified e C cg) W' good le_rfl
    exact failure (A.descend e C cg solved)

theorem eliminate : Eliminate := by
  classical
  intro n m d r l k T U s π conn A
  choose W hW using fun t : Fin r × Fin k × Fin k => A.finite_bound t.1 t.2.1 t.2.2
  exact Family.by_weight T k conn _ A W hW le_rfl

theorem power_bases : PowerBases := eliminate.powers
end SmallHodge.Normal.Sections
open SmallHodge.Padding (SegreIndex traceMatrix)
end

noncomputable section
open SmallHodge.Padding (SegreIndex traceMatrix)
-- ClopenCut
namespace SmallHodge
open Set SmallNerve OMA.S_wp_hodge_conjecture
variable {E : Type} [TopologicalSpace E] {C S : Set E} {q : ℕ}

structure SeparatedIn (C S : Set E) : Prop where
  sub : C ⊆ S
  closed : IsClosed C
  other : IsClosed (S \ C)

end SmallHodge
-- PiecewiseSmooth
namespace SmallHodge
open Set Filter SupportDimension OMA.S_wp_hodge_conjecture
open scoped Topology ContDiff
variable {n q : ℕ} {X : Set (HSpace n)}

def SmoothPieces (X : Set (HSpace n)) :=
  ProjAlg n X ∧ ∀ x ∈ X, ∃ d C, SmoothProj n d C ∧ SeparatedIn C X ∧ x ∈ C
end SmallHodge
-- ProjectionDimension
namespace SupportDimension
open Set OMA.S_wp_hodge_conjecture SupportLiftBase
open scoped ENNReal
variable {n m : ℕ} {L : Type} {G : Set (HSpace m)}

abbrev SelectPair (n m : ℕ) := (Fin (n+1) → Fin (m+1)) × Fin (m+1)

def selectVector (p : SelectPair n m) (x : HSpace m) (i : Fin (n+1)) := x (p.1 i,p.2)

def selectSet (p : SelectPair n m) (G : Set (HSpace m)) :=
  {x ∈ G | selectVector p x ≠ 0}

theorem select_bound (p : SelectPair n m) (G : Set (HSpace m)) :
    dimH ((projPt ∘ selectVector p) '' selectSet p G) ≤ dimH G := by
  refine le_trans (diff_dim_le ?_) (dimH_mono (show selectSet p G ⊆ G from fun _ h => h.1))
  intro x hx
  have d : DifferentiableAt ℝ (selectVector p) x := by
    apply differentiableAt_pi.mpr
    intro i
    exact (ContinuousLinearMap.proj (p.1 i,p.2) : HSpace m →L[ℝ] ℂ).differentiableAt
  exact (((proj_smooth hx.2).differentiableAt one_ne_zero).comp x d).differentiableWithinAt

theorem rows_in_select (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    projectRows G e ⊆ ⋃ p : SelectPair n m, (projPt ∘ selectVector p) '' selectSet p G := by
  rintro _ ⟨y,hy,rfl,hf⟩
  obtain ⟨z,hz,x,hx,he⟩ := factor_fibre cover hy hf
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hz.1
  let p : SelectPair n m := (e l,b)
  let c := x l * star (z b) / (∑ j,z j * star (z j))
  have nz : c ≠ 0 := div_ne_zero (mul_ne_zero hl (star_ne_zero.mpr hb)) (normSum_ne_zero' hz.1)
  have eq : selectVector p (projPt z) = c • y := by
    funext i
    change z (e l i) * star (z b) / (∑ j,z j * star (z j)) = c * y i
    rw [he]
    unfold c
    ring
  have sel : projPt z ∈ selectSet p G := ⟨hz.2,eq.symm ▸ smul_ne_zero nz hy⟩
  refine mem_iUnion.mpr ⟨p,projPt z,sel,?_⟩
  rw [Function.comp_apply,eq,projPt_smul _ nz]

theorem rows_dim_le (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    dimH (projectRows G e) ≤ dimH G := by
  refine (dimH_mono (rows_in_select e cover)).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun p => select_bound p G
end SupportDimension

-- ProjectiveImage
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture SupportLiftBase
variable {L : Type} {m n k : ℕ}

theorem small_projectRows {G : Set (HSpace m)} (small : SmallSupport m k G)
    (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    SmallSupport n k (projectRows G e) := by
  exact (small_iff_dim (algebraic_projectRows small.1 e)).mpr
    ((rows_dim_le e cover).trans (dim_of_small small))
end SupportDimension

-- PartialTrace
namespace SupportDimension
variable {K I L M : Type} [Field K] [StarRing K] [Fintype L] [Fintype I] [Fintype M]

theorem tensor_norm_sum (e : (L × I) ≃ M)
    (x : L → K) (y : I → K) (z : M → K) (h : ∀ l i, z (e (l,i)) = x l * y i) :
    (∑ j : M, z j * star (z j)) = (∑ l, x l * star (x l)) * (∑ i, y i * star (y i)) := by
  rw [← Equiv.sum_comp e (fun j => z j * star (z j)), Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,star_mul']
  ring

theorem partial_trace (e : (L × I) ≃ M)
    (x : L → K) (y : I → K) (z : M → K) (h : ∀ l i, z (e (l,i)) = x l * y i)
    (hx : (∑ l, x l * star (x l)) ≠ 0) (i j : I) :
    (∑ l, z (e (l,i)) * star (z (e (l,j))) / (∑ t, z t * star (z t))) =
      y i * star (y j) / (∑ t, y t * star (y t)) := by
  have numerator : (∑ l, z (e (l,i)) * star (z (e (l,j)))) =
      (∑ l, x l * star (x l)) * (y i * star (y j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h,h,star_mul']
    ring
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [numerator, tensor_norm_sum e x y z h, ← div_eq_mul_inv, mul_div_mul_left _ _ hx,
    div_eq_mul_inv]
end SupportDimension

-- AmbientPush
namespace SmallHodge
open OMA.S_wp_hodge_conjecture
open SupportDimension SupportLiftBase
variable {m n j k r : ℕ} {S D : Set (HSpace m)} {X : Set (HSpace n)}
lemma trace_point (e : SegreIndex r n m) (x : Fin (r+1) → ℂ)
    (y : Fin (n+1) → ℂ) (z : Fin (m+1) → ℂ) (hx : x ≠ 0)
    (rep : ∀ l i, z (e (l,i)) = x l * y i) :
    traceMatrix e (projPt z) = projPt y := by
  funext ij
  exact partial_trace e x y z rep (normSum_ne_zero' hx) ij.1 ij.2

def SegreRows (e : SegreIndex r n m) (S : Set (HSpace m)) : Prop :=
  ∀ z ∈ coneOf S, ∃ (x : Fin (r+1) → ℂ) (y : Fin (n+1) → ℂ),
    x ≠ 0 ∧ y ≠ 0 ∧ ∀ l i, z (e (l,i)) = x l * y i

lemma covers_all_slots (e : SegreIndex r n m) (D : Set (HSpace m)) :
    ∀ z ∈ coneOf D, ∃ l i, z (e (l,i)) ≠ 0 := by
  intro z hz
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hz.1
  obtain ⟨⟨l,i⟩,he⟩ := e.surjective a
  exact ⟨l,i,by rw [he]; exact ha⟩

lemma trace_image (e : SegreIndex r n m) (seg : SegreRows e S)
    (ds : D ⊆ S) (alg : ProjAlg m D) :
    traceMatrix e '' D = projectRows D (fun l i => e (l,i)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨_,_,eq⟩ := alg
    obtain ⟨z,hz,hpt,_⟩ := (eq _).mp hP
    have mem : z ∈ coneOf D := ⟨hz,hpt.symm ▸ hP⟩
    obtain ⟨x,y,hx,hy,rep⟩ := seg z ⟨hz,ds mem.2⟩
    refine ⟨y,hy,?_,fibre_of_product z mem x rep⟩
    rw [← hpt, trace_point e x y z hx rep]
  · rintro P ⟨y,hy,pt,hf⟩
    obtain ⟨z,hz,x,hx,rep⟩ := factor_fibre (covers_all_slots e D) hy hf
    exact ⟨projPt z,hz.2,(trace_point e x y z hx rep).trans pt⟩

theorem trace_support (e : SegreIndex r n m) (seg : SegreRows e S)
    (ds : D ⊆ S) (small : SmallSupport m k D) :
    SmallSupport n k (traceMatrix e '' D) := by
  rw [trace_image e seg ds small.1]
  exact small_projectRows small _ (covers_all_slots e D)
end SmallHodge

-- SegreHolomorphic
namespace SmallHodge
open OMA.S_wp_hodge_conjecture SupportLiftBase
open Set Filter SupportDimension
open scoped Topology
variable {m n r d s k a b : ℕ} {X : Set (HSpace n)} {S : Set (HSpace m)}
    {e : SegreIndex r n m} {ω : AmbientForm (HSpace n) (2*k)}

def traceRow (e : SegreIndex r n m) (l : Fin (r+1)) (z : Fin (m+1) → ℂ)
    (i : Fin (n+1)) := z (e (l,i))

lemma trace_row (seg : SegreRows e S) (z : Fin (m+1) → ℂ) (hz : z ∈ coneOf S)
    {l : Fin (r+1)} (ne : traceRow e l z ≠ 0) :
    projPt (traceRow e l z) = traceMatrix e (projPt z) := by
  obtain ⟨x,y,hx,_,rep⟩ := seg z hz
  have eq : traceRow e l z = x l • y := funext (rep l)
  have nz : x l ≠ 0 := by
    intro zero
    exact ne (by rw [eq,zero,zero_smul])
  rw [trace_point e x y z hx rep,eq,projPt_smul _ nz]

lemma row_holomorphic {U : Set (HChartSpace s)} {g : HChartSpace s → (Fin (m+1) → ℂ)}
    (hg : HolLiftInto S U g) (e : SegreIndex r n m) (l : Fin (r+1)) :
    DifferentiableOn ℂ (fun u => traceRow e l (g u)) U := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  rw [differentiableAt_pi]
  intro i
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (e (l,i))).differentiableAt.comp u
    (hg.2.1.differentiableAt (hg.1.mem_nhds hu))

lemma trace_lift (seg : SegreRows e S) (tx : MapsTo (traceMatrix e) S X)
    {U : Set (HChartSpace s)} {g : HChartSpace s → (Fin (m+1) → ℂ)}
    (hg : HolLiftInto S U g) {u} (hu : u ∈ U) :
    ∃ (W : Set (HChartSpace s)) (h : HChartSpace s → (Fin (n+1) → ℂ)),
      HolLiftInto X W h ∧ u ∈ W ∧
      (fun t => projPt (h t)) =ᶠ[𝓝 u] (fun t => traceMatrix e (projPt (g t))) := by
  obtain ⟨l,i,hi⟩ := covers_all_slots e S (g u) (hg.2.2 _ hu)
  let h := fun t => traceRow e l (g t)
  let W := U ∩ h ⁻¹' ({0} : Set (Fin (n+1) → ℂ))ᶜ
  have der : DifferentiableOn ℂ h U := row_holomorphic hg e l
  have ow : IsOpen W := der.continuousOn.isOpen_inter_preimage hg.1 isClosed_singleton.isOpen_compl
  have mem : u ∈ W := ⟨hu, fun h0 => hi (congrFun (show h u = 0 from h0) i)⟩
  have eq (t) (ht : t ∈ W) : projPt (h t) = traceMatrix e (projPt (g t)) :=
    trace_row seg (g t) (hg.2.2 _ ht.1) ht.2
  refine ⟨W,h,⟨ow,der.mono inter_subset_left,?_⟩,mem,?_⟩
  · intro t ht
    exact ⟨ht.2, (eq t ht).symm ▸ tx (hg.2.2 _ ht.1).2⟩
  filter_upwards [ow.mem_nhds mem] with t ht
  exact eq t ht
end SmallHodge

namespace SmallHodge
open OMA.S_wp_hodge_conjecture
open scoped ContDiff
variable {r n m : ℕ}
theorem trace_regular (e : SegreIndex r n m) : ContDiff ℝ ∞ (traceMatrix e) := by
  apply contDiff_pi.mpr
  intro ij
  change ContDiff ℝ ∞ (fun P : HSpace m => ∑ l, P (e (l,ij.1),e (l,ij.2)))
  exact ContDiff.sum fun l _ =>
    (ContinuousLinearMap.proj (e (l,ij.1),e (l,ij.2)) : HSpace m →L[ℝ] ℂ).contDiff
end SmallHodge
-- SegrePoint
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m)

def product (X : Set (HSpace r)) (Y : Set (HSpace n)) := kron e '' (X ×ˢ Y)

lemma pair_traces (xalg : ProjAlg r X) (yalg : ProjAlg n Y)
    {P Q} (p : P ∈ X) (q : Q ∈ Y) :
    traceMatrix (pairIndex e) (kron e (P,Q)) = P ∧ traceMatrix e (kron e (P,Q)) = Q := by
  obtain ⟨x,hx,rfl⟩ := rep_of_mem xalg p
  obtain ⟨y,hy,rfl⟩ := rep_of_mem yalg q
  rw [← tensor_proj]
  refine ⟨trace_point (pairIndex e) y x _ hy ?_,trace_point e x y _ hx (tensor_apply e x y)⟩
  intro i j
  exact (tensor_apply e x y j i).trans (mul_comm _ _)

lemma product_mem (xalg : ProjAlg r X) (yalg : ProjAlg n Y)
    {P} (h : P ∈ product e X Y) :
    traceMatrix (pairIndex e) P ∈ X ∧ traceMatrix e P ∈ Y ∧
    kron e (traceMatrix (pairIndex e) P,traceMatrix e P) = P := by
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := h
  obtain ⟨a,b⟩ := pair_traces e xalg yalg hu hv
  rw [a,b]
  exact ⟨hu,hv,rfl⟩

lemma product_connected (x : IsConnected X) (y : IsConnected Y) : IsConnected (product e X Y) :=
  (x.prod y).image (kron e) (kron e).continuous.continuousOn
end SmallHodge.Padding

-- SegreEquations
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
open MvPolynomial
variable (e : SegreIndex r n m)

abbrev Eqns (m : ℕ) := Set (MvPolynomial (Fin (m+1)) ℂ)

def minorEq (l t : Fin (r+1)) (i j : Fin (n+1)) : MvPolynomial (Fin (m+1)) ℂ :=
  MvPolynomial.X (e (l,i)) * MvPolynomial.X (e (t,j)) -
    MvPolynomial.X (e (l,j)) * MvPolynomial.X (e (t,i))

def conditions (A : Eqns r) (B : Eqns n) : Eqns m :=
  {p | (∃ l t i j, p = minorEq e l t i j) ∨
    (∃ i, ∃ f ∈ A, p = rename (fun l => e (l,i)) f) ∨
    (∃ l, ∃ f ∈ B, p = rename (fun i => e (l,i)) f)}

def pureEqns (A : Eqns m) : Prop := ∀ f ∈ A, ∃ t, f.IsHomogeneous t
variable {A : Eqns r} {B : Eqns n} (ha : pureEqns A) (hb : pureEqns B)
include ha hb in
lemma homogeneous : pureEqns (conditions e A B) := by
  rintro _ (⟨l,t,i,j,rfl⟩|⟨i,f,hf,rfl⟩|⟨l,f,hf,rfl⟩)
  · exact ⟨1+1,((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
      ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))⟩
  · obtain ⟨d,h⟩ := ha f hf
    exact ⟨d,h.rename_isHomogeneous⟩
  · obtain ⟨d,h⟩ := hb f hf
    exact ⟨d,h.rename_isHomogeneous⟩
include ha hb in
lemma vanish_tensor {x : HomVec r} {y : HomVec n}
    (p : ∀ f ∈ A, eval x f = 0) (q : ∀ f ∈ B, eval y f = 0) :
    ∀ f ∈ conditions e A B, eval (tensor e x y) f = 0 := by
  rintro _ (⟨l,t,i,j,rfl⟩|⟨i,f,hf,rfl⟩|⟨l,f,hf,rfl⟩)
  · simp only [minorEq,map_sub,map_mul,eval_X,tensor_apply]
    ring
  · have eq : tensor e x y ∘ (fun l => e (l,i)) = y i • x :=
      funext fun l => (tensor_apply e x y l i).trans (mul_comm _ _)
    obtain ⟨d,h⟩ := ha f hf
    rw [eval_rename,eq,Facts.eval_smul h,p f hf,mul_zero]
  · have eq : tensor e x y ∘ (fun i => e (l,i)) = x l • y := funext (tensor_apply e x y l)
    obtain ⟨d,h⟩ := hb f hf
    rw [eval_rename,eq,Facts.eval_smul h,q f hf,mul_zero]
end SmallHodge.Padding

-- SegreProduct
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
open MvPolynomial
variable (e : SegreIndex r n m)

lemma recover_tensor {A : Eqns r} {B : Eqns n}
    {z : HomVec m} (hz : z ≠ 0) (h : ∀ f ∈ conditions e A B, eval z f = 0) :
    ∃ (x : HomVec r) (y : HomVec n), x ≠ 0 ∧ y ≠ 0 ∧
      (∀ f ∈ A, eval x f = 0) ∧ (∀ g ∈ B, eval y g = 0) ∧ projPt (tensor e x y) = projPt z := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hz
  obtain ⟨⟨l,i⟩,rfl⟩ := e.surjective a
  have nz : z (e (l,i)) ≠ 0 := ha
  let x := z ∘ (fun t => e (t,i))
  let y := z ∘ (fun j => e (l,j))
  refine ⟨x,y,fun eq => nz (congrFun eq l),fun eq => nz (congrFun eq i),?_,?_,?_⟩
  · intro f hf
    exact (eval_rename (fun t => e (t,i)) z f).symm.trans (h _ (.inr (.inl ⟨i,f,hf,rfl⟩)))
  · intro g hg
    exact (eval_rename (fun j => e (l,j)) z g).symm.trans (h _ (.inr (.inr ⟨l,g,hg,rfl⟩)))
  · have eq : tensor e x y = z (e (l,i)) • z := by
      funext a
      obtain ⟨⟨t,j⟩,rfl⟩ := e.surjective a
      have p := h _ (.inl ⟨l,t,i,j,rfl⟩)
      simp only [minorEq,map_sub,map_mul,eval_X] at p
      rw [tensor_apply,mul_comm]
      exact (sub_eq_zero.mp p).symm
    rw [eq,projPt_smul z nz]

theorem product_alg (ax : ProjAlg r X) (ay : ProjAlg n Y) : ProjAlg m (product e X Y) := by
  obtain ⟨A,hA,vA⟩ := ax
  obtain ⟨B,hB,vB⟩ := ay
  refine ⟨conditions e A B,homogeneous e hA hB,?_⟩
  intro P
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    obtain ⟨x,nx,rfl,ex⟩ := (vA _).mp hu
    obtain ⟨y,ny,rfl,ey⟩ := (vB _).mp hv
    exact ⟨tensor e x y,tensor_ne e nx ny,tensor_proj e x y,vanish_tensor e hA hB ex ey⟩
  · rintro ⟨z,hz,rfl,eq⟩
    obtain ⟨x,y,nx,ny,ex,ey,he⟩ := recover_tensor e hz eq
    exact ⟨(projPt x,projPt y),⟨(vA _).mpr ⟨x,nx,rfl,ex⟩,(vB _).mpr ⟨y,ny,rfl,ey⟩⟩,
      (tensor_proj e x y).symm.trans he⟩

theorem rows (ax : ProjAlg r X) (ay : ProjAlg n Y) : SegreRows e (product e X Y) := by
  rintro z ⟨hz,⟨u,v⟩,⟨hu,hv⟩,eq⟩
  obtain ⟨x,nx,rfl⟩ := rep_of_mem ax hu
  obtain ⟨y,ny,rfl⟩ := rep_of_mem ay hv
  obtain ⟨c,nc,he⟩ := Facts.exists_smul_of_projPt_eq hz (tensor_ne e nx ny)
    (eq.symm.trans (tensor_proj e x y).symm)
  refine ⟨c • x,y,smul_ne_zero nc nx,ny,?_⟩
  intro l i
  rw [he,Pi.smul_apply,tensor_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
end SmallHodge.Padding

-- SegreLift
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m) (A : LiftChart X a) (B : LiftChart Y b)
    (L : HChartSpace (a+b) ≃L[ℂ] HChartSpace a × HChartSpace b)

def chartSpace (a b : ℕ) : HChartSpace (a+b) ≃L[ℂ] HChartSpace a × HChartSpace b :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [HChartSpace,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin])

def source := L ⁻¹' (A.U ×ˢ B.U)

def target := (traceMatrix (pairIndex e)) ⁻¹' A.V ∩ (traceMatrix e) ⁻¹' B.V

def lift (w : HChartSpace (a+b)) := tensor e (A.g (L w).1) (B.g (L w).2)

def coord (P : HSpace m) :=
  L.symm (A.h (traceMatrix (pairIndex e) P),B.h (traceMatrix e P))

lemma lift_hol : HolLiftInto (product e X Y) (source A B L) (lift e A B L) := by
  refine ⟨(A.lift.1.prod B.lift.1).preimage L.continuous,?_,?_⟩
  · intro w hw
    apply DifferentiableAt.differentiableWithinAt
    have ha : (L w).1 ∈ A.U := hw.1
    have hb : (L w).2 ∈ B.U := hw.2
    have da := (A.lift.2.1.differentiableAt (A.lift.1.mem_nhds ha)).comp w
      (L.differentiableAt.fst)
    have db := (B.lift.2.1.differentiableAt (B.lift.1.mem_nhds hb)).comp w
      (L.differentiableAt.snd)
    apply differentiableAt_pi.mpr
    intro i
    exact (differentiableAt_pi.mp da (e.symm i).1).mul
      (differentiableAt_pi.mp db (e.symm i).2)
  · intro w hw
    obtain ⟨hx,hX⟩ := A.lift.2.2 (L w).1 hw.1
    obtain ⟨hy,hY⟩ := B.lift.2.2 (L w).2 hw.2
    exact ⟨tensor_ne e hx hy,⟨_,⟨hX,hY⟩,(tensor_proj e _ _).symm⟩⟩

lemma lift_trace (ax : ProjAlg r X) (ay : ProjAlg n Y)
    {w} (hw : w ∈ source A B L) :
    traceMatrix (pairIndex e) (projPt (lift e A B L w)) = projPt (A.g (L w).1) ∧
    traceMatrix e (projPt (lift e A B L w)) = projPt (B.g (L w).2) := by
  rw [lift,tensor_proj]
  exact pair_traces e ax ay (A.lift.2.2 _ hw.1).2 (B.lift.2.2 _ hw.2).2

lemma in_target {w} (hw : w ∈ A.U) : projPt (A.g w) ∈ A.V := by
  have p : projPt (A.g w) ∈ X ∩ A.V := by
    rw [← A.image]
    exact ⟨w,hw,rfl⟩
  exact p.2

lemma lift_image (ax : ProjAlg r X) (ay : ProjAlg n Y) :
    (fun w => projPt (lift e A B L w)) '' source A B L =
      product e X Y ∩ target e A B := by
  ext P
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨px,py⟩ := lift_trace e A B L ax ay hw
    refine ⟨((lift_hol e A B L).2.2 w hw).2,?_,?_⟩
    · exact (show traceMatrix (pairIndex e) (projPt (lift e A B L w)) ∈ A.V by
        rw [px]
        exact in_target A hw.1)
    · exact (show traceMatrix e (projPt (lift e A B L w)) ∈ B.V by
        rw [py]
        exact in_target B hw.2)
  · rintro ⟨hp,hx,hy⟩
    obtain ⟨p,q,eq⟩ := product_mem e ax ay hp
    obtain ⟨ha,ea⟩ := A.coordinate ⟨p,hx⟩
    obtain ⟨hb,eb⟩ := B.coordinate ⟨q,hy⟩
    refine ⟨coord e A B L P,?_,?_⟩
    · simp only [coord,source,Set.mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨ha,hb⟩
    · simp only [lift,coord,ContinuousLinearEquiv.apply_symm_apply,tensor_proj,ea,eb,eq]

lemma coord_cont (ax : ProjAlg r X) (ay : ProjAlg n Y) :
    ContinuousOn (coord e A B L) (product e X Y ∩ target e A B) := by
  have ma : MapsTo (traceMatrix (pairIndex e)) (product e X Y ∩ target e A B) (X ∩ A.V) :=
    fun _ h => ⟨(product_mem e ax ay h.1).1,h.2.1⟩
  have mb : MapsTo (traceMatrix e) (product e X Y ∩ target e A B) (Y ∩ B.V) :=
    fun _ h => ⟨(product_mem e ax ay h.1).2.1,h.2.2⟩
  exact L.symm.continuous.comp_continuousOn
    ((A.cont.comp (traceMatrix _).continuous.continuousOn ma).prodMk
      (B.cont.comp (traceMatrix _).continuous.continuousOn mb))

lemma coord_ret (ax : ProjAlg r X) (ay : ProjAlg n Y)
    (w) (hw : w ∈ source A B L) : coord e A B L (projPt (lift e A B L w)) = w := by
  obtain ⟨px,py⟩ := lift_trace e A B L ax ay hw
  rw [coord,px,py,A.ret _ hw.1,B.ret _ hw.2,Prod.mk.eta,L.symm_apply_apply]
end SmallHodge.Padding

-- SegreSmooth
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m) (A : LiftChart X a) (B : LiftChart Y b)
    (L : HChartSpace (a+b) ≃L[ℂ] HChartSpace a × HChartSpace b)

lemma lift_inj (ax : ProjAlg r X) (ay : ProjAlg n Y)
    (w) (hw : w ∈ source A B L) :
    Function.Injective (fderiv ℝ (fun t => projPt (lift e A B L t)) w) := by
  intro v u h
  have dg := (lift_c1 (lift_hol e A B L) hw).differentiableAt one_ne_zero
  have ev := (lift_hol e A B L).1.eventually_mem hw
  apply L.injective
  apply Prod.ext
  · exact trace_inj A _ (trace_regular (pairIndex e))
      ((ContinuousLinearMap.fst ℂ _ _).comp L.toContinuousLinearMap) hw.1 dg
      (ev.mono fun _ ht => (lift_trace e A B L ax ay ht).1) h
  · exact trace_inj B _ (trace_regular e)
      ((ContinuousLinearMap.snd ℂ _ _).comp L.toContinuousLinearMap) hw.2 dg
      (ev.mono fun _ ht => (lift_trace e A B L ax ay ht).2) h

def productChart (ax : ProjAlg r X) (ay : ProjAlg n Y) :
    LiftChart (product e X Y) (a+b) where
  U := source A B L
  V := target e A B
  g := lift e A B L
  h := coord e A B L
  lift := lift_hol e A B L
  op := (A.op.preimage (traceMatrix _).continuous).inter (B.op.preimage (traceMatrix _).continuous)
  image := lift_image e A B L ax ay
  cont := coord_cont e A B L ax ay
  ret := coord_ret e A B L ax ay
  inj := lift_inj e A B L ax ay

lemma ofCharts (ax : ProjAlg r X) (cx : IsConnected X) (hx : HasCharts X a) :
    SmoothProj r a X := by
  refine ⟨ax,cx,?_⟩
  intro p hp
  obtain ⟨A,h⟩ := hx p hp
  exact ⟨A.U,A.V,A.g,A.h,A.lift,A.op,h,A.image,A.cont,A.ret,A.inj⟩

theorem product_smooth (sx : SmoothProj r a X) (sy : SmoothProj n b Y) :
    SmoothProj m (a+b) (product e X Y) := by
  apply ofCharts (product_alg e sx.1 sy.1) (product_connected e sx.2.1 sy.2.1)
  intro p hp
  obtain ⟨hx,hy,_⟩ := product_mem e sx.1 sy.1 hp
  obtain ⟨A,hA⟩ := smooth_charts sx _ hx
  obtain ⟨B,hB⟩ := smooth_charts sy _ hy
  exact ⟨productChart e A B (chartSpace a b) sx.1 sy.1,hA,hB⟩
end SmallHodge.Padding

-- PaddingMap
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}

structure Projection (Z : Set (HSpace m)) (Y : Set (HSpace n)) where
  f : C(HSpace m,HSpace n)
  reg : ContDiff ℝ ∞ f
  maps : MapsTo f Z Y
  hol : ∀ {s : ℕ} {U : Set (HChartSpace s)} {g : HChartSpace s → HomVec m},
    HolLiftInto Z U g → ∀ {u}, u ∈ U →
      ∃ (V : Set (HChartSpace s)) (h : HChartSpace s → HomVec n),
        HolLiftInto Y V h ∧ u ∈ V ∧
        (fun t => projPt (h t)) =ᶠ[𝓝 u] (fun t => f (projPt (g t)))
  small : ∀ {k : ℕ} {D : Set (HSpace m)}, D ⊆ Z → SmallSupport m k D →
    SmallSupport n k (f '' D)

def Projection.identity (Z : Set (HSpace m)) : Projection Z Z where
  f := ContinuousMap.id _
  reg := contDiff_id
  maps := fun _ h => h
  hol := by
    intro s U g h u hu
    exact ⟨U,g,h,hu,EventuallyEq.rfl⟩
  small := by
    intro k D _ hD
    simpa using hD

def Projection.comp (p : Projection Y X) (q : Projection Z Y) : Projection Z X where
  f := p.f.comp q.f
  reg := p.reg.comp q.reg
  maps := p.maps.comp q.maps
  hol := by
    intro s U g hg u hu
    obtain ⟨V,h,hh,hv,e⟩ := q.hol hg hu
    obtain ⟨W,l,hl,hw,t⟩ := p.hol hh hv
    refine ⟨W,l,hl,hw,t.trans ?_⟩
    exact e.mono fun _ eq => congrArg p.f eq
  small := by
    intro k D dz hd
    change SmallSupport r k ((p.f ∘ q.f) '' D)
    rw [Set.image_comp]
    exact p.small (q.maps.mono_left dz).image_subset (q.small dz hd)

def Projection.trace {e : SegreIndex r n m} (rows : SegreRows e Z)
    (tx : MapsTo (traceMatrix e) Z Y) : Projection Z Y where
  f := traceMatrix e
  reg := trace_regular e
  maps := tx
  hol := fun h _ hu => trace_lift rows tx h hu
  small := fun inc alg => trace_support e rows inc alg

lemma small_family {ι : Type} [Fintype ι] {k : ℕ} {D : ι → Set (HSpace m)}
    (h : ∀ i, SmallSupport m k (D i)) : SmallSupport m k (⋃ i, D i) := by
  classical
  suffices ∀ s : Finset ι, SmallSupport m k (⋃ i ∈ s, D i) by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
    exact ⟨projAlg_empty' _,0,fun _ _ h => False.elim h⟩
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact small_union (h i) ih
end SmallHodge.Padding

-- DescentObject
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}

abbrev Slots (A B : Obj) := Fin (B.n+1) → Fin (A.n+1)

structure Arrow (A B : Obj) extends Projection A.S B.S where
  rows : Set (Slots A B)
  cover : ∀ z ∈ coneOf A.S, ∃ i ∈ rows, z ∘ i ≠ 0
  rep : ∀ z ∈ coneOf A.S, ∀ i ∈ rows, z ∘ i ≠ 0 →
    projPt (z ∘ i) = f (projPt z)
variable {A B C : Obj}

def Arrow.restrict (f : Arrow A B) {S : Set A.Space} (alg : ProjAlg A.n S)
    (inc : S ⊆ A.S) : Arrow ⟨A.n,S,alg⟩ B where
  f := f.f
  reg := f.reg
  maps := f.maps.mono_left inc
  hol := by
    intro s U g h u hu
    exact f.hol (g := g) ⟨h.1,h.2.1,fun t ht =>
      ⟨(h.2.2 t ht).1,inc (h.2.2 t ht).2⟩⟩ hu
  small := fun sub h => f.small (sub.trans inc) h
  rows := f.rows
  cover := fun _ h => f.cover _ ⟨h.1,inc h.2⟩
  rep := fun _ h => f.rep _ ⟨h.1,inc h.2⟩

def Arrow.identity (A : Obj) : Arrow A A where
  toProjection := Projection.identity A.S
  rows := {id}
  cover := fun _ h => ⟨_,rfl,h.1⟩
  rep := by
    rintro z _ i hi _
    rw [mem_singleton_iff] at hi
    subst i
    rfl

def Arrow.comp (f : Arrow B C) (g : Arrow A B) : Arrow A C where
  toProjection := f.toProjection.comp g.toProjection
  rows := {i | ∃ j ∈ g.rows, ∃ l ∈ f.rows, i = j ∘ l}
  cover := by
    intro z hz
    obtain ⟨j,hj,nj⟩ := g.cover z hz
    have p : z ∘ j ∈ coneOf B.S := ⟨nj,by rw [g.rep z hz j hj nj]; exact g.maps hz.2⟩
    obtain ⟨l,hl,nl⟩ := f.cover _ p
    exact ⟨_,⟨j,hj,l,hl,rfl⟩,nl⟩
  rep := by
    rintro z hz _ ⟨j,hj,l,hl,rfl⟩ nz
    have nj : z ∘ j ≠ 0 := fun h => nz (congrArg (· ∘ l) h)
    have e := g.rep z hz j hj nj
    have p : z ∘ j ∈ coneOf B.S := ⟨nj,e.symm ▸ g.maps hz.2⟩
    exact (f.rep (z ∘ j) p l hl nz).trans (congrArg f.f e)

def Arrow.trace {e : SegreIndex r B.n A.n} (seg : SegreRows e A.S)
    (tx : MapsTo (traceMatrix e) A.S B.S) : Arrow A B where
  toProjection := Projection.trace seg tx
  rows := Set.range (fun l i => e (l,i))
  cover := by
    intro z hz
    obtain ⟨l,i,h⟩ := covers_all_slots e A.S z hz
    exact ⟨_,⟨l,rfl⟩,fun eq => h (congrFun eq i)⟩
  rep := by
    rintro z hz _ ⟨l,rfl⟩ nz
    obtain ⟨x,y,hx,_,h⟩ := seg z hz
    have eq : z ∘ (fun i => e (l,i)) = x l • y := funext (h l)
    have ne : x l ≠ 0 := fun n => nz (by rw [eq,n,zero_smul])
    exact (congrArg projPt eq).trans ((projPt_smul y ne).trans (trace_point e x y z hx h).symm)
end SmallHodge.Descent

-- DescentEqualizer
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
open MvPolynomial
variable {A B : Obj}

def cross (l r : Slots A B) (i j : Fin (B.n+1)) : MvPolynomial (Fin (A.n+1)) ℂ :=
  X (l i) * X (r j) - X (l j) * X (r i)

lemma cross_hom (l r : Slots A B) (i j) : (cross (A := A) (B := B) l r i j).IsHomogeneous (1+1) :=
  ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

lemma cross_iff (f g : Arrow A B) (z) (hz : z ∈ coneOf A.S) :
    f.f (projPt z) = g.f (projPt z) ↔
      ∀ l ∈ f.rows, ∀ r ∈ g.rows, ∀ i j, eval z (cross (A := A) (B := B) l r i j) = 0 := by
  simp only [cross,map_sub,map_mul,eval_X,sub_eq_zero]
  constructor
  · intro eq l hl r hr
    by_cases a : z ∘ l = 0
    · intro i j
      rw [show z (l i) = 0 from congrFun a i,show z (l j) = 0 from congrFun a j,zero_mul,zero_mul]
    by_cases b : z ∘ r = 0
    · intro i j
      rw [show z (r j) = 0 from congrFun b j,show z (r i) = 0 from congrFun b i,mul_zero,mul_zero]
    exact (diagonal a b).mp ((f.rep z hz l hl a).trans (eq.trans (g.rep z hz r hr b).symm))
  intro h
  obtain ⟨l,hl,a⟩ := f.cover z hz
  obtain ⟨r,hr,b⟩ := g.cover z hz
  rw [← f.rep z hz l hl a,← g.rep z hz r hr b]
  exact (diagonal a b).mpr (h l hl r hr)

theorem equalizer {I : Type} (f g : I → Arrow A B) :
    ProjAlg A.n {x | x ∈ A.S ∧ ∀ i, (f i).f x = (g i).f x} := by
  obtain ⟨F,hF,vF⟩ := A.alg
  let G : Eqns A.n := {p | ∃ i, ∃ l ∈ (f i).rows, ∃ r ∈ (g i).rows, ∃ u v,
    p = cross (A := A) (B := B) l r u v}
  refine ⟨F ∪ G,?_,?_⟩
  · rintro p (hp|⟨i,l,hl,r,hr,u,v,rfl⟩)
    · exact hF p hp
    exact ⟨1+1,cross_hom (A := A) (B := B) l r u v⟩
  intro P
  constructor
  · rintro ⟨hp,h⟩
    obtain ⟨z,hz,rfl,hf⟩ := (vF P).mp hp
    refine ⟨z,hz,rfl,?_⟩
    rintro p (hP|⟨i,l,hl,r,hr,u,v,rfl⟩)
    · exact hf p hP
    exact (cross_iff (f i) (g i) z ⟨hz,hp⟩).mp (h i) l hl r hr u v
  rintro ⟨z,hz,rfl,h⟩
  have hp := (vF _).mpr ⟨z,hz,rfl,fun p hp => h p (.inl hp)⟩
  refine ⟨hp,fun i => (cross_iff (f i) (g i) z ⟨hz,hp⟩).mpr ?_⟩
  exact fun l hl r hr u v => h _ (.inr ⟨i,l,hl,r,hr,u,v,rfl⟩)
end SmallHodge.Descent

-- ProjectionActive
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {z y : HomVec n} {w : HomVec m}

lemma Inverse.recover (I : Inverse Y T) (hw : w ∈ coneOf (target Y T))
    (ne : eval w I.q ≠ 0) :
    I.frac w ∈ coneOf Y ∧ rows T (I.frac w) = w := by
  obtain ⟨v,hv,rfl⟩ := target_cone I.avoids hw
  rw [I.frac_eq hv ne]
  exact ⟨hv,rfl⟩

lemma Inverse.unique (I : Inverse Y T) (hz : z ∈ coneOf Y) (hy : y ∈ coneOf Y)
    (ne : eval (rows T z) I.q ≠ 0) (e : projPt (rows T z) = projPt (rows T y)) :
    projPt z = projPt y := by
  obtain ⟨c,nc,h⟩ := Facts.exists_smul_of_projPt_eq (I.avoids _ hz) (I.avoids _ hy) e
  rw [← rows_smul] at h
  have ne' : eval (rows T (c • y)) I.q ≠ 0 := h ▸ ne
  have u : z = c • y := by
    calc
      z = I.frac (rows T z) := (I.frac_eq hz ne).symm
      _ = c • y := by rw [h,I.frac_eq (cone_scale hy nc) ne']
  rw [u,projPt_smul _ nc]

def Inverse.active (I : Inverse Y T) : Set (HSpace m) :=
  {x | ∃ w ∈ coneOf (target Y T), projPt w = x ∧ eval w I.q ≠ 0}

lemma Inverse.active_iff (I : Inverse Y T) (hw : w ∈ coneOf (target Y T)) :
    projPt w ∈ I.active ↔ eval w I.q ≠ 0 := by
  constructor
  · rintro ⟨v,hv,e,nv⟩
    obtain ⟨c,nc,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 hv.1 e.symm
    rw [Facts.eval_smul I.hq]
    exact mul_ne_zero (pow_ne_zero _ nc) nv
  exact fun ne => ⟨_,hw,rfl,ne⟩
open Classical in
def pick (Y : Set (HSpace n)) (T : MatrixRows n m) (x : HSpace m) : HSpace n :=
  if h : ∃ z ∈ coneOf Y, projPt (rows T z) = x then projPt h.choose else 0

lemma Inverse.pick_eq (I : Inverse Y T) (hz : z ∈ coneOf Y)
    (ne : eval (rows T z) I.q ≠ 0) : pick Y T (projPt (rows T z)) = projPt z := by
  classical
  have e : ∃ v ∈ coneOf Y, projPt (rows T v) = projPt (rows T z) := ⟨z,hz,rfl⟩
  rw [pick,dif_pos e]
  exact (I.unique hz e.choose_spec.1 ne e.choose_spec.2.symm).symm

lemma Inverse.pick_frac (I : Inverse Y T) (hw : w ∈ coneOf (target Y T))
    (ne : eval w I.q ≠ 0) : pick Y T (projPt w) = projPt (I.frac w) := by
  obtain ⟨z,hz,rfl⟩ := target_cone I.avoids hw
  rw [I.frac_eq hz ne,I.pick_eq hz ne]
end SmallHodge.Descent.Projection

-- ProjectionExtend
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {U V : Set (HChartSpace d)}
  {g : HChartSpace d → HomVec m} {h : HChartSpace d → HomVec n} {x : HChartSpace d}

lemma Inverse.check_extension (I : Inverse Y T) (alg : ProjAlg n Y)
    (hg : HolLiftInto (target Y T) U g) (op : IsOpen V) (sub : V ⊆ U)
    (dense : V ⊆ closure {y ∈ V | eval (g y) I.q ≠ 0})
    (dh : DifferentiableOn ℂ h V)
    (agree : ∀ y ∈ V, eval (g y) I.q ≠ 0 → h y = I.frac (g y)) :
    HolLiftInto Y V h ∧ ∀ y ∈ V, rows T (h y) = g y := by
  let D := {y ∈ V | eval (g y) I.q ≠ 0}
  have good (y) (hy : y ∈ D) : h y ∈ coneOf Y ∧ rows T (h y) = g y := by
    rw [agree y hy.1 hy.2]
    exact I.recover (hg.2.2 _ (sub hy.1)) hy.2
  have full (y) (hy : y ∈ V) : rows T (h y) = g y := by
    have nn : NeBot (𝓝[D] y) := mem_closure_iff_nhdsWithin_neBot.mp (dense hy)
    have cp := (rows_continuous T).continuousAt.comp (dh.differentiableAt
      (op.mem_nhds hy)).continuousAt
    have cg := (hg.2.1.differentiableAt (hg.1.mem_nhds (sub hy))).continuousAt
    apply tendsto_nhds_unique (cp.continuousWithinAt (s := D))
    apply (cg.continuousWithinAt (s := D)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (good u hu).2.symm
  refine ⟨⟨op,dh,?_⟩,full⟩
  intro y hy
  have nz : h y ≠ 0 := by
    intro he
    apply (hg.2.2 y (sub hy)).1
    rw [← full y hy,he]
    funext i
    simp [SupportDimension.rows]
  apply cone_of_affine alg nz
  have c := (dh.differentiableAt (op.mem_nhds hy)).continuousAt
  have hcl := (c.continuousWithinAt (s := D)).mem_closure (dense hy)
    (show MapsTo h D (affine Y) from fun u hu => affine_of_cone (good u hu).1)
  rwa [(closed_affine Y).closure_eq] at hcl
open QuotientExtension

lemma Inverse.extension (I : Inverse Y T) (alg : ProjAlg n Y)
    (hg : HolLiftInto (target Y T) U g) (hx : x ∈ U)
    (cl : x ∈ closure {y | eval (g y) I.q ≠ 0}) :
    ∃ V : Set (HChartSpace d), x ∈ V ∧ V ⊆ U ∧
      V ⊆ closure {y ∈ V | eval (g y) I.q ≠ 0} ∧
      ∃ h : HChartSpace d → HomVec n, HolLiftInto Y V h ∧
        (∀ y ∈ V, rows T (h y) = g y) ∧
        ∀ y ∈ V, eval (g y) I.q ≠ 0 → h y = I.frac (g y) := by
  obtain ⟨M,pos,bd⟩ := I.frac_bound alg
  let W := {y ∈ U | ‖g y‖ < ‖g x‖ + 1}
  have op : IsOpen W := hg.2.1.continuousOn.norm.isOpen_inter_preimage hg.1 isOpen_Iio
  have hxw : x ∈ W := ⟨hx,by linarith⟩
  have diff (p : ConePoly m) (y) (hy : y ∈ W) :
      DifferentiableAt ℂ (fun u => eval (g u) p) y :=
    (differentiable_eval hg.2.1 p).differentiableAt (hg.1.mem_nhds hy.1)
  obtain ⟨s⟩ := slice_exists op hxw (diff I.q) cl
  let h (y : HChartSpace d) : HomVec n := fun i => s.extend (fun u => eval (g u) (I.p i)) y
  have sub : s.V ⊆ U := fun _ hy => (s.sub hy).1
  have dense := s.dense (diff I.q)
  have dh : DifferentiableOn ℂ h s.V := differentiableOn_pi.mpr fun i y hy =>
    (s.diff (diff (I.p i)) (diff I.q) hy).differentiableWithinAt
  have agree : ∀ y ∈ s.V, eval (g y) I.q ≠ 0 → h y = I.frac (g y) := by
    intro y hy ne
    funext i
    exact s.agree (diff (I.p i)) (diff I.q)
      (fun u hu => (bd _ (hg.2.2 _ hu.1) i).trans (mul_le_mul_of_nonneg_left hu.2.le pos.le))
      hy ne
  obtain ⟨hol,eq⟩ := I.check_extension alg hg s.op sub dense dh agree
  exact ⟨s.V,s.base,sub,dense,h,hol,eq,agree⟩
end SmallHodge.Descent.Projection

-- TransverseCut
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SupportLiftBase
open SupportDimension.Facts MvPolynomial
open scoped Topology
variable {n d : ℕ} {Y : Set (HSpace n)} {L : HyperplaneRow n}

theorem Transverse.regular (good : Transverse Y d L) :
    RegularOn eval (coneOf Y) (equation L) := by
  intro q van z hz
  by_contra nonzero
  obtain ⟨A,mem,t⟩ := good _ hz.2
  let u := A.h (projPt z)
  obtain ⟨hu,eu⟩ := A.coordinate ⟨hz.2,mem⟩
  obtain ⟨a,na,eq⟩ := exists_smul_of_projPt_eq hz.1 (A.lift.2.2 _ hu).1 eu.symm
  have diff : DifferentiableOn ℂ (fun v => a • A.g v) A.U :=
    A.lift.2.1.const_smul a
  have cont : ContinuousAt (fun v => eval (a • A.g v) q) u :=
    (differentiable_eval diff q).continuousOn.continuousAt (A.lift.1.mem_nhds hu)
  have near : ∀ᶠ v in 𝓝 u, eval (a • A.g v) q ≠ 0 :=
    cont.eventually_ne (by unfold u; rwa [← eq])
  have zero : ∀ᶠ v in 𝓝 u, L (A.g v) = 0 := by
    filter_upwards [near,A.lift.1.mem_nhds hu] with v nv hv
    have cone : a • A.g v ∈ coneOf Y :=
      ⟨smul_ne_zero na (A.lift.2.2 _ hv).1,by rw [projPt_smul _ na]; exact (A.lift.2.2 _ hv).2⟩
    by_contra bad
    apply nv
    apply van _ cone
    rw [eval_equation,map_smul,smul_eq_mul]
    exact mul_ne_zero na bad
  apply t u hu zero.self_of_nhds
  have left := L.hasFDerivAt.comp u (A.lift.2.1.differentiableAt (A.lift.1.mem_nhds hu)).hasFDerivAt
  have right : HasFDerivAt (L ∘ A.g) (0 : HChartSpace d →L[ℂ] ℂ) u :=
    (hasFDerivAt_const _ _).congr_of_eventuallyEq zero
  exact left.unique right

theorem Transverse.proper (good : Transverse Y d L)
    (cone : (coneOf Y).Nonempty) : ¬ Y ⊆ sectionOf Y L := by
  intro all
  obtain ⟨z,hz⟩ := cone
  have h := good.regular 1 (fun w hw ne =>
    (ne (cutSet_zero (S := Y) (homogeneous_equation L) w ⟨hw.1,all hw.2⟩)).elim) z hz
  exact one_ne_zero ((map_one (eval z)).symm.trans h)
end SupportDimension

-- BertiniFlag
namespace SupportDimension
open Set OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}

theorem ChartedProjective.section_charted {L : HyperplaneRow n}
    (h : ChartedProjective C (d+1)) (t : Transverse C (d+1) L) :
    ChartedProjective (sectionOf C L) d :=
  ⟨section_alg h.alg L,section_nonempty h.charts h.alg h.ne L,t.charts⟩

theorem ChartedProjective.hyperplane (h : ChartedProjective C (d+1)) :
    ∃ L : HyperplaneRow n, Transverse C (d+1) L ∧
      ChartedProjective (sectionOf C L) d ∧
      RegularOn MvPolynomial.eval (coneOf C) (equation L) ∧ ¬ C ⊆ sectionOf C L := by
  obtain ⟨L,t⟩ := h.charts.transverse_exists
  exact ⟨L,t,h.section_charted t,t.regular,t.proper h.cone⟩
end SupportDimension

-- DominantChart
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
variable {A B : Obj} {S : Set (HSpace m)}

structure ChartMap (S : Set (HSpace m)) (d : ℕ) (B : Obj)
    (f : HSpace m → B.Space) where
  P : LiftChart S d
  h : HChartSpace d → HomVec B.n
  target : HolLiftInto B.S P.U h
  agrees : ∀ u ∈ P.U, projPt (h u) = f (projPt (P.g u))
variable {d : ℕ} {f : HSpace m → B.Space} (D : ChartMap S d B f)

lemma ChartMap.coord {x} (hx : x ∈ S ∩ D.P.V) :
    D.P.h x ∈ D.P.U ∧ projPt (D.h (D.P.h x)) = f x := by
  obtain ⟨hu,eq⟩ := D.P.coordinate hx
  exact ⟨hu,(D.agrees _ hu).trans (congrArg f eq)⟩

lemma ChartMap.maps : MapsTo f (S ∩ D.P.V) B.S := by
  intro x hx
  obtain ⟨hu,eq⟩ := D.coord hx
  exact eq ▸ (D.target.2.2 _ hu).2

lemma ChartMap.continuous : ContinuousOn f (S ∩ D.P.V) := by
  have h := (lift_continuous D.target).comp D.P.cont
    (show MapsTo D.P.h (S ∩ D.P.V) D.P.U from fun _ hx => (D.coord hx).1)
  exact h.congr fun _ hx => (D.coord hx).2.symm

def HolMap (S : Set (HSpace m)) (d : ℕ) (B : Obj) (f : HSpace m → B.Space) : Prop :=
  ∀ x ∈ S, ∃ D : ChartMap S d B f, x ∈ D.P.V

lemma HolMap.charts (h : HolMap S d B f) : HasCharts S d := by
  intro x hx
  obtain ⟨D,mem⟩ := h x hx
  exact ⟨D.P,mem⟩

lemma HolMap.maps (h : HolMap S d B f) : MapsTo f S B.S := by
  intro x hx
  obtain ⟨D,mem⟩ := h x hx
  exact D.maps ⟨hx,mem⟩

lemma HolMap.continuous (h : HolMap S d B f) : ContinuousOn f S := by
  intro x hx
  obtain ⟨D,mem⟩ := h x hx
  exact (D.continuous x ⟨hx,mem⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin S (D.P.op.mem_nhds mem))
end SmallHodge.Descent

-- ProjectionGlue
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {S D E : Set (HSpace r)} {V : Set (HChartSpace d)}
  {h : HChartSpace d → HomVec B.n} {j : HSpace r → B.Space}
open Classical in
def glue (E : Set (HSpace r)) (j : HSpace r → HSpace n) (x : HSpace r) : HSpace n :=
  if x ∈ E then j x else limUnder (𝓝[E] x) j

lemma on_domain {x} (hx : x ∈ E) : glue E j x = j x := by
  classical
  rw [glue,if_pos hx]

lemma glue_eq (P : LiftChart (closure E) d) (hol : HolLiftInto B.S P.U h)
    (eq : ∀ v ∈ P.U, projPt (P.g v) ∈ E → projPt (h v) = j (projPt (P.g v))) :
    ∀ v ∈ P.U, projPt (h v) = glue E j (projPt (P.g v)) := by
  let f : HSpace r → B.Space := fun x => projPt (h (P.h x))
  let D : ChartMap (closure E) d B f :=
    ⟨P,h,hol,fun u hu => by dsimp [f]; rw [P.ret u hu]⟩
  intro v hv
  let x := projPt (P.g v)
  have hx : x ∈ closure E ∩ P.V := by rw [← P.image]; exact ⟨v,hv,rfl⟩
  have nn : NeBot (𝓝[E] x) := mem_closure_iff_nhdsWithin_neBot.mp hx.1
  have mem : ∀ᶠ y in 𝓝[E] x, y ∈ closure E ∩ P.V :=
    inter_mem (mem_of_superset self_mem_nhdsWithin subset_closure)
      (mem_nhdsWithin_of_mem_nhds (P.op.mem_nhds hx.2))
  have lim : Tendsto f (𝓝[E] x) (𝓝 (f x)) :=
    (D.continuous x hx).mono_of_mem_nhdsWithin mem
  have ej : f =ᶠ[𝓝[E] x] j := by
    filter_upwards [mem,self_mem_nhdsWithin] with y hy ye
    obtain ⟨u,hu,rfl⟩ := (show y ∈ (fun t => projPt (P.g t)) '' P.U by rw [P.image]; exact hy)
    exact (D.agrees u hu).symm.trans (eq u hu ye)
  classical
  by_cases he : x ∈ E
  · rw [on_domain (j := j) he]
    exact eq v hv he
  change _ = glue E j x
  rw [glue,if_neg he]
  exact (D.agrees v hv).trans (lim.congr' ej).limUnder_eq.symm

theorem glue_chart (P : LiftChart S d) (inc : closure E ⊆ S)
    (sub : V ⊆ P.U) (inside : ∀ v ∈ V, projPt (P.g v) ∈ closure E)
    (hol : HolLiftInto B.S V h)
    (eq : ∀ v ∈ V, projPt (P.g v) ∈ E → projPt (h v) = j (projPt (P.g v)))
    {u} (hu : u ∈ V) :
    ∃ D : ChartMap (closure E) d B (glue E j), projPt (P.g u) ∈ D.P.V := by
  obtain ⟨Q,qu,qg⟩ := narrow P hol.1 sub inc inside
  have target : HolLiftInto B.S Q.U h := qu.symm ▸ hol
  have a : ∀ v ∈ Q.U, projPt (Q.g v) ∈ E → projPt (h v) = j (projPt (Q.g v)) := by
    rw [qu,qg]
    exact eq
  refine ⟨⟨Q,h,target,glue_eq Q target a⟩,?_⟩
  have mem : projPt (P.g u) ∈ closure E ∩ Q.V := by
    rw [← Q.image,qu,qg]
    exact ⟨u,hu,rfl⟩
  exact mem.2
end SmallHodge.Descent.Projection

-- DominantGraph
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
variable {B : Obj} {d : ℕ} {S : Set (HSpace m)} {f : HSpace m → B.Space}
variable (e : SegreIndex m B.n r) (D : ChartMap S d B f)

def pairMap {n : ℕ} (e : SegreIndex m n r) (f : HSpace m → HSpace n) (x : HSpace m) :=
  kron e (x,f x)

def pairLift (u : HChartSpace d) := tensor e (D.P.g u) (D.h u)

lemma pairLift_proj {u} (hu : u ∈ D.P.U) :
    projPt (pairLift e D u) = pairMap e f (projPt (D.P.g u)) := by
  rw [pairLift,tensor_proj,D.agrees u hu]
  rfl

lemma pairLift_hol : HolLiftInto (pairMap e f '' S) D.P.U (pairLift e D) := by
  refine ⟨D.P.lift.1,?_,?_⟩
  · apply differentiableOn_pi.mpr
    intro a
    exact (differentiableOn_pi.mp D.P.lift.2.1 (e.symm a).1).mul
      (differentiableOn_pi.mp D.target.2.1 (e.symm a).2)
  intro u hu
  exact ⟨tensor_ne e (D.P.lift.2.2 u hu).1 (D.target.2.2 u hu).1,_,
    (D.P.lift.2.2 u hu).2,(pairLift_proj e D hu).symm⟩
variable (h : HolMap S d B f) (alg : ProjAlg m S)
include h alg in
lemma read_pair {x} (hx : x ∈ S) :
    traceMatrix (pairIndex e) (pairMap e f x) = x ∧ traceMatrix e (pairMap e f x) = f x :=
  pair_traces e alg B.alg hx (h.maps hx)

def chartGraph (t : HolMap S d B f) (a : ProjAlg m S) :
    LiftChart (pairMap e f '' S) d where
  U := D.P.U
  V := traceMatrix (pairIndex e) ⁻¹' D.P.V
  g := pairLift e D
  h := D.P.h ∘ traceMatrix (pairIndex e)
  lift := pairLift_hol e D
  op := D.P.op.preimage (traceMatrix _).continuous
  image := by
    ext p
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨((pairLift_hol e D).2.2 _ hu).2,?_⟩
      change traceMatrix (pairIndex e) (projPt (pairLift e D u)) ∈ D.P.V
      rw [pairLift_proj e D hu,(read_pair e t a (D.P.lift.2.2 _ hu).2).1]
      exact (show projPt (D.P.g u) ∈ S ∩ D.P.V from D.P.image ▸ mem_image_of_mem _ hu).2
    rintro ⟨⟨x,hx,rfl⟩,mem⟩
    rw [mem_preimage,(read_pair e t a hx).1] at mem
    obtain ⟨hu,eq⟩ := D.P.coordinate ⟨hx,mem⟩
    exact ⟨_,hu,(pairLift_proj e D hu).trans (congrArg (pairMap e f) eq)⟩
  cont := D.P.cont.comp (traceMatrix _).continuous.continuousOn (by
    rintro _ ⟨⟨x,hx,rfl⟩,mem⟩
    exact ⟨by rw [(read_pair e t a hx).1]; exact hx,mem⟩)
  ret := by
    intro u hu
    rw [Function.comp_apply,pairLift_proj e D hu,(read_pair e t a (D.P.lift.2.2 _ hu).2).1,
      D.P.ret _ hu]
  inj := by
    intro u hu v w eq
    have dg := (lift_c1 (pairLift_hol e D) hu).differentiableAt one_ne_zero
    exact trace_inj D.P _ (trace_regular (pairIndex e)) (ContinuousLinearMap.id ℂ _) hu dg
      ((D.P.lift.1.eventually_mem hu).mono fun s hs =>
        (congrArg (traceMatrix (pairIndex e)) (pairLift_proj e D hs)).trans
          (read_pair e t a (D.P.lift.2.2 s hs).2).1) eq
include h alg in
lemma graph_charts : HasCharts (pairMap e f '' S) d := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨D,mem⟩ := h x hx
  refine ⟨chartGraph e D h alg,?_⟩
  change traceMatrix (pairIndex e) (pairMap e f x) ∈ D.P.V
  rwa [(read_pair e h alg hx).1]
end SmallHodge.Descent

-- DescentPower
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
variable {A B : Obj}

def both (A B : Obj) : Obj :=
  ⟨_,product (slotPair A.n B.n) A.S B.S,product_alg _ A.alg B.alg⟩

lemma reversed {e : SegreIndex r n m} {S : Set (HSpace m)} (h : SegreRows e S) :
    SegreRows (pairIndex e) S := by
  intro z hz
  obtain ⟨x,y,hx,hy,eq⟩ := h z hz
  exact ⟨y,x,hy,hx,fun i l => (eq l i).trans (mul_comm _ _)⟩

def fst (A B : Obj) : Arrow (both A B) A :=
  Arrow.trace (reversed (rows (slotPair A.n B.n) A.alg B.alg))
    (fun _ h => (product_mem _ A.alg B.alg h).1)

def snd (A B : Obj) : Arrow (both A B) B :=
  Arrow.trace (rows (slotPair A.n B.n) A.alg B.alg)
    (fun _ h => (product_mem _ A.alg B.alg h).2.1)

lemma realize_two {x y} (hx : x ∈ A.S) (hy : y ∈ B.S) :
    ∃ z ∈ (both A B).S, (fst A B).f z = x ∧ (snd A B).f z = y :=
  ⟨_,⟨(x,y),⟨hx,hy⟩,rfl⟩,pair_traces (slotPair A.n B.n) A.alg B.alg hx hy⟩

structure Power (A : Obj) (n : ℕ) where
  P : Obj
  proj : Fin (n+1) → Arrow P A
  realize : ∀ y : Fin (n+1) → A.Space, (∀ i, y i ∈ A.S) →
    ∃ z ∈ P.S, ∀ i, (proj i).f z = y i

def Power.next (R : Power A n) : Power A (n+1) where
  P := both A R.P
  proj := Fin.cons (fst A R.P) (fun i => (R.proj i).comp (snd A R.P))
  realize := by
    intro y hy
    obtain ⟨v,hv,ev⟩ := R.realize (fun i => y i.succ) (fun i => hy i.succ)
    obtain ⟨z,hz,hx,ez⟩ := realize_two (A := A) (B := R.P) (hy 0) hv
    refine ⟨z,hz,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i =>
      rw [Fin.cons_succ]
      exact (congrArg (R.proj i).f ez).trans (ev i)

def power (A : Obj) : ∀ n, Power A n
  | 0 => ⟨A,fun _ => Arrow.identity _,fun y h => ⟨_,h 0,fun i => congrArg y (show (0 : Fin (0+1)) = i by omega)⟩⟩
  | n+1 => (power A n).next
end SmallHodge.Descent

-- DominantImages
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
variable {B : Obj} {d : ℕ} {S : Set (HSpace m)} {f : HSpace m → B.Space}
variable (e : SegreIndex m B.n r) (D : ChartMap S d B f)

theorem HolMap.presentation (h : HolMap S d B f) (comp : IsCompact S) :
    ∃ (A : Obj) (p : Arrow A B), HasCharts A.S d ∧ p.f '' A.S = f '' S := by
  let b := slotPair m B.n
  have alg := Chow.algebraic h.charts comp
  have ch := graph_charts b h alg
  have compact : IsCompact (pairMap b f '' S) := comp.image_of_continuousOn
    ((kron b).continuous.comp_continuousOn (continuousOn_id.prodMk h.continuous))
  let A : Obj := ⟨_,_,Chow.algebraic ch compact⟩
  have seg : SegreRows b A.S := by
    intro z hz
    obtain ⟨nz,x,hx,e⟩ := hz
    exact rows b alg B.alg z ⟨nz,(x,f x),⟨hx,h.maps hx⟩,e⟩
  have tx : MapsTo (traceMatrix b) A.S B.S := by
    rintro _ ⟨x,hx,rfl⟩
    exact (read_pair b h alg hx).2.symm ▸ h.maps hx
  refine ⟨A,Arrow.trace seg tx,ch,?_⟩
  change traceMatrix b '' (pairMap b f '' S) = _
  rw [← Set.image_comp]
  exact Set.EqOn.image_eq fun _ hx => (read_pair b h alg hx).2

lemma Arrow.algebraic {A : Obj} (p : Arrow A B) : ProjAlg B.n (p.f '' A.S) :=
  (p.small Subset.rfl A.small).1

theorem HolMap.algebraic (h : HolMap S d B f) (comp : IsCompact S) :
    ProjAlg B.n (f '' S) := by
  obtain ⟨A,p,_,eq⟩ := h.presentation comp
  exact eq ▸ p.algebraic

def DenseIn (B : Obj) (V : Set B.Space) : Prop :=
  ∀ Z, ProjAlg B.n Z → V ⊆ Z → B.S ⊆ Z

theorem HolMap.surjective (h : HolMap S d B f) (comp : IsCompact S)
    (u : DenseIn B (f '' S)) : f '' S = B.S :=
  Subset.antisymm h.maps.image_subset (u _ (h.algebraic comp) Subset.rfl)
end SmallHodge.Descent

-- ProjectionTransfer
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows B.n m} {S : Set (HSpace r)} {f : HSpace r → HSpace m}

abbrev imageObj (B : Obj) (T : MatrixRows B.n m) (I : Inverse B.S T) : Obj :=
  ⟨m,target B.S T,target_alg B.alg I.avoids⟩

def domain (S : Set (HSpace r)) (f : HSpace r → HSpace m)
    {n} {Y : Set (HSpace n)} {T : MatrixRows n m} (I : Inverse Y T) : Set (HSpace r) :=
  {x ∈ S | f x ∈ I.active}

def lifted (S : Set (HSpace r)) (f : HSpace r → HSpace m)
    {n} {Y : Set (HSpace n)} {T : MatrixRows n m} (I : Inverse Y T) :
    HSpace r → HSpace n :=
  glue (domain S f I) (fun x => pick Y T (f x))
variable (I : Inverse B.S T) (D : ChartMap S d (imageObj B T I) f)

lemma in_domain {v} (hv : v ∈ D.P.U) :
    projPt (D.P.g v) ∈ domain S f I ↔ eval (D.h v) I.q ≠ 0 := by
  change (_ ∈ S ∧ f _ ∈ I.active) ↔ _
  rw [← D.agrees v hv,I.active_iff (D.target.2.2 v hv)]
  exact and_iff_right (D.P.lift.2.2 _ hv).2

lemma in_closure {x} (hx : x ∈ closure (domain S f I)) (hx' : x ∈ S ∩ D.P.V) :
    D.P.h x ∈ closure {v | eval (D.h v) I.q ≠ 0} := by
  have cl : x ∈ closure (domain S f I ∩ D.P.V) := by
    apply mem_closure_iff.mpr
    intro U op xu
    obtain ⟨y,⟨yu,yv⟩,ye⟩ := mem_closure_iff.mp hx _ (op.inter D.P.op) ⟨xu,hx'.2⟩
    exact ⟨y,yu,ye,yv⟩
  have c := (D.P.cont x hx').mono (show domain S f I ∩ D.P.V ⊆ S ∩ D.P.V from
    fun _ h => ⟨h.1.1,h.2⟩)
  apply c.mem_closure cl
  intro y hy
  obtain ⟨hu,eq⟩ := D.P.coordinate (x := y) ⟨hy.1.1,hy.2⟩
  exact (in_domain I D hu).mp (eq.symm ▸ hy.1)

theorem lift_chart (comp : IsCompact S) {x} (hx : x ∈ closure (domain S f I))
    (hx' : x ∈ D.P.V) :
    ∃ E : ChartMap (closure (domain S f I)) d B (lifted S f I), x ∈ E.P.V := by
  have inc : closure (domain S f I) ⊆ S := closure_minimal (fun _ h => h.1) comp.isClosed
  have h : x ∈ S ∩ D.P.V := ⟨inc hx,hx'⟩
  obtain ⟨hu,eq⟩ := D.P.coordinate h
  obtain ⟨V,hv,sub,dense,g,hg,_,agree⟩ :=
    I.extension B.alg D.target hu (in_closure I D hx h)
  rw [← eq]
  refine glue_chart (j := fun y => pick B.S T (f y)) D.P inc sub ?_ hg ?_ hv
  · intro y hy
    refine (lift_continuous D.P.lift _ (sub hy) |>.mono (show
      {u ∈ V | eval (D.h u) I.q ≠ 0} ⊆ D.P.U from fun _ ht => sub ht.1)).mem_closure
        (dense hy) ?_
    exact fun u h => (in_domain I D (sub h.1)).mpr h.2
  intro y hy ye
  have ne := (in_domain I D (sub hy)).mp ye
  rw [agree y hy ne,← D.agrees y (sub hy),I.pick_frac (D.target.2.2 _ (sub hy)) ne]

theorem lift_hol (comp : IsCompact S) (h : HolMap S d (imageObj B T I) f) :
    HolMap (closure (domain S f I)) d B (lifted S f I) := by
  intro x hx
  obtain ⟨A,mem⟩ := h x (closure_minimal (fun _ e => e.1) comp.isClosed hx)
  exact lift_chart I A comp hx mem
end SmallHodge.Descent.Projection

-- ProjectionSurjective
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows B.n m} {S : Set (HSpace r)} {f : HSpace r → HSpace m}
variable (I : Inverse B.S T)

lemma lift_compact (comp : IsCompact S) : IsCompact (closure (domain S f I)) :=
  comp.of_isClosed_subset isClosed_closure (closure_minimal (fun _ h => h.1) comp.isClosed)

lemma over_active (surj : f '' S = target B.S T) {z} (hz : z ∈ coneOf B.S)
    (ne : eval (rows T z) I.q ≠ 0) :
    projPt z ∈ lifted S f I '' closure (domain S f I) := by
  have hr := target_rep I.avoids hz
  obtain ⟨x,hx,ex⟩ := surj.symm.subset hr.2
  have inD : x ∈ domain S f I := ⟨hx,by rw [ex]; exact (I.active_iff hr).mpr ne⟩
  refine ⟨x,subset_closure inD,?_⟩
  rw [lifted,on_domain (B := B) inD]
  exact (congrArg (pick B.S T) ex).trans (I.pick_eq hz ne)

lemma exceptional_proper : ¬ B.S ⊆ lineLocus (pull T I.q) := by
  intro sub
  obtain ⟨z,hz,ne⟩ := I.good
  exact ne ((pull_eval T z I.q).symm.trans (vanish_iff.mp (vanish_of_line sub) z hz))

theorem lift_surjective (irr : Irred B.S) (comp : IsCompact S)
    (h : HolMap S d (imageObj B T I) f) (surj : f '' S = target B.S T) :
    lifted S f I '' closure (domain S f I) = B.S := by
  have hol := lift_hol I comp h
  refine Set.Subset.antisymm hol.maps.image_subset ?_
  have alg := hol.algebraic (lift_compact I comp)
  refine (irred_union B.alg irr alg (lineLocus_alg (pull T I.q)) ?_).resolve_right
    (exceptional_proper I)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep_of_mem B.alg hx
  by_cases e : eval (rows T z) I.q = 0
  · right
    refine ⟨z,hz,rfl,(line_zero _ _).mpr ?_⟩
    intro c _
    rw [pull_eval,rows_smul,Facts.eval_smul I.hq,e,mul_zero]
  exact Or.inl (over_active I surj ⟨hz,hx⟩ e)

def Covered (B : Obj) : Prop :=
  ∃ (r d : ℕ) (S : Set (HSpace r)) (f : HSpace r → B.Space),
    IsCompact S ∧ HolMap S d B f ∧ f '' S = B.S

theorem lift_cover (irr : Irred B.S) (cover : Covered (imageObj B T I)) :
    Covered B := by
  obtain ⟨r,d,S,f,c,h,e⟩ := cover
  exact ⟨r,d,_,_,lift_compact I c,lift_hol I c h,lift_surjective I irr c h e⟩
end SmallHodge.Descent.Projection

-- ProjectionDominance
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {Z : Set (HSpace n)}

lemma regular_from_prime (pr : (vanish Y).IsPrime) {p} (non : p ∉ vanish Y) :
    RegularOn eval (coneOf Y) p := by
  intro q h
  have mul : p * q ∈ vanish Y := by
    apply vanish_iff.mpr
    intro z hz
    rw [map_mul]
    by_cases e : eval z p = 0
    · rw [e,zero_mul]
    rw [h z hz e,mul_zero]
  exact vanish_iff.mp ((pr.mem_or_mem mul).resolve_left non)

theorem separate_base (alg : ProjAlg n Y) (irr : Irred Y) (a : Avoids Y T)
    (az : ProjAlg n Z) (sub : Z ⊂ Y) :
    ∃ p : ConePoly m, p ≠ 0 ∧ ∀ z ∈ coneOf Z, eval (rows T z) p = 0 := by
  obtain ⟨q,hq,nq⟩ := outside_ideal alg az sub.2
  let g := fun j => linearRow (T j)
  have col (i : Fin (n+1)) : ∃ f : Polynomial (ConePoly m), f.Monic ∧
      ∀ z ∈ coneOf Y, Polynomial.eval₂ (eval (rowValues g z)) (z i) f = 0 := by
    obtain ⟨p,hp,e⟩ := integral_given_rows alg a i
    exact ⟨p,hp,fun z hz => by rw [show rowValues g z = rows T z from eval_rows T z,e z hz]⟩
  obtain ⟨w,hw,ann⟩ := integral_coordinates _ g col q
  obtain ⟨p,hp,e⟩ := eliminate_divisor _ g q (regular_from_prime (prime_vanish alg irr) nq)
    w hw.ne_zero ann
  refine ⟨p,hp,?_⟩
  intro z hz
  rw [← eval_rows]
  exact e z ⟨hz.1,sub.1 hz.2⟩ (vanish_iff.mp hq z hz)

def BaseOpen (T : MatrixRows n m) (Z : Set (HSpace n)) : Prop :=
  (interior (rows T '' coneOf Z)).Nonempty

theorem open_full (alg : ProjAlg n Y) (irr : Irred Y) (a : Avoids Y T)
    (az : ProjAlg n Z) (sub : Z ⊆ Y) (base : BaseOpen T Z) : Z = Y := by
  apply Subset.antisymm sub
  by_contra no
  obtain ⟨p,hp,van⟩ := separate_base alg irr a az ⟨sub,no⟩
  obtain ⟨x,hx⟩ := base
  have e : (fun z => eval z p) =ᶠ[𝓝 x] 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with w hw
    obtain ⟨z,hz,rfl⟩ := hw
    exact van z hz
  have h := line_identity isOpen_univ convex_univ
    (differentiable_eval (g := id) differentiableOn_id p) (mem_univ x) e
  exact hp (MvPolynomial.funext fun z => (h (mem_univ z)).trans (map_zero _).symm)
end SmallHodge.Descent.Projection

-- ChowComponents
namespace SmallHodge.Chow
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter
open scoped ContDiff Topology
variable {n m k d j : ℕ}
variable {S D : Set (HSpace n)} {f g : Fn n} {z : Vec n}
variable {x y : HSpace n}

theorem pieces (h : HasCharts S d) (c : IsCompact S) : SmoothPieces S := by
  refine ⟨algebraic h c,?_⟩
  intro x hx
  obtain ⟨hs, hc, ho⟩ := connected_sep h c hx
  have sep : SeparatedIn (connectedComponentIn S x) S := ⟨hs, hc, ho⟩
  have ch := connected_charts h x
  exact ⟨d,_,Padding.ofCharts (algebraic ch (c.of_isClosed_subset sep.closed sep.sub))
    (isConnected_connectedComponentIn_iff.mpr hx) ch,sep,mem_connectedComponentIn hx⟩
end SmallHodge.Chow

-- DescentFibre
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
variable {A B C : Obj}
open MvPolynomial
variable (f : Arrow A B)

def eqPoint (l : Slots A B) (y : HomVec B.n) (i j : Fin (B.n+1)) : ConePoly A.n :=
  MvPolynomial.C (y j) * X (l i) - MvPolynomial.C (y i) * X (l j)

lemma eqPoint_hom (l : Slots A B) (y : HomVec B.n) (i j) :
    (eqPoint (A := A) (B := B) l y i j).IsHomogeneous 1 :=
  ((isHomogeneous_X ℂ _).C_mul _).sub ((isHomogeneous_X ℂ _).C_mul _)

lemma eqPoint_iff (y : HomVec B.n) (hy : y ≠ 0) (z) (hz : z ∈ coneOf A.S) :
    f.f (projPt z) = projPt y ↔
    ∀ l ∈ f.rows, ∀ i j, eval z (eqPoint (A := A) (B := B) l y i j) = 0 := by
  simp only [eqPoint,map_sub,map_mul,eval_C,eval_X,sub_eq_zero]
  constructor
  · intro eq l hl i j
    by_cases a : z ∘ l = 0
    · rw [show z (l i) = 0 from congrFun a i,show z (l j) = 0 from congrFun a j,mul_zero,mul_zero]
    rw [mul_comm (y j),mul_comm (y i)]
    exact (diagonal a hy).mp ((f.rep z hz l hl a).trans eq) i j
  intro h
  obtain ⟨l,hl,a⟩ := f.cover z hz
  rw [← f.rep z hz l hl a]
  apply (diagonal a hy).mpr
  intro i j
  rw [mul_comm _ (y j),mul_comm _ (y i)]
  exact h l hl i j

def Arrow.fibre (y : B.Space) := {x ∈ A.S | f.f x = y}

theorem Arrow.fibre_alg (y : B.Space) (hy : y ∈ B.S) : ProjAlg A.n (f.fibre y) := by
  obtain ⟨v,nv,rfl⟩ := rep_of_mem B.alg hy
  obtain ⟨F,hF,vF⟩ := A.alg
  let G : Eqns A.n := {p | ∃ l ∈ f.rows, ∃ u w, p = eqPoint (A := A) (B := B) l v u w}
  refine ⟨F ∪ G,?_,?_⟩
  · rintro p (hp|⟨l,hl,u,w,rfl⟩)
    · exact hF p hp
    exact ⟨1,eqPoint_hom (A := A) (B := B) l v u w⟩
  intro x
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨z,hz,rfl,hf⟩ := (vF x).mp hx
    refine ⟨z,hz,rfl,?_⟩
    rintro p (hP|⟨l,hl,u,w,rfl⟩)
    · exact hf p hP
    exact (eqPoint_iff f v nv z ⟨hz,hx⟩).mp h l hl u w
  rintro ⟨z,hz,rfl,h⟩
  have hx := (vF _).mpr ⟨z,hz,rfl,fun p hp => h p (.inl hp)⟩
  refine ⟨hx,(eqPoint_iff f v nv z ⟨hz,hx⟩).mpr ?_⟩
  exact fun l hl u w => h _ (.inr ⟨l,hl,u,w,rfl⟩)

lemma Arrow.missed {y : B.Space} (hy : y ∈ B.S) {L : HyperplaneRow A.n}
    (miss : y ∉ f.f '' sectionOf A.S L) :
    SmallSupport A.n 0 (f.fibre y) := by
  refine ⟨f.fibre_alg y hy,fun _ => coefficients L,?_⟩
  intro z hz h
  exact ⟨0,fun he => miss ⟨_,(section_test (Y := A.S) ⟨hz,h.1⟩).mpr
    ((hyper_sum L z).symm.trans he),h.2⟩⟩
end SmallHodge.Descent

-- DescentSlice
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
open scoped ENNReal
variable {d : ℕ}
section
variable {Y : Set (HSpace n)} {C : Set (HSpace m)} {b : ℝ≥0∞}
theorem chart_bound_patch (p : FibrePatch Y C b) (sm : HasCharts C d) :
    ((2*d : ℕ) : ℝ≥0∞) ≤ dimH Y + b := by
  obtain ⟨F,W,op,⟨x,cx,wx⟩,diff,into,small⟩ := p
  obtain ⟨⟨U,V,g,h,hg,_,img,hc,ret,inj⟩,vx⟩ := sm _ cx
  let f (t : HChartSpace d) := projPt (g t)
  let R := U ∩ f ⁻¹' W
  have openR : IsOpen R := (lift_continuous hg).isOpen_inter_preimage hg.1 op
  have ne : R.Nonempty := by
    obtain ⟨u,hu,eq⟩ := (show x ∈ f '' U by rw [show f '' U = C ∩ V from img]; exact ⟨cx,vx⟩)
    exact ⟨u,hu,show f u ∈ W by rw [eq]; exact wx⟩
  have inW : MapsTo f R (C ∩ W) := fun u hu => ⟨(hg.2.2 u hu.1).2,hu.2⟩
  have df (u) (hu : u ∈ R) : ContDiffAt ℝ 1 (F ∘ f) u :=
    (diff _ (inW hu)).comp u (lift_c1 hg hu.1)
  have bounds (y) (hy : y ∈ Y) : dimH {u ∈ R | (F ∘ f) u = y} ≤ b := by
    let A := {u ∈ R | (F ∘ f) u = y}
    have sub : f '' A ⊆ C ∩ V := by
      rw [← show f '' U = C ∩ V from img]
      exact image_mono (fun _ h => h.1.1)
    have fib : f '' A ⊆ {x ∈ C ∩ W | F x = y} := by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨inW hu.1,hu.2⟩
    have low : dimH A ≤ dimH (f '' A) :=
      chart_dim_le f h rfl (hc.mono sub) (fun u hu => ret u hu.1.1)
        (fun u hu => (lift_c1 hg hu.1.1).differentiableAt one_ne_zero)
        (fun u hu => inj u hu.1.1)
    exact low.trans ((dimH_mono fib).trans (small y hy))
  have le := fibre_bound openR ne df (into.comp inW) bounds
  rw [finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin] at le
  exact le
end
variable {A B : Obj}

theorem Arrow.slicing (f : Arrow A B) (charts : HasCharts A.S d)
    (sy : SmallSupport B.n k B.S) (lt : k < d) (L : HyperplaneRow A.n) :
    f.f '' sectionOf A.S L = f.f '' A.S := by
  refine Subset.antisymm (image_mono fun _ h => h.1) ?_
  rintro _ ⟨x,hx,rfl⟩
  by_contra miss
  let W := f.f ⁻¹' (f.f '' sectionOf A.S L)ᶜ
  have op : IsOpen W := ((SmallNerve.isCompact_of_projAlg
    (section_alg A.alg L)).image f.f.continuous).isClosed.isOpen_compl.preimage f.f.continuous
  have patch : FibrePatch B.S A.S 0 := by
    refine ⟨f.f,W,op,⟨x,hx,miss⟩,fun z _ =>
      (f.reg.of_le (by simp)).contDiffAt,f.maps.mono_left inter_subset_left,?_⟩
    intro y hy
    by_cases h : y ∈ f.f '' sectionOf A.S L
    · have empty : {z ∈ A.S ∩ W | f.f z = y} = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro z ⟨⟨_,outside⟩,rfl⟩
        exact outside h
      rw [empty]
      simp
    have dim := dim_of_small (f.missed hy h)
    simp only [mul_zero,Nat.cast_zero] at dim
    have sub : {z ∈ A.S ∩ W | f.f z = y} ⊆ f.fibre y := fun _ hz => ⟨hz.1.1,hz.2⟩
    exact (dimH_mono sub).trans dim
  have bound := chart_bound_patch patch charts
  rw [add_zero] at bound
  have : 2*d ≤ 2*k := Nat.cast_le.mp (bound.trans (dim_of_small sy))
  omega
end SmallHodge.Descent

-- DescentLower
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
variable {A B C : Obj}

theorem Arrow.lower (f : Arrow A B) (h : ChartedProjective A.S n)
    (sy : SmallSupport B.n k B.S) :
    ∃ D ⊆ A.S, ∃ d ≤ k, ChartedProjective D d ∧ f.f '' D = f.f '' A.S := by
  induction n generalizing A with
  | zero => exact ⟨A.S,Subset.rfl,0,Nat.zero_le _,h,rfl⟩
  | succ n ih =>
    by_cases le : n+1 ≤ k
    · exact ⟨A.S,Subset.rfl,n+1,le,h,rfl⟩
    obtain ⟨L,_,cut,_,_⟩ := h.hyperplane
    have sub : sectionOf A.S L ⊆ A.S := fun _ hx => hx.1
    obtain ⟨D,inc,d,dk,chart,eq⟩ := ih (f.restrict cut.alg sub) cut
    exact ⟨D,inc.trans sub,d,dk,chart,eq.trans (f.slicing h.charts sy (lt_of_not_ge le) L)⟩
end SmallHodge.Descent
-- DescentWeak
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
variable {A B C : Obj}

def ComponentsAlgebraic : Prop :=
  ∀ (A : Obj) (d : ℕ), ChartedProjective A.S d → SmoothPieces A.S

def Dominates : Prop :=
  ∀ B : Obj, Irred B.S → ∃ (A : Obj) (d : ℕ) (p : Arrow A B),
    ChartedProjective A.S d ∧ p.f '' A.S = B.S

end SmallHodge.Descent
-- DominantAnalytic
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}

def AnalyticDominance : Prop :=
  ∀ B : Obj, Irred B.S → ∃ (m d : ℕ) (S : Set (HSpace m)) (f : HSpace m → B.Space),
    IsCompact S ∧ HolMap S d B f ∧ DenseIn B (f '' S)

theorem dominant_of_analytic (G : AnalyticDominance) : Dominates := by
  intro B irr
  obtain ⟨m,d,S,f,comp,h,dense⟩ := G B irr
  obtain ⟨A,p,ch,e⟩ := h.presentation comp
  have full := e.trans (h.surjective comp dense)
  have ne : A.S.Nonempty := (Set.image_nonempty.mp (full.symm ▸ irr.1 : (p.f '' A.S).Nonempty))
  exact ⟨A,d,p,⟨A.alg,ne,ch⟩,full⟩

end SmallHodge.Descent

-- ProjectionReduction
namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {p : ConePoly (k+1)}

def RootSource (p : ConePoly (k+1)) (hp : Standard p) : Prop :=
  ∃ (r d : ℕ) (S : Set (HSpace r)) (f : HSpace r → HSpace (k+1)),
    IsCompact S ∧ HolMap S d (rootObj p hp) f ∧ BaseOpen (tails k) (f '' S)

def HypersurfaceSources : Prop :=
  ∀ (k : ℕ) (p : ConePoly (k+1)) (hp : Standard p), RootSource p hp

theorem root_cover (hp : Standard p) (irr : Irred (locus p))
    (a : Avoids (locus p) (tails k)) (src : RootSource p hp) :
    Covered (rootObj p hp) := by
  obtain ⟨r,d,S,f,c,h,base⟩ := src
  exact ⟨r,d,S,f,c,h,open_full (alg_locus hp.2.1) irr a (h.algebraic c)
    h.maps.image_subset base⟩

theorem cover_of_sources (H : HypersurfaceSources) (B : Obj) (irr : Irred B.S) :
    Covered B := by
  obtain ⟨k,T,⟨I⟩,it,al,min,a⟩ := minimal_projection B.alg irr
  obtain ⟨p,monic,gen⟩ := principal_cone al it a min
  have ne : p ≠ 0 := fun e => monic.ne_zero (by rw [e,map_zero])
  have hp : Standard p := ⟨principal_prime (prime_vanish al it) gen ne,
    principal_homogeneous gen,monic⟩
  have eq := principal_locus al gen
  have e : imageObj B T I = rootObj p hp := by
    unfold imageObj rootObj
    congr 1
  apply lift_cover I irr
  rw [e]
  exact root_cover hp (eq ▸ it) (eq ▸ a) (H _ p hp)

theorem dominance (H : HypersurfaceSources) : AnalyticDominance := by
  intro B irr
  obtain ⟨r,d,S,f,c,h,e⟩ := cover_of_sources H B irr
  exact ⟨r,d,S,f,c,h,fun _ _ sub => e ▸ sub⟩

end SmallHodge.Descent.Projection

-- BranchEtale
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {R : HSpace n → Set (HSpace m)}

structure Model (A B : Obj) (d : ℕ) (R : A.Space → Set B.Space) where
  source : Obj
  base : Arrow source A
  value : Arrow source B
  localIso : LocalIso source.S A.S d base.f
  member : ∀ p ∈ source.S, value.f p ∈ R (base.f p)
  full : ∀ y ∈ A.S, ∀ q ∈ R y, ∃ p ∈ source.S, base.f p = y ∧ value.f p = q
end SmallHodge.Branch

-- BranchModel
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {A B : Obj} {R : A.Space → Set B.Space}

theorem model (atlas : Atlas A.S d R) (sub : ∀ x ∈ A.S, R x ⊆ B.S) :
    Nonempty (Model A B d R) := by
  obtain ⟨w⟩ := windows atlas A.compact
  let M := ambient (size A.n d w.level B.n)
  let a := slotPair B.n M.n
  let e := slotPair A.n (both B M).n
  let S := graph A.S d R w.level a e
  have iso := etale w a e
  have alg : ProjAlg (both A (both B M)).n S :=
    SmallHodge.Chow.algebraic iso.charts (compact_graph w.level a e w)
  have inc : S ⊆ (both A (both B M)).S := by
    rintro p ⟨C,i,u,hu,rfl⟩
    have b := (C.P.lift.2.2 _ hu).2
    have h := sub _ b (C.member i hu)
    have t : projPt (C.branch w.level i u) ∈ M.S :=
      ⟨_,C.ne w.level i _ hu,rfl⟩
    exact ⟨(projPt (C.P.g u),kron a (projPt (C.h i u),projPt (C.branch w.level i u))),
      ⟨b,⟨(projPt (C.h i u),projPt (C.branch w.level i u)),⟨h,t⟩,rfl⟩⟩,
      (point_proj w.level a e C i u).symm⟩
  exact ⟨⟨⟨_,S,alg⟩,(fst A (both B M)).restrict alg inc,
    ((fst B M).comp (snd A (both B M))).restrict alg inc,iso,
    fun _ hp => (belongs w.level a e hp).2,fun _ hy _ hq => realize w.level a e atlas hy hq⟩⟩

theorem arrow_hol (f : Arrow A B) (ch : HasCharts A.S d) : HolMap A.S d B f.f := by
  intro p hp
  obtain ⟨P,mem⟩ := ch p hp
  obtain ⟨hu,eu⟩ := P.coordinate ⟨hp,mem⟩
  obtain ⟨V,h,hol,hv,ev⟩ := f.hol P.lift hu
  obtain ⟨W,inc,op,hw⟩ := mem_nhds_iff.mp
    (inter_mem (P.lift.1.mem_nhds hu) (inter_mem (hol.1.mem_nhds hv) ev))
  obtain ⟨Q,qw,qg⟩ := SmallHodge.Descent.Projection.narrow P op
    (fun _ z => (inc z).1) Subset.rfl (fun _ z => (P.lift.2.2 _ (inc z).1).2)
  have v : Q.U ⊆ V := fun _ z => (inc (qw ▸ z)).2.1
  refine ⟨⟨Q,h,⟨Q.lift.1,hol.2.1.mono v,fun _ z => hol.2.2 _ (v z)⟩,?_⟩,?_⟩
  · intro u z
    rw [qg]
    exact (inc (qw ▸ z)).2.2
  · exact (Q.image.subset (show p ∈ (fun t => projPt (Q.g t)) '' Q.U from
      ⟨_,qw.symm ▸ hw,by rw [qg]; exact eu⟩)).2
end SmallHodge.Branch

-- BranchSplit
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

def Lists (p : ConePoly (k+1)) (U : Set (HChartSpace d)) (g : HChartSpace d → HomVec k) :=
  ∃ (c : ℕ) (h : Fin c → HChartSpace d → ℂ), (∀ i, DifferentiableOn ℂ (h i) U) ∧
    ∀ u ∈ U, ∀ t, eval (front t (g u)) p = 0 ↔ ∃ i, h i u = t

def LocalLists (A : Obj) (d : ℕ) (p : ConePoly (k+1)) (f : A.Space → HSpace k) :=
  ∀ y ∈ A.S, ∃ (P : LiftChart A.S d) (g : HChartSpace d → HomVec k), y ∈ P.V ∧
    DifferentiableOn ℂ g P.U ∧ nonzero g P.U ∧
    (∀ u ∈ P.U, projPt (g u) = f (projPt (P.g u))) ∧ Lists p P.U g

def SplitBases : Prop :=
  ∀ (k : ℕ) (p : ConePoly (k+1)), Standard p →
    ∃ (A : Obj) (f : A.Space → HSpace k), (ambient k).S ⊆ f '' A.S ∧ LocalLists A k p f

lemma front_diff {h : HChartSpace d → ℂ} {g : HChartSpace d → HomVec k}
    (dh : DifferentiableOn ℂ h U) (dg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fun u => front (h u) (g u)) U := by
  apply differentiableOn_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa only [front,Fin.cons_zero] using dh
  | succ j => simpa only [front,Fin.cons_succ] using differentiableOn_pi.mp dg j

lemma root_atlas (hp : Standard p) {f : A.Space → HSpace k}
    (a : LocalLists A d p f) : Atlas A.S d (rootsOver p ∘ f) := by
  intro y hy
  obtain ⟨P,g,mem,dg,ng,eg,c,h,dh,roots⟩ := a y hy
  refine ⟨⟨P,c,fun i u => front (h i u) (g u),fun i => front_diff (dh i) dg,
    fun i u hu => front_ne _ (ng u hu),?_⟩,mem⟩
  intro u hu
  rw [Function.comp_apply,← eg u hu]
  ext q
  rw [roots_fixed hp (ng u hu)]
  constructor
  · rintro ⟨t,ht,eq⟩
    obtain ⟨i,rfl⟩ := (roots _ hu t).mp ht
    exact ⟨i,eq⟩
  rintro ⟨i,rfl⟩
  exact ⟨h i u,(roots _ hu _).mpr ⟨i,rfl⟩,rfl⟩

lemma base_of_cover (Z : Set (HSpace (k+1)))
    (h : ∀ z : HomVec k, z ≠ 0 → ∃ t, projPt (front t z) ∈ Z) :
    BaseOpen (tails k) Z := by
  have sub : ({0} : Set (HomVec k))ᶜ ⊆ rows (tails k) '' coneOf Z := by
    intro z hz
    obtain ⟨t,ht⟩ := h z hz
    exact ⟨_,⟨front_ne _ hz,ht⟩,front_tails t z⟩
  exact ⟨1,interior_maximal sub isClosed_singleton.isOpen_compl (show (1 : HomVec k) ≠ 0 from one_ne_zero)⟩
end SmallHodge.Branch

-- BranchReduction
namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

theorem source (hp : Standard p) {f : A.Space → HSpace k}
    (surj : (ambient k).S ⊆ f '' A.S) (a : LocalLists A d p f) :
    RootSource p hp := by
  obtain ⟨M⟩ := model (B := rootObj p hp) (root_atlas hp a)
    (fun y _ => root_subset p (f y))
  refine ⟨M.source.n,d,M.source.S,M.value.f,M.source.compact,
    arrow_hol M.value M.localIso.charts,base_of_cover _ ?_⟩
  intro z nz
  obtain ⟨t,ht⟩ := front_root hp z
  obtain ⟨y,hy,ey⟩ := surj (show projPt z ∈ (ambient k).S from ⟨z,nz,rfl⟩)
  have mem : projPt (front t z) ∈ rootsOver p (f y) := ⟨z,t,nz,ey.symm,ht,rfl⟩
  obtain ⟨q,hq,_,eq⟩ := M.full y hy _ mem
  exact ⟨t,q,hq,eq⟩

theorem sources (h : SplitBases) : HypersurfaceSources := by
  intro k p hp
  obtain ⟨A,f,s,l⟩ := h k p hp
  exact source hp s l

end SmallHodge.Branch

-- AJPowerBase
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {I : Finset (Fin d)} {ρ : ℝ} {e : ℕ} {u v : HChartSpace d}
variable {g : HChartSpace d → HomVec k}

theorem Powered.lists (hp : Good p) {f : A.Space → HSpace k}
    (a : Powered A (discriminant p) p.totalDegree.factorial f) :
    LocalLists A k p f := by
  intro y hy
  obtain ⟨P,I,g,zero,eq,ev,ag⟩ := a y hy
  obtain ⟨ρ,b,nz⟩ := patch_of_germ hp ev
  obtain ⟨V,op,hv,inc,h,dh,roots⟩ := b.factor
  obtain ⟨W,hit,ow,hw⟩ := _root_.mem_nhds_iff.mp (inter_mem (P.lift.1.mem_nhds zero)
    (inter_mem (op.mem_nhds hv) ag))
  obtain ⟨Q,qw,qg⟩ := narrow P ow (fun _ z => (hit z).1) Subset.rfl
    (fun _ z => (P.lift.2.2 _ (hit z).1).2)
  have sub : Q.U ⊆ V := fun _ z => (hit (qw ▸ z)).2.1
  have into : MapsTo (coverPow I p.totalDegree.factorial) Q.U (ball 0 ρ) :=
    (coverPow_small I (Nat.factorial_pos _) b.pos b.small).mono_left (sub.trans inc)
  refine ⟨Q,g ∘ coverPow I p.totalDegree.factorial,?_,
    b.diff.comp (coverPow_diff I _).differentiableOn into,fun u hu => nz _ (into hu),?_,
    p.totalDegree,h,fun i => (dh i).mono sub,?_⟩
  · exact (Q.image.subset (show y ∈ (fun u => projPt (Q.g u)) '' Q.U from
      ⟨0,qw.symm ▸ hw,by rw [qg]; exact eq⟩)).2
  · intro u hu
    rw [qg]
    exact (hit (qw ▸ hu)).2.2
  intro u hu t
  exact roots_of_product (f := fun t => equation p ((g ∘ coverPow I p.totalDegree.factorial) u,t))
    (h := fun i => h i u) (roots u (sub hu)) t
end SmallHodge.Splitting

-- AJReduction
namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

theorem power_split (H : PowerBases) : SplitBases := by
  intro k p hp
  have gp := good hp
  obtain ⟨A,f,s,a⟩ := H k (discriminant p) gp.2.2 ⟨_,gp.discriminant_hom⟩
    p.totalDegree.factorial (Nat.factorial_pos _)
  exact ⟨A,f,s,a.lists gp⟩

end SmallHodge.Splitting
end

noncomputable section
namespace Exceptional
open Set Filter Metric Module Submodule
open scoped Topology ENNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {U : Set E} {f : E → ℂ}

lemma small_disk (op : IsOpen U) (hx : x ∈ U) (df : DifferentiableOn ℂ f U)
    (fx : f x = 0) (nz : ∃ᶠ y in 𝓝 x, f y ≠ 0) :
    ∃ v : E, v ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧
      (∀ z ∈ closedBall (0 : ℂ) r, x + z • v ∈ U) ∧
      ∀ z ∈ sphere (0 : ℂ) r, f (x + z • v) ≠ 0 := by
  obtain ⟨δ,hδ,b⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  obtain ⟨y,hy,ny⟩ := (nz.and_eventually (ball_mem_nhds x (half_pos hδ))).exists
  have e : y ≠ x := fun h => hy (h.symm ▸ fx)
  let v := y - x
  have into : MapsTo (fun z : ℂ => x + z • v) (ball 0 2) U := by
    intro z hz
    apply b
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
    rw [mem_ball,dist_zero_right] at hz
    have a : ‖v‖ < δ/2 := by simpa [v,mem_ball,dist_eq_norm] using ny
    nlinarith [norm_nonneg v]
  have h : AnalyticOnNhd ℂ (fun z : ℂ => f (x + z • v)) (ball 0 2) :=
    (df.comp (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => x + z • v) (ball 0 2)) into).analyticOnNhd isOpen_ball
  have z0 : (0 : ℂ) ∈ ball 0 2 := mem_ball_self (by norm_num)
  have ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (x + z • v) ≠ 0 := by
    by_contra bad
    have z1 : (1 : ℂ) ∈ ball 0 2 := by simp
    have he := h.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 2).isPreconnected z0 bad z1
    exact hy (by simpa [v] using he)
  obtain ⟨r,hr,rsub⟩ := Metric.mem_nhdsWithin_iff.mp ne
  refine ⟨v,sub_ne_zero.mpr e,min 1 (r/2),by positivity,fun z hz => into ?_,fun z hz => rsub ?_⟩
  · rw [mem_ball]
    exact lt_of_le_of_lt (mem_closedBall.mp hz) (by grind)
  · rw [mem_sphere] at hz
    exact ⟨mem_ball.mpr (by linarith [min_le_right (1:ℝ) (r/2)]),by
      intro h
      have : z = 0 := h
      simp [this] at hz
      linarith [show (0:ℝ) < min 1 (r/2) by positivity]⟩

lemma uniform_tube {K : Set ℂ} (hK : IsCompact K) {P : E → ℂ → Prop}
    (h : ∀ z ∈ K, ∀ᶠ w : E × ℂ in 𝓝 (x,z), P w.1 w.2) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ K, P y z := by
  obtain ⟨A,B,oa,_,ax,b,ab⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    hK (isOpen_interior (s := {w : E × ℂ | P w.1 w.2})) (by
      rintro ⟨u,z⟩ ⟨rfl : u = x,hz⟩
      exact mem_interior_iff_mem_nhds.mpr (h z hz))
  filter_upwards [oa.mem_nhds (ax (mem_singleton x))] with y hy
  exact fun z hz => @interior_subset (E × ℂ) _ {w | P w.1 w.2} (y,z) (ab (show (y,z) ∈ A ×ˢ B from ⟨hy,b hz⟩))

lemma translated_zero (op : IsOpen U) (hx : x ∈ U) (df : DifferentiableOn ℂ f U)
    (fx : f x = 0) (nz : ∃ᶠ y in 𝓝 x, f y ≠ 0) :
    ∃ v : E, v ≠ 0 ∧ ∀ᶠ y in 𝓝 x, ∃ z : ℂ, y + z • v ∈ U ∧ f (y + z • v) = 0 := by
  obtain ⟨v,hv,r,hr,inc,ne⟩ := small_disk op hx df fx nz
  let g := fun w : E × ℂ => w.1 + w.2 • v
  have cg : Continuous g := by unfold g; fun_prop
  have inside : ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall (0 : ℂ) r, y + z • v ∈ U := by
    apply uniform_tube (isCompact_closedBall _ _)
    exact fun z hz => cg.continuousAt.eventually (op.eventually_mem (inc z hz))
  have bigger : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere (0 : ℂ) r, ‖f y‖ < ‖f (y + z • v)‖ := by
    apply uniform_tube (isCompact_sphere _ _)
    intro z hz
    have l := (df.continuousOn.continuousAt (op.mem_nhds hx)).comp
      (continuous_fst.continuousAt (x := (x,z)))
    have hgz : g (x,z) ∈ U := inc z (sphere_subset_closedBall hz)
    have h := (df.continuousOn.continuousAt (op.mem_nhds hgz)).comp
      (cg.continuousAt (x := (x,z)))
    exact l.norm.eventually_lt h.norm (by
      change ‖f x‖ < ‖f (x + z • v)‖
      rw [fx,norm_zero]; exact norm_pos_iff.mpr (ne z hz))
  refine ⟨v,hv,?_⟩
  filter_upwards [inside,bigger] with y hy hb
  by_contra! no
  let p := fun z : ℂ => y + z • v
  have hd : DifferentiableOn ℂ (fun z => (f (p z))⁻¹) (closedBall 0 r) :=
    (df.comp (by unfold p; fun_prop : DifferentiableOn ℂ p (closedBall 0 r))
      (show MapsTo p (closedBall 0 r) U from fun z hz => hy z hz)).inv
        (fun z hz => no z (hy z hz))
  have dc : DiffContOnCl ℂ (fun z => (f (p z))⁻¹) (ball 0 r) :=
    ⟨hd.mono ball_subset_closedBall,hd.continuousOn.mono closure_ball_subset_closedBall⟩
  obtain ⟨z,hz,b⟩ := Complex.exists_mem_frontier_isMaxOn_norm (isBounded_ball (x := (0 : ℂ)) (r := r))
    ⟨0,mem_ball_self hr⟩ dc
  have low := b (show (0 : ℂ) ∈ closure (ball 0 r) from subset_closure (mem_ball_self hr))
  have high := hb z (frontier_ball_subset_sphere hz)
  have yn : f y ≠ 0 := by simpa using no 0 (hy 0 (mem_closedBall_self hr.le))
  exact (not_le.mpr (one_div_lt_one_div_of_lt (norm_pos_iff.mpr yn) high))
    (by simpa [Function.comp_def,p,one_div] using low)

theorem thick_zero (op : IsOpen U) (hx : x ∈ U) (df : DifferentiableOn ℂ f U)
    (fx : f x = 0) (hd : 1 ≤ finrank ℂ E) :
    ((2*(finrank ℂ E - 1) : ℕ) : ℝ≥0∞) ≤ dimH {y ∈ U | f y = 0} := by
  by_cases nz : ∃ᶠ y in 𝓝 x, f y ≠ 0
  · obtain ⟨v,hv,near⟩ := translated_zero op hx df fx nz
    let S := ℂ ∙ v
    have hS : finrank ℂ (E ⧸ S) = finrank ℂ E - 1 := by
      have eq := S.finrank_quotient_add_finrank
      rw [show finrank ℂ S = 1 from finrank_span_singleton hv] at eq
      omega
    have mem : S.mkQ '' {y ∈ U | f y = 0} ∈ 𝓝 (S.mkQ x) := by
      apply mem_of_superset (S.isOpenMap_mkQ.image_mem_nhds near)
      rintro _ ⟨y,⟨z,hy,eq⟩,rfl⟩
      refine ⟨_,⟨hy,eq⟩,(Submodule.Quotient.eq S).mpr ?_⟩
      rw [add_sub_cancel_left]
      exact mem_span_singleton.mpr ⟨z,rfl⟩
    haveI : IsClosed (S : Set E) := S.closed_of_finiteDimensional
    have le := S.mkQL.lipschitz.dimH_image_le {y ∈ U | f y = 0}
    change dimH (S.mkQ '' _) ≤ _ at le
    rwa [Real.dimH_of_mem_nhds mem,finrank_real_of_complex,hS] at le
  · have eq : ∀ᶠ y in 𝓝 x, f y = 0 := by
      by_contra bad
      apply nz
      exact fun h => bad (by simpa using h)
    rw [Real.dimH_of_mem_nhds (show {y ∈ U | f y = 0} ∈ 𝓝 x from
      inter_mem (op.mem_nhds hx) eq),finrank_real_of_complex]
    exact Nat.cast_le.mpr (by omega)
end Exceptional
end

noncomputable section
namespace Exceptional
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter MvPolynomial
open scoped Topology ENNReal
variable {n d r : ℕ} {X Z : Set (HSpace n)}

theorem escape (sm : SmoothProj n d X) (hd : 2 ≤ d)
    (hz : SmallSupport n (d-2) Z) {x} (hx : x ∈ X)
    {B : Set (HSpace n)} (op : IsOpen B) (xb : x ∈ B)
    (q : MvPolynomial (Fin (n+1)) ℂ)
    (zero : ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = x → eval z q = 0) :
    ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z ∈ X ∧ projPt z ∈ B ∧
      projPt z ∉ Z ∧ eval z q = 0 := by
  obtain ⟨U,V,g,h,hg,_,vx,img,hc,ret,inj⟩ := sm.2.2 x hx
  let f := fun t => projPt (g t)
  obtain ⟨u,hu,eu⟩ := (show x ∈ f '' U by unfold f; rw [img]; exact ⟨hx,vx⟩)
  have diff (v) (hv : v ∈ U) : DifferentiableAt ℝ f v :=
    ((proj_smooth (hg.2.2 v hv).1).differentiableAt one_ne_zero).comp v
      ((hg.2.1.differentiableAt (hg.1.mem_nhds hv)).restrictScalars ℝ)
  let W := U ∩ f ⁻¹' B
  have wo : IsOpen W := (show ContinuousOn f U from
    fun t ht => (diff t ht).continuousAt.continuousWithinAt).isOpen_inter_preimage hg.1 op
  have wu : u ∈ W := ⟨hu,show f u ∈ B by rwa [eu]⟩
  let T := {v ∈ W | eval (g v) q = 0}
  have le : ((2*(d-1) : ℕ) : ℝ≥0∞) ≤ dimH T := by
    have a := thick_zero wo wu ((differentiable_eval hg.2.1 q).mono
      (show W ⊆ U from inter_subset_left)) (zero _ (hg.2.2 u hu).1 eu)
      (by simp [HChartSpace]; omega)
    simpa only [HChartSpace,Module.finrank_pi,Fintype.card_fin] using a
  have sub : T ⊆ U := fun _ a => a.1.1
  have inc : f '' T ⊆ X ∩ V := img ▸ image_mono sub
  have l : dimH T ≤ dimH (f '' T) :=
    chart_dim_le f h rfl (hc.mono inc) (fun t ht => ret t (sub ht))
      (fun t ht => diff t (sub ht)) (fun t ht => inj t (sub ht))
  by_contra! no
  have into : f '' T ⊆ Z := by
    rintro _ ⟨t,ht,rfl⟩
    exact by_contra fun nz => no (g t) (hg.2.2 t (sub ht)).1 (hg.2.2 t (sub ht)).2 ht.1.2 nz ht.2
  have bad : 2*(d-1) ≤ 2*(d-2) :=
    Nat.cast_le.mp (le.trans (l.trans ((dimH_mono into).trans (dim_of_small hz))))
  omega

theorem avoid_finite {P : Set (HSpace r)} (fin : P.Finite) :
    ∃ L : Fin (r+1) → ℂ, ∀ z ∈ coneOf P, eval z (linearRow L) ≠ 0 := by
  obtain ⟨L,hl⟩ := avoid_of_dim (r := 1) (Y := P) (by rw [fin.countable.dimH_zero]; norm_num)
  refine ⟨L 0,fun z hz => ?_⟩
  obtain ⟨j,hj⟩ := hl z hz
  rw [Subsingleton.elim j (0 : Fin 1)] at hj
  rwa [eval_linearRow]

end Exceptional
end

noncomputable section
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter Padding
open scoped ContDiff Topology Matrix
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial SmallHodge.Splitting
variable {A X : Obj} {Z : Set X.Space} {d r : ℕ}

theorem choose_base (sm : SmoothProj X.n d X.S) (hd : 2 ≤ d)
    (hz : SmallSupport X.n (d-2) Z) (zx : Z ⊆ X.S) :
    ∃ r t : ℕ, ∃ F : Fin (r+1) → ConePoly X.n,
    (∀ i, (F i).IsHomogeneous t) ∧
    (∀ z ∈ coneOf X.S, projPt z ∈ Z ↔ ∀ i, eval z (F i) = 0) := by
  obtain ⟨m,c,F,_,hom,h⟩ := Normal.degree_equations hz.1 (show 0 < 1 by decide)
  have eq : ∀ z ∈ coneOf X.S, projPt z ∈ Z ↔ ∀ i, eval z (F i) = 0 := by
    rintro z ⟨hn,hx⟩
    constructor
    · exact fun hy i => vanish_iff.mp (h.1 (mem_range_self i)).1 z ⟨hn,hy⟩
    · intro test
      apply h.2.1 z hn
      rintro _ ⟨i,rfl⟩
      exact test i
  cases c with
  | zero =>
    have e : Z = X.S := by
      apply Subset.antisymm zx
      intro y hy
      obtain ⟨z,nz,rfl⟩ := rep_of_mem sm.1 hy
      exact (eq z ⟨nz,hy⟩).mpr fun i => Fin.elim0 i
    rw [e] at hz
    have := (smooth_small_iff sm).mp hz
    omega
  | succ r => exact ⟨r,_,F,hom,eq⟩

theorem exceptional_fibre (f : Arrow A X) (p : Arrow A (Branch.ambient r))
    (sm : SmoothProj X.n d X.S) (hd : 2 ≤ d) (hz : SmallSupport X.n (d-2) Z)
    (onto : f.f '' A.S = X.S)
    (F : Fin (r+1) → ConePoly X.n)
    (zero : ∀ z ∈ coneOf X.S, projPt z ∈ Z ↔ ∀ i, eval z (F i) = 0)
    (co : ∀ a ∈ A.S, ∀ z : HomVec X.n, z ≠ 0 → projPt z = f.f a → f.f a ∉ Z →
      projPt (fun i => eval z (F i)) = p.f a)
    {x} (hx : x ∈ X.S) (xz : x ∈ Z) : (f.fibre x).Infinite := by
  intro fin
  obtain ⟨L,avoid⟩ := Exceptional.avoid_finite (fin.image p.f)
  let T := cutSet (Branch.ambient r).S (linearRow L)
  have lt : (linearRow L).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun i _ => (isHomogeneous_X ℂ i).C_mul _
  have ct : IsClosed T :=
    (SmallNerve.isCompact_of_projAlg (cutSet_alg (Branch.ambient r).alg lt)).isClosed
  let B := f.f '' (A.S ∩ p.f ⁻¹' T)
  have cb : IsClosed B :=
    ((A.compact.inter_right (ct.preimage p.f.continuous)).image f.f.continuous).isClosed
  have xb : x ∈ Bᶜ := by
    rintro ⟨a,⟨ha,_,z,nz,ez,hz⟩,ea⟩
    exact avoid z ⟨nz,a,⟨ha,ea⟩,ez.symm⟩ hz
  let Q := ∑ i, MvPolynomial.C (L i) * F i
  have ev (z : HomVec X.n) : eval z Q = eval (fun i => eval z (F i)) (linearRow L) := by
    simp [Q,linearRow] <;> rfl
  have zq : ∀ z : HomVec X.n, z ≠ 0 → projPt z = x → eval z Q = 0 := by
    rintro z nz rfl
    have van := (zero z ⟨nz,hx⟩).mp xz
    simp [Q]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (van i)
  obtain ⟨z,nz,inX,out,off,w⟩ := Exceptional.escape sm hd hz hx cb.isOpen_compl xb Q zq
  obtain ⟨a,ha,e⟩ := (show projPt z ∈ f.f '' A.S from onto.symm ▸ inX)
  have ne : (fun i => eval z (F i)) ≠ 0 :=
    fun he => off ((zero z ⟨nz,inX⟩).mpr fun i => congrFun he i)
  exact out ⟨a,⟨ha,p.maps ha,_,ne,co a ha z nz e.symm (e.symm ▸ off),(ev z).symm.trans w⟩,e⟩

end SmallHodge.Descent
end

noncomputable section
namespace PrescribedSection
section
-- Multivariable Cauchy argument from proofs/wp-hodge-conjecture.R1.H3.R2.H2.R1.H1.lean (@drdedge).
namespace JetHol
open Filter MeasureTheory Set Topology
lemma circleIntegral_dslope_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → F} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    deriv f 0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (f (Complex.exp (θ * Complex.I)) - f 0) := by
  have hcb : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hR
  have h0_mem_R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [show (0 : ℝ) < R by linarith]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hc_dslope : ContinuousOn (dslope f 0) (Metric.closedBall 0 1) := by
    rw [continuousOn_dslope (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)]
    exact ⟨hf.continuousOn.mono hcb, hf.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem_R)⟩
  have hd_dslope : ∀ x ∈ Metric.ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℂ (dslope f 0) x := by
    intro x hx
    exact (differentiableAt_dslope_of_ne hx.2).mpr
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb (Metric.ball_subset_closedBall hx.1))))
  have hcif := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (Set.countable_singleton (0 : ℂ)) h0_mem hc_dslope hd_dslope
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv : deriv f 0 = dslope f 0 0 := (dslope_same f 0).symm
  rw [hderiv]
  calc
    dslope f 0 0
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ((2 * Real.pi * Complex.I : ℂ) • dslope f 0 0) := by
          rw [inv_smul_smul₀ hpi]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C((0 : ℂ), 1), (z - 0)⁻¹ • dslope f 0 z := by
          rw [hcif]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (f (Complex.exp (θ * Complex.I)) - f 0) := by
          congr 1
          simp only [circleIntegral, circleMap, zero_add, Complex.ofReal_one, one_mul, sub_zero,
            deriv_circleMap]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hexp : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
          rw [dslope_of_ne _ hexp, slope_def_module, sub_zero, smul_smul, smul_smul]
          congr 1
          rw [Complex.exp_neg]
          field_simp [hexp]

lemma differentiableOn_complex_fderiv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fderiv ℂ g) U := by
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := ρ / 4
  have hr : 0 < r := by positivity
  have h3r : Metric.closedBall x₀ (3 * r) ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    have : dist z x₀ ≤ 3 * r := hz
    linarith [show 3 * r < ρ by dsimp [r]; linarith]
  have hcomp : IsCompact (Metric.closedBall x₀ (3 * r)) := isCompact_closedBall x₀ (3 * r)
  have hg_cont : ContinuousOn g (Metric.closedBall x₀ (3 * r)) := hg.continuousOn.mono h3r
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let B : ℝ := max M 0
  have hB : ∀ z ∈ Metric.closedBall x₀ (3 * r), ‖g z‖ ≤ B := fun z hz =>
    (hM z hz).trans (le_max_left M 0)
  have hformula : ∀ y ∈ Metric.closedBall x₀ (2 * r), ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      fderiv ℂ g y v =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • v) - g y) := by
    intro y hy v hv
    let φ : ℂ → Fin d → ℂ := fun w => y + w • v
    have hφ_maps : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2), φ w ∈ U := by
      intro w hw
      apply h3r
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hw' : ‖w‖ < 3 / 2 := by simpa using hw
      have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
      calc ‖y + w • v - x₀‖ = ‖(y - x₀) + w • v‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖w • v‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ 2 * r + (3 / 2) * (r / 2) := by gcongr
        _ ≤ 3 * r := by linarith
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const y).add (differentiable_id.smul_const v)
    have hcomp_diff : DifferentiableOn ℂ (g ∘ φ) (Metric.ball 0 (3 / 2)) :=
      hg.comp hφ_diff.differentiableOn hφ_maps
    have h0U : y ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hderiv_eq : deriv (g ∘ φ) 0 = fderiv ℂ g y v := by
      have hg_at : HasFDerivAt g (fderiv ℂ g y) (φ 0) := by
        simpa [φ] using (hg.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
      have hφ_at : HasDerivAt φ v 0 := by
        simpa [φ] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
      exact (hg_at.comp_hasDerivAt 0 hφ_at).deriv
    rw [← hderiv_eq]
    simpa [φ] using circleIntegral_dslope_deriv (show (1 : ℝ) < 3 / 2 by norm_num) hcomp_diff
  have hfderiv_bound : ∀ y ∈ Metric.closedBall x₀ (2 * r),
      ‖fderiv ℂ g y‖ ≤ (4 * B) / r := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    let w : Fin d → ℂ := (c : ℂ) • v
    have hwn : ‖w‖ ≤ r / 2 := by
      simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, c]
      rw [div_mul_cancel₀ _ hvn.ne']
    have hfw := hformula y hy w hwn
    have hnorm_fw : ‖fderiv ℂ g y w‖ ≤ 2 * B := by
      rw [hfw, norm_smul, norm_inv]
      have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [hpi_norm]
      have hint_le : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖ ≤
          (2 * B) * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
        have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
          rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [he1, one_mul]
        have hy3 : y ∈ Metric.closedBall x₀ (3 * r) :=
          Metric.closedBall_subset_closedBall (by linarith) hy
        have hyw3 : y + Complex.exp (θ * Complex.I) • w ∈ Metric.closedBall x₀ (3 * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
          have he2 : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          calc ‖y + Complex.exp (θ * Complex.I) • w - x₀‖
              = ‖(y - x₀) + Complex.exp (θ * Complex.I) • w‖ := by congr 1; abel
            _ ≤ ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I) • w‖ := norm_add_le _ _
            _ = ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖w‖ := by rw [norm_smul]
            _ ≤ 2 * r + 1 * (r / 2) := by rw [he2]; gcongr
            _ ≤ 3 * r := by linarith
        calc ‖g (y + Complex.exp (θ * Complex.I) • w) - g y‖
            ≤ ‖g (y + Complex.exp (θ * Complex.I) • w)‖ + ‖g y‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hB _ hyw3) (hB _ hy3)
          _ = 2 * B := by ring
      have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
        rw [sub_zero, abs_of_pos (by positivity)]
      rw [habs] at hint_le
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * B * (2 * Real.pi)) := by gcongr
        _ = 2 * B := by field_simp [Real.pi_ne_zero]
    have hscale : ‖fderiv ℂ g y w‖ = c * ‖fderiv ℂ g y v‖ := by
      rw [show fderiv ℂ g y w = (c : ℂ) • fderiv ℂ g y v from map_smul _ _ _,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [hscale] at hnorm_fw
    have : ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := (le_div_iff₀' hc).mpr hnorm_fw
    calc ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := this
      _ = 4 * B / r * ‖v‖ := by dsimp [c]; field_simp [hr.ne', hvn.ne']; ring
  have hdiff_v : ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v hv
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    let K : (Fin d → ℂ) → ℝ → F := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (g (x + Complex.exp (θ * Complex.I) • v) - g x)
    let K' : (Fin d → ℂ) → ℝ → ((Fin d → ℂ) →L[ℂ] F) := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x)
    have hmem_cb : ∀ x ∈ Metric.ball x₀ r, ∀ θ : ℝ,
        x + Complex.exp (θ * Complex.I) • v ∈ Metric.closedBall x₀ (2 * r) := by
      intro x hx θ
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx' : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have he : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      calc ‖x + Complex.exp (θ * Complex.I) • v - x₀‖
          = ‖(x - x₀) + Complex.exp (θ * Complex.I) • v‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I) • v‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ r + 1 * (r / 2) := by rw [he]; linarith
        _ ≤ 2 * r := by linarith
    have hK_diff : ∀ θ : ℝ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (K · θ) (K' x θ) x := by
      intro θ x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      have hx_U : x ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hx_cb)
      have hxv_U : x + Complex.exp (θ * Complex.I) • v ∈ U :=
        h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      have hd1 : HasFDerivAt (fun y => g (y + Complex.exp (θ * Complex.I) • v))
          (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)) x := by
        have h1 : HasFDerivAt g (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v))
            (x + Complex.exp (θ * Complex.I) • v) :=
          (hg.differentiableAt (hU.mem_nhds hxv_U)).hasFDerivAt
        have h2 : HasFDerivAt (fun y : Fin d → ℂ => y + Complex.exp (θ * Complex.I) • v)
            (ContinuousLinearMap.id ℂ (Fin d → ℂ)) x :=
          (hasFDerivAt_id (𝕜 := ℂ) x).add_const (Complex.exp (θ * Complex.I) • v)
        simpa [Function.comp_def] using h1.comp x h2
      have hd2 : HasFDerivAt g (fderiv ℂ g x) x :=
        (hg.differentiableAt (hU.mem_nhds hx_U)).hasFDerivAt
      exact (hd1.sub hd2).const_smul (Complex.exp (-(θ * Complex.I)) * Complex.I)
    have hK_cont : ∀ x ∈ Metric.ball x₀ r, Continuous (K x) := by
      intro x hx
      have hc1 : Continuous (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) := by
        fun_prop
      have hc2 : Continuous (fun θ : ℝ => g (x + Complex.exp (θ * Complex.I) • v)) := by
        refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
        exact h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      exact hc1.smul (hc2.sub continuous_const)
    have hK'_meas : AEStronglyMeasurable (K' x₀) μ := by
      have hpoint : ∀ w : Fin d → ℂ, StronglyMeasurable
          (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) := by
        intro w
        obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / r)
        let seq' : ℕ → ℝ → F := fun m θ =>
          (((m + N + 1 : ℕ) : ℂ)) •
            (g (x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w) -
             g (x₀ + Complex.exp (θ * Complex.I) • v))
        refine stronglyMeasurable_of_tendsto atTop (f := seq') (fun m => ?_)
          (tendsto_pi_nhds.mpr fun θ => ?_)
        · have hcont_m : Continuous (seq' m) := by
            dsimp [seq']
            refine Continuous.const_smul ?_ _
            refine Continuous.sub ?_ ?_
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              apply h3r
              rw [Metric.mem_closedBall, dist_eq_norm]
              have h1 : ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ ≤ 2 * r := by
                simpa [dist_eq_norm] using hmem_cb x₀ (Metric.mem_ball_self hr) θ
              have hstep : ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ ≤ r := by
                rw [norm_smul, norm_inv, Complex.norm_natCast]
                have hmN : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := by positivity
                rw [inv_mul_le_iff₀ hmN]
                have hwr : ‖w‖ < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
                have hNle : (N : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ m + N + 1)
                nlinarith
              calc ‖x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w - x₀‖
                  = ‖(x₀ + Complex.exp (θ * Complex.I) • v - x₀) + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ := by
                      congr 1; abel
                _ ≤ ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ + ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ :=
                      norm_add_le _ _
                _ ≤ 2 * r + r := add_le_add h1 hstep
                _ = 3 * r := by ring
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              exact h3r (Metric.closedBall_subset_closedBall (by linarith)
                (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          exact hcont_m.stronglyMeasurable
        · have hyU : x₀ + Complex.exp (θ * Complex.I) • v ∈ U :=
            h3r (Metric.closedBall_subset_closedBall (by linarith)
              (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          have hd := (hg.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
          have hline : HasDerivAt (fun t : ℂ => g (x₀ + Complex.exp (θ * Complex.I) • v + t • w))
              (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) 0 := by
            have h2 : HasDerivAt (fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) w 0 := by
              simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add
                (x₀ + Complex.exp (θ * Complex.I) • v)
            have hd' : HasFDerivAt g (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v))
                ((fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) 0) := by
              simpa using hd
            exact hd'.comp_hasDerivAt 0 h2
          have ht0 : Tendsto (fun m : ℕ => ((((m + N + 1 : ℕ) : ℂ))⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            constructor
            · have hnat : Tendsto (fun m : ℕ => m + N + 1) atTop atTop := by
                simpa [add_assoc] using tendsto_add_atTop_nat (N + 1)
              have hreal : Tendsto (fun m : ℕ => (((m + N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hnat)
              have hcomp : Tendsto (fun m : ℕ => Complex.ofReal (((m + N + 1 : ℕ) : ℝ)⁻¹))
                  atTop (𝓝 (Complex.ofReal 0)) :=
                (Complex.continuous_ofReal.tendsto 0).comp hreal
              simpa [Complex.ofReal_inv] using hcomp
            · exact Eventually.of_forall fun m => by
                simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
                omega
          have hlim := (hasDerivAt_iff_tendsto_slope.mp hline).comp ht0
          refine hlim.congr fun m => ?_
          simp only [Function.comp_apply, slope_def_module, sub_zero, inv_inv,
            zero_smul, add_zero, seq']
      have hclm_eq : (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) =
          fun θ : ℝ => ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
            (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) (Pi.single j (1 : ℂ))) := by
        ext θ w
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply]
        have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
          ext i; simp [Pi.single_apply]
        conv_lhs => rw [hw_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have hsm1 : StronglyMeasurable (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) := by
        rw [hclm_eq]
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
        have hcont_sm : Continuous (fun y : F =>
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight y) :=
          (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).continuous
        exact hcont_sm.comp_stronglyMeasurable (hpoint (Pi.single j 1))
      have hsm_coeff : StronglyMeasurable (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) :=
        (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I).stronglyMeasurable
      exact (hsm_coeff.smul (hsm1.sub stronglyMeasurable_const)).aestronglyMeasurable
    have hK'_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Metric.ball x₀ r, ‖K' x θ‖ ≤ 2 * ((4 * B) / r) := by
      refine Eventually.of_forall fun θ x hx => ?_
      dsimp [K']
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
      have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
        rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he1, one_mul]
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      calc ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x‖
          ≤ ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)‖ + ‖fderiv ℂ g x‖ := norm_sub_le _ _
        _ ≤ (4 * B) / r + (4 * B) / r :=
            add_le_add (hfderiv_bound _ (hmem_cb x hx θ)) (hfderiv_bound _ hx_cb)
        _ = 2 * ((4 * B) / r) := by ring
    have hIoc_fin : μ Set.univ < ⊤ := by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure μ := ⟨hIoc_fin⟩
    have hderiv_int : HasFDerivAt (fun x => ∫ θ, K x θ ∂μ) (∫ θ, K' x₀ θ ∂μ) x₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hr)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx =>
          (hK_cont x hx).aestronglyMeasurable)
        ((hK_cont x₀ (Metric.mem_ball_self hr)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        hK'_meas hK'_bound (integrable_const _) (Eventually.of_forall hK_diff)
    have heq_nhds : (fun x => fderiv ℂ g x v) =ᶠ[𝓝 x₀]
        fun x => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ, K x θ ∂μ := by
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      rw [hformula x hx_cb v hv, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (hderiv_int.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt.congr_of_eventuallyEq
      heq_nhds
  have hdiff_all_v : ∀ v : Fin d → ℂ, DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    have hwn : ‖(c : ℂ) • v‖ ≤ r / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      dsimp [c]; rw [div_mul_cancel₀ _ hvn.ne']
    have hdv := hdiff_v ((c : ℂ) • v) hwn
    have hfeq : (fun x => fderiv ℂ g x v) = fun x => ((c : ℂ)⁻¹) • fderiv ℂ g x ((c : ℂ) • v) := by
      ext x
      rw [map_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
    rw [hfeq]
    exact hdv.const_smul _
  have hclm_eq : fderiv ℂ g = fun x =>
      ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
        (fderiv ℂ g x (Pi.single j (1 : ℂ))) := by
    ext x w
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hdiff_at : DifferentiableAt ℂ (fderiv ℂ g) x₀ := by
    rw [hclm_eq]
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).differentiableAt.comp x₀
      (hdiff_all_v (Pi.single j 1))
  exact hdiff_at.differentiableWithinAt

lemma differentiableOn_complex_contDiffOn_nat {d : ℕ} (r : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F},
      IsOpen U → DifferentiableOn ℂ g U → ContDiffOn ℂ r g U := by
  induction r with
  | zero =>
    intro F _ _ _ U g _ hg
    exact contDiffOn_zero.mpr hg.continuousOn
  | succ r ih =>
    intro F _ _ _ U g hU hg
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨hg, ?_, ?_⟩
    · simp
    · have hf : ContDiffOn ℂ r (fderiv ℂ g) U :=
        ih hU (differentiableOn_complex_fderiv hU hg)
      refine hf.congr fun x hx => ?_
      exact fderivWithin_of_isOpen hU hx
end JetHol
end
section
open OMA.S_wp_hodge_conjecture Set Filter Topology
-- Projector lemmas adapted from @longvvy, OMA #363294.
abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)
lemma projPt_denom_pos {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg ‖z j‖)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩

lemma projPt_denom_eq_ofReal {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma projPt_denom_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [projPt_denom_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (projPt_denom_pos hz))

lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * (∑ j : Fin (n + 1), z j * star (z j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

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
  exact hnum.contDiffOn.mul (hden.contDiffOn.inv fun z hz => projPt_denom_ne_zero hz)

lemma eval_smul {n e : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f.IsHomogeneous e) (c : ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin (n + 1), d i = e := by
    have hcoeff : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hw := hf hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  have hprod : (∏ i : Fin (n + 1), (c * z i) ^ d i) = c ^ e * ∏ i : Fin (n + 1), (z i) ^ d i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul, hprod]
  ring

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (projPt_denom_ne_zero hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)
lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]
end
section
section
open Filter Topology Set
open scoped InnerProductSpace

private theorem isotropicDir {d : ℕ}
    (H : (Fin (d+2) → ℂ) →L[ℂ] (Fin (d+2) → ℂ) →L[ℂ] ℂ) :
    ∃ v, v ≠ 0 ∧ H v v = 0 := by
  let e : Fin (d+2) → ℂ := Pi.single 0 1
  let f : Fin (d+2) → ℂ := Pi.single 1 1
  by_cases ha : H e e = 0
  · exact ⟨e, by simp [e], ha⟩
  let b := H e f + H f e
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (H e e) b (H f f)) (n := 2) (by decide)
  let t := (-b + s) / (2 * H e e)
  have ht := (quadratic_eq_zero_iff ha (by simpa [pow_two] using hs.symm :
      discrim (H e e) b (H f f) = s * s) t).2 (Or.inl rfl)
  refine ⟨t • e + f, ?_, ?_⟩
  · intro hz
    have := congrFun hz 1
    simp [e, f] at this
  · simp
    dsimp [b] at ht
    linear_combination ht

private theorem hessNorm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℂ 2 f x) (v : E) :
    iteratedFDeriv ℝ 2 (fun y => ‖f y‖^2) x ![v,v] =
      2 * ((⟪f x, fderiv ℂ (fderiv ℂ f) x v v⟫_ℂ).re + ‖fderiv ℂ f x v‖^2) := by
  let := InnerProductSpace.rclikeToReal ℂ F
  have hf₁ := (hf.differentiableAt (by decide)).hasFDerivAt
  have hf₂ := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have hg := (hf.restrict_scalars ℝ).norm_sq ℂ
  have hi := (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have heq : (fun y => fderiv ℝ (fun z => ‖f z‖^2) y v) =ᶠ[𝓝 x]
      fun y => 2 * ⟪f y, fderiv ℂ f y v⟫_ℝ := by
    filter_upwards [hf.eventually (by decide)] with y hy
    rw [((hy.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ).norm_sq.fderiv]
    simp
  have hleft := hi.hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))
  have hright := (((hf₁.restrictScalars ℝ).inner ℝ
    ((hf₂.clm_apply (hasFDerivAt_const v x (𝕜 := ℂ))).restrictScalars ℝ))).const_mul (2 : ℝ)
  have h := hleft.unique (hright.congr_of_eventuallyEq heq)
  rw [iteratedFDeriv_two_apply]
  have hx := DFunLike.congr_fun h v
  simp [fderivInnerCLM_apply] at hx
  simpa [real_inner_eq_re_inner ℂ] using hx

theorem planeNormSq {d : ℕ} {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {f : (Fin (d+2) → ℂ) → F} {x : Fin (d+2) → ℂ}
    (hf : ContDiffAt ℂ 2 f x) (hi : Function.Injective (fderiv ℂ f x)) :
    ∃ T : ℂ →L[ℂ] (Fin (d+2) → ℂ), ∀ v : ℂ, v ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (fun y => ‖f y‖^2) x ![T v,T v] := by
  let L := innerSL ℂ (f x)
  let D := fderiv ℂ (fderiv ℂ f) x
  obtain ⟨w, hw, hz⟩ := isotropicDir ((ContinuousLinearMap.compL ℂ _ _ _ L) ∘L D)
  change ⟪f x, D w w⟫_ℂ = 0 at hz
  refine ⟨ContinuousLinearMap.toSpanSingleton ℂ w, fun v hv => ?_⟩
  rw [hessNorm hf]
  have hn := hi.ne (smul_ne_zero hv hw)
  rw [map_zero] at hn
  change 0 < 2 * ((⟪f x, D (v • w) (v • w)⟫_ℂ).re + ‖fderiv ℂ f x (v • w)‖^2)
  have hzero : ⟪f x, D (v • w) (v • w)⟫_ℂ = 0 := by simp [hz]
  rw [hzero, Complex.zero_re, zero_add]
  positivity

private theorem branchedScale {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : E → ℂ} {x : E} (ha : ContDiffAt ℂ 2 a x) (ha₀ : a x ≠ 0) (m : ℕ) :
    ∃ c : E → ℂ, ContDiffAt ℂ 2 c x ∧ c x = 1 ∧ ∀ y, c y ^ (m+1) = a x / a y := by
  let t : ℂ := ((m+1:ℕ) : ℂ)⁻¹
  have hp : DifferentiableOn ℂ (fun z : ℂ => z ^ t) Complex.slitPlane :=
    fun z hz => ((show DifferentiableAt ℂ (fun w : ℂ => w) z from differentiableAt_id).cpow_const hz).differentiableWithinAt
  have hd : ContDiffAt ℂ 2 (fun z : ℂ => z ^ t) (a x / a x) :=
    (hp.contDiffOn Complex.isOpen_slitPlane).contDiffAt
      (Complex.isOpen_slitPlane.mem_nhds (by rw [div_self ha₀]; exact Complex.one_mem_slitPlane))
  refine ⟨fun y => (a x / a y) ^ t, ?_, ?_, ?_⟩
  · have hq : ContDiffAt ℂ 2 (fun y => a x / a y) x := contDiffAt_const.div ha ha₀
    exact hd.comp (f := fun y => a x / a y) x hq
  · simp [div_self ha₀]
  · intro y
    rw [← Complex.cpow_mul_nat, show t * ((m+1:ℕ) : ℂ) = 1 from inv_mul_cancel₀
      (by exact_mod_cast Nat.succ_ne_zero m), Complex.cpow_one]

theorem ratioPlane {n d m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {π : (Fin (n+1) → ℂ) → V} {g : (Fin (d+2) → ℂ) → (Fin (n+1) → ℂ)}
    {a : (Fin (d+2) → ℂ) → ℂ} {x : Fin (d+2) → ℂ}
    (hp : ∀ (c : ℂ), c ≠ 0 → ∀ z, π (c • z) = π z)
    (hπ : DifferentiableAt ℝ π (g x))
    (hg : ContDiffAt ℂ 2 g x) (ha : ContDiffAt ℂ 2 a x)
    (hg₀ : g x ≠ 0) (ha₀ : a x ≠ 0) (hi : Function.Injective (fderiv ℝ (π ∘ g) x)) :
    let f := fun y => ‖a y‖^2 / (∑ i, ‖g y i‖^2)^(m+1)
    ∃ G : (Fin (d+2) → ℂ) → ℝ, ContDiffAt ℝ 2 G x ∧
      (∃ T : ℂ →L[ℝ] (Fin (d+2) → ℂ), ∀ v : ℂ, v ≠ 0 →
        0 < iteratedFDeriv ℝ 2 G x ![T v,T v]) ∧ ∀ᶠ y in 𝓝 x, f y < f x ↔ G x < G y := by
  intro f
  obtain ⟨c, hc, hx, he⟩ := branchedScale ha ha₀ m
  let J := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n+1) => ℂ)
  let F := fun y => J.symm (c y • g y)
  have hF : ContDiffAt ℂ 2 F x := J.symm.comp_contDiffAt_iff.mpr (hc.smul hg)
  have hJ : J (F x) = g x := by simp [F, hx]
  have h₀ : F x ≠ 0 := by intro h; apply hg₀; rw [← hJ, h, map_zero]
  have heq : (π ∘ g) =ᶠ[𝓝 x] (π ∘ J) ∘ F := by
    filter_upwards [hc.continuousAt.eventually_ne (by rw [hx]; exact one_ne_zero)] with y hy
    simp [F, hp (c y) hy]
  have hj : DifferentiableAt ℝ (π ∘ J) (F x) :=
    (show DifferentiableAt ℝ π (J (F x)) by rwa [hJ]).comp _
      (J.differentiableAt.restrictScalars ℝ)
  have hinj : Function.Injective (fderiv ℂ F x) := by
    rw [heq.fderiv_eq, fderiv_comp x hj ((hF.differentiableAt (by decide)).restrictScalars ℝ),
      ((hF.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ).fderiv] at hi
    intro y z hyz
    apply hi
    exact congrArg (fderiv ℝ (π ∘ J) (F x)) hyz
  obtain ⟨T, hT⟩ := planeNormSq hF hinj
  refine ⟨fun y => ‖F y‖^2, (hF.restrict_scalars ℝ).norm_sq ℂ, ⟨T.restrictScalars ℝ, hT⟩, ?_⟩
  have form : ∀ y, a y ≠ 0 → f y = ‖a x‖^2 / (‖F y‖^2)^(m+1) := by
    intro y hy
    have hn : ‖J.symm (g y)‖^2 = ∑ i, ‖g y i‖^2 := EuclideanSpace.norm_sq_eq _
    dsimp [F, f]
    rw [map_smul, norm_smul, mul_pow, hn, mul_pow, pow_right_comm ‖c y‖,
      ← norm_pow (c y), he, norm_div, div_pow, div_mul_eq_div_div]
    congr 1
    field_simp
  filter_upwards [ha.continuousAt.eventually_ne ha₀, hF.continuousAt.eventually_ne h₀] with y hy hy'
  rw [form y hy, form x ha₀, div_lt_div_iff_of_pos_left (by positivity) (by positivity)
    (by positivity), pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by omega)]
end
section
open Filter Topology Set Metric

def HasBridge {V : Type} [TopologicalSpace V] (x : V) (L : Set V) : Prop :=
  x ∈ closure L ∧ ∃ W : Set V, IsOpen W ∧ x ∈ W ∧
    ∀ y ∈ W ∩ L, ∀ z ∈ W ∩ L,
      ∃ K ⊆ L, IsCompact K ∧ IsPreconnected K ∧ y ∈ K ∧ z ∈ K

private theorem bridge_chart {E V : Type} [TopologicalSpace E] [TopologicalSpace V]
    {U : Set E} {X O : Set V} {F : E → V} {h : V → E} {x : V}
    (ho : IsOpen O) (hx : x ∈ X ∩ O) (hF : ContinuousOn F U)
    (hi : F '' U = X ∩ O) (hh : ContinuousOn h (X ∩ O))
    (hleft : ∀ u ∈ U, h (F u) = u)
    {L : Set V} (hL : L ⊆ X) {S : Set E}
    (hs : S ⊆ U) (hmap : MapsTo F S L)
    (hback : ∀ᶠ u in 𝓝 (h x), F u ∈ L → u ∈ S)
    (hb : HasBridge (h x) S) : HasBridge x L := by
  have hinv : ∀ y ∈ X ∩ O, h y ∈ U ∧ F (h y) = y := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ : y ∈ F '' U := hi.symm ▸ hy
    rw [hleft u hu]
    exact ⟨hu, rfl⟩
  obtain ⟨hcl, W, hw, hxw, hpath⟩ := hb
  constructor
  · have hcl' := ((hF (h x) (hinv x hx).1).mono hs).mem_closure hcl hmap
    rwa [(hinv x hx).2] at hcl'
  obtain ⟨A,hA,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hh x hx).preimage_mem_nhdsWithin (inter_mem (hw.mem_nhds hxw) hback))
  obtain ⟨B, hBA, hB, hxb⟩ := _root_.mem_nhds_iff.mp hA
  refine ⟨B ∩ O, hB.inter ho, ⟨hxb, hx.2⟩, ?_⟩
  have hboth : ∀ y ∈ (B ∩ O) ∩ L, h y ∈ W ∩ S ∧ F (h y) = y := by
    intro y hy
    have hy' : y ∈ X ∩ O := ⟨hL hy.2, hy.1.2⟩
    have heq := (hinv y hy').2
    have ha := hsub (show y ∈ A ∩ (X ∩ O) from ⟨hBA hy.1.1, hy'⟩)
    exact ⟨⟨ha.1, ha.2 (by rw [heq]; exact hy.2)⟩, heq⟩
  intro y hy z hz
  obtain ⟨K, hks, hkc, hkp, hyk, hzk⟩ := hpath (h y) (hboth y hy).1 (h z) (hboth z hz).1
  have hc := hF.mono (hks.trans hs)
  exact ⟨F '' K, (hmap.mono_left hks).image_subset, hkc.image_of_continuousOn hc,
    hkp.image F hc, ⟨h y, hyk, (hboth y hy).2⟩, ⟨h z, hzk, (hboth z hz).2⟩⟩

theorem bridge_from_ratio {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace V]
    {U : Set E} {X O : Set V} {F : E → V} {h : V → E} {x : V}
    (hu : IsOpen U) (ho : IsOpen O) (hx : x ∈ X ∩ O) (hF : ContinuousOn F U)
    (hi : F '' U = X ∩ O) (hh : ContinuousOn h (X ∩ O))
    (hleft : ∀ u ∈ U, h (F u) = u)
    {f : V → ℝ} (hc : ContinuousAt (f ∘ F) (h x))
    (hp : 0 < f x → ∃ G : E → ℝ, ContDiffAt ℝ 2 G (h x) ∧
      (∃ T : ℂ →L[ℝ] E, ∀ v : ℂ, v ≠ 0 →
        0 < iteratedFDeriv ℝ 2 G (h x) ![T v,T v]) ∧
        ∀ᶠ y in 𝓝 (h x), f (F y) < f x ↔ G (h x) < G y)
    (rise : ∀ (u : E) (A : Set E), IsOpen A → u ∈ A →
      ∀ G : E → ℝ, ContDiffOn ℝ 2 G A → ∀ T : ℂ →L[ℝ] E,
        (∀ v : ℂ, v ≠ 0 → 0 < iteratedFDeriv ℝ 2 G u ![T v,T v]) →
        HasBridge u {z | z ∈ A ∧ G u < G z})
    (t : ℝ) (ht : 0 < t) (hle : f x ≤ t) :
    HasBridge x {z | z ∈ X ∧ f z < t} := by
  have hinv : h x ∈ U ∧ F (h x) = x := by
    obtain ⟨u, hu', he⟩ : x ∈ F '' U := hi.symm ▸ hx
    rw [← he, hleft u hu']
    exact ⟨hu', rfl⟩
  have fx : ∀ u ∈ U, F u ∈ X := fun u hw =>
    (show F u ∈ X ∩ O from hi ▸ mem_image_of_mem F hw).1
  rcases hle.lt_or_eq with hlt|rfl
  · have hsmall : ∀ᶠ u in 𝓝 (h x), u ∈ U ∧ f (F u) < t :=
      (eventually_mem_set.mpr (hu.mem_nhds hinv.1)).and
        (hc.eventually (gt_mem_nhds (by simpa [Function.comp, hinv.2] using hlt :
          (f ∘ F) (h x) < t)))
    obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.eventually_iff.mp hsmall
    refine bridge_chart ho hx hF hi hh hleft (fun _ h => h.1)
      (S := closedBall (h x) r) (fun u hu' => (hr' hu').1)
      (fun u hu' => ⟨fx u (hr' hu').1, (hr' hu').2⟩) ?_ ?_
    · exact (eventually_mem_set.mpr (closedBall_mem_nhds _ hr)).mono fun _ h _ => h
    · exact ⟨subset_closure (mem_closedBall_self hr.le), univ, isOpen_univ, mem_univ _,
        fun y hy z hz => ⟨_, Subset.rfl, isCompact_closedBall _ _,
          (convex_closedBall _ _).isPreconnected, hy.2, hz.2⟩⟩
  obtain ⟨G,hG,⟨T,hT⟩,heq⟩ := hp ht
  obtain ⟨A,hA,ha,hxa⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hu.mem_nhds hinv.1) ((hG.eventually (by decide)).and heq))
  refine bridge_chart ho hx hF hi hh hleft (fun _ h => h.1)
    (S := {z | z ∈ A ∧ G (h x) < G z}) (fun u h => (hA h.1).1)
    (fun u h => ⟨fx u (hA h.1).1, (hA h.1).2.2.mpr h.2⟩) ?_
    (rise _ _ ha hxa G (fun u h => (hA h).2.1.contDiffWithinAt) T hT)
  filter_upwards [ha.mem_nhds hxa] with u hu' h
  exact ⟨hu', (hA hu').2.2.mp h.2⟩
end
section
open Set Topology Metric Filter

lemma uniform_dir {A : Type} [TopologicalSpace A] {D : Set ℂ} (cD : IsCompact D)
    (P : A × ℂ → Prop) {x : A}
    (h : ∀ v ∈ D, ∀ᶠ p in 𝓝 (x,v), P p) :
    ∀ᶠ y in 𝓝 x, ∀ v ∈ D, P (y,v) := by
  have sub : ({x} : Set A) ×ˢ D ⊆ interior {p | P p} := by
    rintro ⟨y,v⟩ ⟨rfl : y = x,hv⟩
    exact mem_interior_iff_mem_nhds.mpr (h v hv)
  obtain ⟨U,V,oU,_,subU,subV,b⟩ :=
    generalized_tube_lemma isCompact_singleton cD isOpen_interior sub
  filter_upwards [oU.mem_nhds (subU (mem_singleton _))] with y hy v hv
  exact interior_subset (b (show (y,v) ∈ U ×ˢ V from ⟨hy,subV hv⟩))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {g : E → ℝ}

lemma ray_rise (hu : IsOpen U) (hg : ContDiffOn ℝ 2 g U) {y v : E} {r : ℝ}
    (hr : 0 < r) (h0 : 0 ≤ fderiv ℝ g y v)
    (h : ∀ s ∈ Icc (0 : ℝ) r,
      y + s • v ∈ U ∧ 0 < fderiv ℝ (fderiv ℝ g) (y + s • v) v v) :
    g y < g (y + r • v) := by
  let l := fun s : ℝ => y + s • v
  have ld (s : ℝ) : HasDerivAt l v s := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id' s).smul_const v).const_add y)
  have df : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hu (by norm_num)
  let d := fun s : ℝ => fderiv ℝ g (l s) v
  have d1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) : HasDerivAt (g ∘ l) (d s) s :=
    ((hg.differentiableOn (by norm_num) (l s) (h s hs).1).differentiableAt
      (hu.mem_nhds (h s hs).1)).hasFDerivAt.comp_hasDerivAt s (ld s)
  have d2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) :
      HasDerivAt d (fderiv ℝ (fderiv ℝ g) (l s) v v) s := by
    have H := ((df.differentiableOn (by norm_num) (l s) (h s hs).1).differentiableAt
      (hu.mem_nhds (h s hs).1)).hasFDerivAt.comp_hasDerivAt s (ld s)
    simpa only [map_zero,add_zero] using! H.clm_apply (hasDerivAt_const s v)
  have md : StrictMonoOn d (Icc (0 : ℝ) r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (d2 s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [(d2 s (interior_subset hs)).deriv]
    exact (h s (interior_subset hs)).2
  have mg : StrictMonoOn (g ∘ l) (Icc (0 : ℝ) r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (d1 s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [(d1 s (interior_subset hs)).deriv]
    have hzero : 0 ≤ d 0 := by simpa [d,l] using h0
    exact hzero.trans_lt (md (left_mem_Icc.mpr hr.le) (interior_subset hs)
      ((interior_Icc (a:=0) (b:=r)) ▸ hs : s ∈ Ioo (0:ℝ) r).1)
  simpa [l] using mg (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr

lemma choose_dir {x : E} (hu : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ 2 g U)
    (T : ℂ →L[ℝ] E) :
    ∃ D : Set ℂ, IsCompact D ∧ IsConnected D ∧
      (∀ v ∈ D, v ≠ 0 ∧ 0 ≤ fderiv ℝ g x (T v)) ∧
      ∀ᶠ y in 𝓝 x, ∃ v ∈ D, 0 ≤ fderiv ℝ g y (T v) := by
  by_cases h : ∃ v : ℂ, 0 < fderiv ℝ g x (T v)
  · obtain ⟨v,hv⟩ := h
    have hn : v ≠ 0 := by intro e; simp [e] at hv
    refine ⟨{v},isCompact_singleton,isConnected_singleton,by simpa using And.intro hn hv.le,?_⟩
    have df : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hu (by norm_num)
    have c : ContinuousAt (fun y => fderiv ℝ g y (T v)) x :=
      (df.continuousOn.continuousAt (hu.mem_nhds hx)).clm_apply continuousAt_const
    filter_upwards [continuousAt_const.eventually_lt c hv] with y hy
    exact ⟨v,mem_singleton _,hy.le⟩
  push Not at h
  refine ⟨sphere 0 1,isCompact_sphere _ _,isConnected_sphere (by simp) _ (by norm_num),?_,?_⟩
  · intro v hv
    have hh := h (-v)
    simp only [map_neg,neg_nonpos] at hh
    exact ⟨by intro e; simp [e] at hv,hh⟩
  · refine Eventually.of_forall fun y => ?_
    rcases le_total 0 (fderiv ℝ g y (T 1)) with hf|hf
    · exact ⟨1,by simp,hf⟩
    · exact ⟨-1,by simp,by simpa using hf⟩

lemma uniform_ray {x : E} (hu : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ 2 g U)
    (T : ℂ →L[ℝ] E)
    (ht : ∀ v : ℂ, v ≠ 0 → 0 < iteratedFDeriv ℝ 2 g x ![T v,T v])
    {D : Set ℂ} (cD : IsCompact D) (nD : ∀ v ∈ D, v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ v ∈ D, 0 ≤ fderiv ℝ g y (T v) →
      ∀ s ∈ Icc (0:ℝ) r, y + s • T v ∈ U ∧ (0 < s → g y < g (y + s • T v)) := by
  let a := fun p : (E × ℝ) × ℂ => p.1.1 + p.1.2 • T p.2
  let d := fun p : (E × ℝ) × ℂ => fderiv ℝ (fderiv ℝ g) (a p) (T p.2) (T p.2)
  have df : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hu (by norm_num)
  have d2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ g)) U := df.fderiv_of_isOpen hu (by norm_num)
  have h : ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ v ∈ D, a (p,v) ∈ U ∧ 0 < d (p,v) := by
    refine uniform_dir cD (fun p => a p ∈ U ∧ 0 < d p) ?_
    intro v hv
    let p := ((x,(0:ℝ)),v)
    have ca : ContinuousAt a p := by unfold a; fun_prop
    have xa : a p = x := by simp [a,p]
    have ua : U ∈ 𝓝 (a p) := hu.mem_nhds (xa.symm ▸ hx)
    have ct : ContinuousAt (fun q : (E × ℝ) × ℂ => T q.2) p := by fun_prop
    have cd : ContinuousAt d p :=
      (((d2.continuousOn.continuousAt ua).comp ca).clm_apply ct).clm_apply ct
    have dp : 0 < d p := by
      unfold d
      rw [xa]
      have pos := ht v (nD v hv)
      rw [iteratedFDeriv_two_apply] at pos
      exact pos
    exact (ca.eventually (show ∀ᶠ z in 𝓝 (a p), z ∈ U from ua)).and
      (continuousAt_const.eventually_lt cd dp)
  obtain ⟨Y,hy,I,hi,H⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,ri⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi
  refine ⟨r,hr,?_⟩
  filter_upwards [hy] with y yY v hv pos s hs
  have hn : ∀ l ∈ Icc (0:ℝ) r, (y + l • T v ∈ U ∧
      0 < fderiv ℝ (fderiv ℝ g) (y + l • T v) (T v) (T v)) := by
    intro l hl
    have ll : l ∈ closedBall (0:ℝ) r := by
      rw [mem_closedBall, Real.dist_eq, sub_zero,abs_of_nonneg hl.1]
      exact hl.2
    exact H (show (y,l) ∈ Y ×ˢ I from ⟨yY,ri ll⟩) v hv
  exact ⟨(hn s hs).1,fun hs' => ray_rise hu hg hs' pos fun l hl =>
    hn l ⟨hl.1,hl.2.trans hs.2⟩⟩

end

/-- At a point with a positive Hessian plane, the strict superlevel is locally joined.
A compact connected family of directions rises strictly at the centre and contains
a direction of nonnegative first derivative at every nearby point. Endpoints of
all these short segments lie together in a compact connected subset. -/
lemma local_rise {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {U : Set E}
    (hu : IsOpen U) (hx : x ∈ U) {g : E → ℝ} (hg : ContDiffOn ℝ 2 g U)
    (T : ℂ →L[ℝ] E) (ht : ∀ v : ℂ, v ≠ 0 → 0 < iteratedFDeriv ℝ 2 g x ![T v,T v])
    {b : ℝ} (hb : b ≤ g x) :
    let L := {z | z ∈ U ∧ b < g z}
    x ∈ closure L ∧ ∃ W : Set E, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W ∩ L, ∀ z ∈ W ∩ L,
        ∃ K ⊆ L, IsCompact K ∧ IsPreconnected K ∧ y ∈ K ∧ z ∈ K := by
  intro L
  obtain ⟨D,cD,kD,d0,near⟩ := choose_dir hu hx hg T
  obtain ⟨r,hr,ray⟩ := uniform_ray hu hx hg T ht cD fun v hv => (d0 v hv).1
  have cent : ∀ v ∈ D, ∀ s ∈ Ioc (0:ℝ) r, x + s • T v ∈ L := by
    intro v hv s hs
    have h := ray.self_of_nhds v hv (d0 v hv).2 s ⟨hs.1.le,hs.2⟩
    exact ⟨h.1,hb.trans_lt (h.2 hs.1)⟩
  constructor
  · rw [_root_.mem_closure_iff]
    intro W oW xW
    obtain ⟨v,hv⟩ := kD.nonempty
    have c : Continuous (fun s : ℝ => x + s • T v) := by fun_prop
    have h : ∀ᶠ s : ℝ in 𝓝[>] 0, x + s • T v ∈ W :=
      (c.continuousWithinAt (x:=0) (s:=Ioi (0:ℝ))).eventually
        (oW.mem_nhds (by simpa using xW))
    have lo : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    have hi : ∀ᶠ s : ℝ in 𝓝[>] 0, s < r := eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hr)
    obtain ⟨s,sw,hs,hs'⟩ := (h.and (lo.and hi)).exists
    exact ⟨_,sw,cent v hv s ⟨hs,hs'.le⟩⟩
  let F := fun p : E × ℂ => p.1 + r • T p.2
  have cf : Continuous F := by unfold F; fun_prop
  have endpoints : ∀ᶠ y in 𝓝 x, ∀ v ∈ D, F (y,v) ∈ L := by
    refine uniform_dir cD (fun p => F p ∈ L) ?_
    intro v hv
    have h : F (x,v) ∈ L := cent v hv r ⟨hr,le_rfl⟩
    have hn := hu.mem_nhds h.1
    exact cf.continuousAt.eventually ((show ∀ᶠ y in 𝓝 (F (x,v)), y ∈ U from hn).and
      (continuousAt_const.eventually_lt (hg.continuousOn.continuousAt hn) h.2))
  obtain ⟨δ,hδ,H⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (endpoints.and (near.and ray))
  let B := closedBall x δ
  let C := F '' (B ×ˢ D)
  have cc : IsCompact C := ((isCompact_closedBall x δ).prod cD).image cf
  have kc : IsPreconnected C :=
    ((convex_closedBall x δ).isPreconnected.prod kD.2).image F cf.continuousOn
  have sub : C ⊆ L := by
    rintro _ ⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩
    exact (H hy).1 v hv
  have connect : ∀ y ∈ ball x δ ∩ L, ∃ K ⊆ L, IsCompact K ∧ IsPreconnected K ∧
      y ∈ K ∧ (C ∩ K).Nonempty := by
    intro y hy
    have yb := ball_subset_closedBall hy.1
    obtain ⟨v,hv,hv'⟩ := (H yb).2.1
    let a := fun s : ℝ => y + s • T v
    have ca : Continuous a := by unfold a; fun_prop
    refine ⟨a '' Icc 0 r,?_,isCompact_Icc.image ca,isPreconnected_Icc.image a ca.continuousOn,
      ⟨0,left_mem_Icc.mpr hr.le,by simp [a]⟩,
      ⟨a r,⟨(y,v),⟨yb,hv⟩,rfl⟩,r, right_mem_Icc.mpr hr.le,rfl⟩⟩
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with hs0|hs0
    · simpa [a,← hs0] using hy.2
    have h := (H yb).2.2 v hv hv' s hs
    exact ⟨h.1,hy.2.2.trans (h.2 hs0)⟩
  refine ⟨ball x δ,isOpen_ball,mem_ball_self hδ,?_⟩
  intro y hy z hz
  obtain ⟨A,sA,cA,kA,ya,p,pc,pa⟩ := connect y hy
  obtain ⟨B',sB,cB,kB,zb,q,qc,qb⟩ := connect z hz
  exact ⟨C ∪ A ∪ B',union_subset (union_subset sub sA) sB,(cc.union cA).union cB,
    (kc.union p pc pa kA).union q (Or.inl qc) qb kB,Or.inl (Or.inr ya),Or.inr zb⟩
end
section
open Set Topology

/-- A positive sublevel cannot join two components if every point at the joining
height is approached by just one local piece of the strict sublevel. -/
lemma mountain {E : Type} [TopologicalSpace E] [T2Space E] {X : Set E}
    (hc : IsCompact X) (hx : IsConnected X) {f : E → ℝ}
    (hcont : ContinuousOn f X) (hnn : ∀ x ∈ X, 0 ≤ f x)
    (loc : ∀ t : ℝ, 0 < t → ∀ x ∈ X, f x ≤ t →
      let L := {z | z ∈ X ∧ f z < t}
      x ∈ closure L ∧ ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U ∩ L, ∀ z ∈ U ∩ L,
          ∃ K ⊆ L, IsCompact K ∧ IsPreconnected K ∧ y ∈ K ∧ z ∈ K) :
    IsConnected {x | x ∈ X ∧ f x = 0} := by
  classical
  constructor
  · obtain ⟨x,hx',hm⟩ := hc.exists_isMinOn hx.nonempty hcont
    refine ⟨x,hx',le_antisymm (le_of_not_gt ?_) (hnn x hx')⟩
    intro h
    obtain ⟨y,_,hy,hy'⟩ := _root_.mem_closure_iff.mp (loc (f x) h x hx' le_rfl).1
      univ isOpen_univ (mem_univ _)
    exact hy'.not_ge (hm hy)
  rintro U V hU hV cov ⟨a,⟨ha,fa⟩,au⟩ ⟨b,⟨hb,fb⟩,bv⟩
  by_contra sep
  let S := fun r : ℝ => {x ∈ X | f x ≤ r}
  have sc : ∀ r, IsCompact (S r) := fun r =>
    hc.of_isClosed_subset (hc.isClosed.isClosed_le hcont continuousOn_const) fun _ h => h.1
  let linked := fun (r : ℝ) (y : E) => ∀ A B : Set E, IsOpen A → IsOpen B →
    Disjoint A B → S r ⊆ A ∪ B → a ∈ A → y ∈ B → False
  let bad := {r : ℝ | 0 ≤ r ∧ linked r b}
  have ne : bad.Nonempty := by
    obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn hx.nonempty hcont
    refine ⟨f p,hnn p hp,?_⟩
    intro A B oA oB dis cover aA bB
    obtain ⟨z,_,za,zb⟩ := hx.2 A B oA oB
      (fun x h => cover ⟨h,hm h⟩) ⟨a,ha,aA⟩ ⟨b,hb,bB⟩
    exact disjoint_left.mp dis za zb
  let t := sInf bad
  have inf : ∀ r ∈ bad, t ≤ r := fun _ hr => csInf_le ⟨0,fun _ h => h.1⟩ hr
  have ht : 0 ≤ t := le_csInf ne fun _ h => h.1
  have join : linked t b := by
    intro A B oA oB dis cover aA bB
    by_cases hh : (X \ (A ∪ B)).Nonempty
    · obtain ⟨z,hz,hm⟩ := (hc.diff (oA.union oB)).exists_isMinOn hh
        (hcont.mono sdiff_subset)
      have hz' : t < f z := lt_of_not_ge fun h => hz.2 (cover ⟨hz.1,h⟩)
      obtain ⟨r,hbad,hr⟩ := exists_lt_of_csInf_lt ne hz'
      exact hbad.2 A B oA oB dis
        (fun y hy => by_contra fun h => hr.not_ge ((hm ⟨hy.1,h⟩).trans hy.2)) aA bB
    obtain ⟨z,_,za,zb⟩ := hx.2 A B oA oB
      (fun y hy => by_contra fun h => hh ⟨y,hy,h⟩) ⟨a,ha,aA⟩ ⟨b,hb,bB⟩
    exact disjoint_left.mp dis za zb
  rcases ht.eq_or_lt with h | h
  · have eq : S t = {x | x ∈ X ∧ f x = 0} := by
      ext x
      exact ⟨fun q => ⟨q.1, (q.2.trans h.ge).antisymm (hnn x q.1)⟩,
        fun q => ⟨q.1,q.2.le.trans ht⟩⟩
    have clU : S t ∩ U = S t \ V := by
      rw [eq]
      exact Set.ext fun z => ⟨fun hz => ⟨hz.1,fun hz' => sep ⟨z,hz.1,hz.2,hz'⟩⟩,
        fun hz => ⟨hz.1,(cov hz.1).resolve_right hz.2⟩⟩
    have clV : S t ∩ V = S t \ U := by
      rw [eq]
      exact Set.ext fun z => ⟨fun hz => ⟨hz.1,fun hz' => sep ⟨z,hz.1,hz',hz.2⟩⟩,
        fun hz => ⟨hz.1,(cov hz.1).resolve_left hz.2⟩⟩
    have dis : Disjoint (S t ∩ U) (S t ∩ V) := by
      rw [clU]
      exact disjoint_left.mpr fun _ hz hz' => hz.2 hz'.2
    obtain ⟨A,B,oA,oB,subA,subB,d⟩ := SeparatedNhds.of_isCompact_isCompact
      (clU.symm ▸ (sc t).diff hV) (clV.symm ▸ (sc t).diff hU) dis
    rw [eq] at subA subB
    apply join A B oA oB d _ (subA ⟨⟨ha,fa⟩,au⟩) (subB ⟨⟨hb,fb⟩,bv⟩)
    rw [eq]
    exact fun z hz => (cov hz).imp (fun h' => subA ⟨hz,h'⟩) (fun h' => subB ⟨hz,h'⟩)
  let L := {z | z ∈ X ∧ f z < t}
  let R := {z : E | ∃ r : ℝ, 0 ≤ r ∧ r < t ∧ linked r z}
  have aR : a ∈ L ∩ R := ⟨⟨ha,fa.trans_lt h⟩,0,le_rfl,h,
    fun _ _ _ _ d _ aA aB => disjoint_left.mp d aA aB⟩
  have bR : b ∈ L \ R := ⟨⟨hb,fb.trans_lt h⟩, by
    rintro ⟨r,hr,hr',hrb⟩
    exact hr'.not_ge (inf r ⟨hr,hrb⟩)⟩
  have sL : closure L ⊆ S t := closure_minimal (fun x hx' => ⟨hx'.1,hx'.2.le⟩) (sc _).isClosed
  have dis : Disjoint (closure (L ∩ R)) (closure (L \ R)) := by
    apply disjoint_left.mpr
    intro x hx1 hx2
    have xs := sL (closure_mono inter_subset_left hx1)
    obtain ⟨W,oW,xW,hw⟩ := (loc t h x xs.1 xs.2).2
    obtain ⟨y,yW,yL,r,hr,hr',hry⟩ := _root_.mem_closure_iff.mp hx1 W oW xW
    obtain ⟨z,zW,zL,zR⟩ := _root_.mem_closure_iff.mp hx2 W oW xW
    obtain ⟨K,kL,hK,cK,yk,zk⟩ := hw y ⟨yW,yL⟩ z ⟨zW,zL⟩
    obtain ⟨p,hp,hm⟩ := hK.exists_isMaxOn ⟨y,yk⟩ (hcont.mono fun w hw' => (kL hw').1)
    refine zR ⟨max r (f p),hr.trans (le_max_left _ _),max_lt hr' (kL hp).2,?_⟩
    intro A B oA oB d cover aA zB
    have ksub : K ⊆ A ∪ B := fun w kw => cover ⟨(kL kw).1,(hm kw).trans (le_max_right _ _)⟩
    have yA : y ∈ A := (ksub yk).resolve_right fun yB => hry A B oA oB d
      (fun w hw' => cover ⟨hw'.1,hw'.2.trans (le_max_left _ _)⟩) aA yB
    obtain ⟨w,_,wa,wb⟩ := cK A B oA oB ksub ⟨y,yk,yA⟩ ⟨z,zk,zB⟩
    exact disjoint_left.mp d wa wb
  obtain ⟨A,B,oA,oB,subA,subB,d⟩ := SeparatedNhds.of_isCompact_isCompact
    ((sc t).of_isClosed_subset isClosed_closure (closure_mono inter_subset_left |>.trans sL))
    ((sc t).of_isClosed_subset isClosed_closure (closure_mono sdiff_subset |>.trans sL)) dis
  apply join A B oA oB d _ (subA (subset_closure aR)) (subB (subset_closure bR))
  have eq : L = (L ∩ R) ∪ (L \ R) := by ext; simp
  intro x xS
  have xL : x ∈ closure L := (loc t h x xS.1 xS.2).1
  rw [eq,closure_union] at xL
  exact xL.imp (fun q => subA q) (fun q => subB q)
end
section
open Filter Topology Set OMA.S_wp_hodge_conjecture
open MvPolynomial (eval)

private lemma polynomial_v (n : ℕ) (Q : MvPolynomial (Fin (n+1)) ℂ)
    (z : Fin (n+1) → ℂ) : ContDiffAt ℂ 2 (fun v => eval v Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiffAt_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact a.mul ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (n+1) => ℂ) i).contDiff.contDiffAt)

private theorem norm_on_proj {n m : ℕ} {Q : MvPolynomial (Fin (n+1)) ℂ}
    (hq : Q.IsHomogeneous (m+1)) :
    ∃ f : HSpace n → ℝ, ∀ z, z ≠ 0 →
      f (projPt z) = ‖eval z Q‖^2 / (∑ i, ‖z i‖^2)^(m+1) := by
  classical
  let pick := fun x : HSpace n =>
    if h : ∃ z, z ≠ 0 ∧ projPt z = x then h.choose else 0
  refine ⟨fun x => ‖eval (pick x) Q‖^2 / (∑ i, ‖pick x i‖^2)^(m+1), ?_⟩
  intro z hz
  have h : ∃ w, w ≠ 0 ∧ projPt w = projPt z := ⟨z, hz, rfl⟩
  have hp : pick (projPt z) ≠ 0 ∧ projPt (pick (projPt z)) = projPt z := by
    unfold pick
    split
    · exact h.choose_spec
    · contradiction
  obtain ⟨c, hc, he⟩ := exists_smul_of_projPt_eq hp.1 hz hp.2
  have hv : (∑ i, ‖(c • z) i‖^2) = ‖c‖^2 * ∑ i, ‖z i‖^2 := by
    simp [mul_pow, Finset.mul_sum]
  dsimp only
  rw [he, eval_smul hq, hv, norm_mul, norm_pow, mul_pow, mul_pow, pow_right_comm ‖c‖,
    mul_div_mul_left _ _ (by positivity)]

theorem divisor_connected {n d : ℕ} {X : Set (HSpace n)}
    (hs : SmoothProj n (d+2) X) (hc : IsCompact X) (m : ℕ)
    (Q : MvPolynomial (Fin (n+1)) ℂ) (hq : Q.IsHomogeneous (m+1)) :
    IsConnected {x | x ∈ X ∧ ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z Q = 0} := by
  obtain ⟨f,hf⟩ := norm_on_proj hq
  have rep : ∀ x ∈ X, ∃ z, z ≠ 0 ∧ projPt z = x := by
    intro x hx
    obtain ⟨_,_,eq⟩ := hs.1
    obtain ⟨z,hz,he,_⟩ := (eq x).mp hx
    exact ⟨z,hz,he⟩
  have hv : ∀ z, z ≠ 0 → (f (projPt z) = 0 ↔ eval z Q = 0) := by
    intro z hz
    rw [hf z hz, div_eq_zero_iff]
    simp [pow_ne_zero (m+1) (projPt_denom_pos hz).ne']
  have target : {x | x ∈ X ∧ ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z Q = 0} =
      {x | x ∈ X ∧ f x = 0} := by
    ext x
    constructor
    · rintro ⟨hx,z,hz,rfl,he⟩
      exact ⟨hx, (hv z hz).mpr he⟩
    · rintro ⟨hx,he⟩
      obtain ⟨z,hz,rfl⟩ := rep x hx
      exact ⟨hx,z,hz,rfl,(hv z hz).mp he⟩
  rw [target]
  have aux : ∀ x ∈ X, ContinuousWithinAt f X x ∧
      ∀ t : ℝ, 0 < t → f x ≤ t → HasBridge x {z | z ∈ X ∧ f z < t} := by
    intro x hx
    obtain ⟨U,O,g,h,⟨hu,hg,hz⟩,ho,hxo,hi,hh,hl,hinj⟩ := hs.2.2 x hx
    let F := projPt ∘ g
    change F '' U = X ∩ O at hi
    have inv : ∀ y ∈ X ∩ O, h y ∈ U ∧ F (h y) = y := by
      intro y hy
      obtain ⟨v,hv',rfl⟩ : y ∈ F '' U := hi.symm ▸ hy
      rw [show h (F v) = v from hl v hv']
      exact ⟨hv',rfl⟩
    have hx' : x ∈ X ∩ O := ⟨hx,hxo⟩
    have ux := (inv x hx').1
    have ex := (inv x hx').2
    have dg : ContDiffAt ℂ 2 g (h x) := by
      simpa using (JetHol.differentiableOn_complex_contDiffOn_nat 2 hu hg).contDiffAt
        (hu.mem_nhds ux)
    have hd : ∀ u ∈ U, DifferentiableAt ℝ projPt (g u) := fun u hu' =>
      ((contDiffOn_projPt n).differentiableOn (by decide) _ (hz u hu').1).differentiableAt
        (isOpen_ne.mem_nhds (hz u hu').1)
    have hF : ContinuousOn F U := fun y hy =>
      (hd y hy).continuousAt.comp_continuousWithinAt (hg.continuousOn y hy)
    let a := fun u => eval (g u) Q
    have da : ContDiffAt ℂ 2 a (h x) := (polynomial_v n Q _).comp _ dg
    let q := fun y => ‖a y‖^2 / (∑ i, ‖g y i‖^2)^(m+1)
    have hq' : (f ∘ F) =ᶠ[𝓝 (h x)] q := by
      filter_upwards [hu.mem_nhds ux] with y hy using hf (g y) (hz y hy).1
    have hc' : ContinuousAt (f ∘ F) (h x) := by
      refine ContinuousAt.congr ?_ hq'.symm
      have cv : Continuous (fun z : Fin (n+1) → ℂ => (∑ i, ‖z i‖^2)^(m+1)) := by fun_prop
      exact (da.continuousAt.norm.pow 2).div (cv.continuousAt.comp dg.continuousAt)
        (pow_ne_zero _ (projPt_denom_pos (hz _ ux).1).ne')
    refine ⟨?_, ?_⟩
    · apply (continuousWithinAt_inter (ho.mem_nhds hxo)).mp
      refine (hc'.comp_continuousWithinAt (hh x hx')).congr ?_ ?_
      · intro y hy
        simp only [Function.comp_apply, (inv y hy).2]
      · simp only [Function.comp_apply, ex]
    intro t ht hle
    refine bridge_from_ratio hu ho hx' hF hi hh hl hc' ?_
      (fun _ _ hu' hu'' _ hG T hT => local_rise hu' hu'' hG T hT le_rfl) t ht hle
    intro hfx
    have ha : a (h x) ≠ 0 := by
      intro he
      have hh' : f (F (h x)) = 0 := (hv _ (hz _ ux).1).mpr he
      rw [ex] at hh'
      exact hfx.ne' hh'
    obtain ⟨G,hG,hT,he⟩ := ratioPlane (m:=m) (fun _ h => projPt_smul h)
      (hd _ ux) dg da (hz _ ux).1 ha (hinj _ ux)
    refine ⟨G,hG,hT,?_⟩
    have he' : f x = q (h x) := by rw [← hq'.eq_of_nhds, Function.comp_apply, ex]
    filter_upwards [he,hq'] with y h1 h2
    change f (F y) = q y at h2
    rw [h2,he']
    exact h1
  refine mountain hc hs.2.1 (fun x hx => (aux x hx).1) ?_
    (fun t ht x hx hle => (aux x hx).2 t ht hle)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep x hx
  rw [hf z hz]
  positivity
end
end
end PrescribedSection
end

noncomputable section
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Padding Projection

private lemma irred_finite {m : ℕ} {Y : Set (HSpace m)} (a : ProjAlg m Y) (i : Irred Y)
    {ι : Type} (P : ι → Set (HSpace m)) (h : ∀ j, ProjAlg m (P j)) (s : Finset ι) :
    ProjAlg m (⋃ j ∈ s, P j) ∧
      (Y ⊆ ⋃ j ∈ s, P j → ∃ j, Y ⊆ P j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
    exact ⟨projAlg_empty' _,fun he => False.elim (i.1.ne_empty (Set.eq_empty_of_subset_empty he))⟩
  | @insert j s _ ih =>
    rw [Finset.set_biUnion_insert]
    refine ⟨projAlg_union (h j) ih.1,fun hc => ?_⟩
    rcases irred_union a i (h j) ih.1 hc with g|g
    · exact ⟨j,g⟩
    · exact ih.2 g

theorem smooth_source {A X : Obj} {d t : ℕ} (f : Arrow A X)
    (ch : ChartedProjective A.S t) (onto : f.f '' A.S = X.S) (sm : SmoothProj X.n d X.S) :
    ∃ D ⊆ A.S, SmoothProj A.n d D ∧ f.f '' D = X.S := by
  classical
  obtain ⟨E,sub,k,le,c,e⟩ := f.lower ch (smoothProj_smallSupport sm)
  have eq := e.trans onto
  have de : d = k := le_antisymm
    ((smooth_small_iff sm).mp (by rw [← eq]; exact f.small sub (c.charts.small c.alg))) le
  subst k
  have comp := SmallNerve.isCompact_of_projAlg c.alg
  let I := ↥(connectedComponentIn E '' E)
  letI : Fintype I := (Chow.components_finite c.charts comp).fintype
  have cut (j : I) : j.val ⊆ A.S ∧ SmoothProj A.n d j.val := by
    obtain ⟨x,hx,h⟩ := j.property
    rw [← h]
    exact ⟨(connectedComponentIn_subset _ _).trans sub,Chow.smooth_piece c.charts comp hx⟩
  let P := fun j : I => f.f '' j.val
  have alg (j : I) : ProjAlg X.n (P j) :=
    (f.small (cut j).1 (smoothProj_smallSupport (cut j).2)).1
  have cov : X.S ⊆ ⋃ j ∈ (Finset.univ : Finset I), P j := by
    rw [← eq]
    rintro y ⟨x,hx,rfl⟩
    let j : I := ⟨connectedComponentIn E x,x,hx,rfl⟩
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,x,mem_connectedComponentIn hx,rfl⟩
  obtain ⟨j,h⟩ := (irred_finite sm.1 (Normal.irred sm) P alg _).2 cov
  exact ⟨_,(cut j).1,(cut j).2,Subset.antisymm (f.maps.mono_left (cut j).1).image_subset h⟩

end SmallHodge.Descent
end

noncomputable section
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Padding
open MvPolynomial (eval)

private lemma dominant_component {A X : Obj} (f : Arrow A X)
    (onto : f.f '' A.S = X.S) (irr : Irred X.S) :
    ∃ S ⊆ A.S, ProjAlg A.n S ∧ Irred S ∧ f.f '' S = X.S := by
  let P := fun U : Set A.Space => U ⊆ A.S → X.S ⊆ f.f '' U →
    ∃ S ⊆ A.S, ProjAlg A.n S ∧ Irred S ∧ f.f '' S = X.S
  suffices P A.S from this Subset.rfl onto.ge
  refine irreducible_induction (P := P) ?_ ?_ ?_ A.S A.alg
  · intro _ h
    obtain ⟨x,hx⟩ := irr.1
    obtain ⟨y,hy,_⟩ := h hx
    exact False.elim hy
  · intro U u i sub h
    exact ⟨U,sub,u,i,Subset.antisymm (f.maps.mono_left sub).image_subset h⟩
  intro U V au av hu hv sub h
  rw [image_union] at h
  have su := subset_union_left.trans sub
  have sv := subset_union_right.trans sub
  rcases Projection.irred_union X.alg irr (f.restrict au su).algebraic
      (f.restrict av sv).algebraic h with h'|h'
  · exact hu su h'
  · exact hv sv h'

theorem smooth_dominating (H : Dominates) {A X : Obj} {d : ℕ}
    (f : Arrow A X) (onto : f.f '' A.S = X.S) (sm : SmoothProj X.n d X.S) :
    ∃ (T : Obj) (q : Arrow T A), SmoothProj T.n d T.S ∧ (f.comp q).f '' T.S = X.S := by
  obtain ⟨S,sub,alg,i,e⟩ := dominant_component f onto (Normal.irred sm)
  obtain ⟨B,t,p,ch,ep⟩ := H ⟨A.n,S,alg⟩ i
  let g := ((Arrow.identity A).restrict alg sub).comp p
  have hg : (f.comp g).f '' B.S = X.S := by
    change (f.f ∘ p.f) '' B.S = X.S
    rw [image_comp,ep]
    exact e
  obtain ⟨D,inc,reg,reach⟩ := smooth_source (f.comp g) ch hg sm
  exact ⟨_,g.restrict reg.1 inc,reg,reach⟩

namespace Incidence
variable {n r t : ℕ} {A B : Obj}

def val (F : Fin (r+1) → ConePoly n) (z : HomVec n) : HomVec r :=
  fun i => eval z (F i)

theorem same (F : Fin (r+1) → ConePoly n) (hom : ∀ i, (F i).IsHomogeneous t)
    {z w : HomVec n} (hz : z ≠ 0) (hw : w ≠ 0) (e : projPt z = projPt w)
    (h : val F z ≠ 0) : val F w ≠ 0 ∧ projPt (val F z) = projPt (val F w) := by
  obtain ⟨c,hc,rfl⟩ := Facts.exists_smul_of_projPt_eq hz hw e
  have ev : val F (c • w) = c^t • val F w :=
    funext fun i => Facts.eval_smul (hom i) c w
  rw [ev] at h ⊢
  exact ⟨fun he => h (by rw [he,smul_zero]),projPt_smul _ (pow_ne_zero _ hc)⟩

variable (f : Arrow A B) (p : Arrow A (Branch.ambient r)) (F : Fin (r+1) → ConePoly B.n)

def Respects (a : A.Space) : Prop :=
  ∀ z : HomVec B.n, z ≠ 0 → projPt z = f.f a → val F z ≠ 0 → projPt (val F z) = p.f a

def rel (l : Slots A B) (u : Slots A (Branch.ambient r)) (k : Fin (B.n+1)) (i j : Fin (r+1)) :
    ConePoly A.n :=
  MvPolynomial.X (l k) * (MvPolynomial.rename l (F i) * MvPolynomial.X (u j) -
    MvPolynomial.rename l (F j) * MvPolynomial.X (u i))

lemma rel_hom (hom : ∀ i, (F i).IsHomogeneous t)
    (l : Slots A B) (u : Slots A (Branch.ambient r)) (k i j) :
    (rel (A := A) (B := B) F l u k i j).IsHomogeneous (1+(t+1)) :=
  (MvPolynomial.isHomogeneous_X ℂ _).mul
    (((hom i).rename_isHomogeneous.mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
      ((hom j).rename_isHomogeneous.mul (MvPolynomial.isHomogeneous_X ℂ _)))

lemma rel_iff (hom : ∀ i, (F i).IsHomogeneous t) (w) (hw : w ∈ coneOf A.S) :
    Respects f p F (projPt w) ↔
      ∀ l ∈ f.rows, ∀ u ∈ p.rows, ∀ k i j, eval w (rel (A := A) (B := B) F l u k i j) = 0 := by
  simp only [rel,map_mul,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_rename]
  constructor
  · intro eq l hl u hu k i j
    by_cases a : w ∘ l = 0
    · exact mul_eq_zero_of_left (congrFun a k) _
    apply mul_eq_zero_of_right
    apply sub_eq_zero.mpr
    by_cases b : w ∘ u = 0
    · rw [show w (u j) = 0 from congrFun b j,show w (u i) = 0 from congrFun b i,mul_zero,mul_zero]
    by_cases c : val F (w ∘ l) = 0
    · rw [show eval (w ∘ l) (F i) = 0 from congrFun c i,
          show eval (w ∘ l) (F j) = 0 from congrFun c j,zero_mul,zero_mul]
    exact (diagonal c b).mp ((eq _ a (f.rep _ hw l hl a) c).trans (p.rep _ hw u hu b).symm) i j
  intro h z nz e nv
  obtain ⟨l,hl,a⟩ := f.cover w hw
  obtain ⟨u,hu,b⟩ := p.cover w hw
  obtain ⟨k,hk⟩ := Function.ne_iff.mp a
  obtain ⟨n,e'⟩ := same F hom nz a (e.trans (f.rep _ hw l hl a).symm) nv
  refine e'.trans (Eq.trans ((diagonal n b).mpr ?_) (p.rep _ hw u hu b))
  exact fun i j => sub_eq_zero.mp ((mul_eq_zero.mp (h l hl u hu k i j)).resolve_left hk)

lemma algebraic (hom : ∀ i, (F i).IsHomogeneous t) :
    ProjAlg A.n {x | x ∈ A.S ∧ Respects f p F x} := by
  obtain ⟨G,hG,vG⟩ := A.alg
  let E : Eqns A.n := {q | ∃ l ∈ f.rows, ∃ u ∈ p.rows, ∃ k i j, q = rel (A := A) (B := B) F l u k i j}
  refine ⟨G ∪ E,?_,?_⟩
  · rintro q (h|⟨l,hl,u,hu,k,i,j,rfl⟩)
    · exact hG q h
    exact ⟨_,rel_hom (A := A) (B := B) F hom l u k i j⟩
  intro x
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨w,hw,rfl,hg⟩ := (vG x).mp hx
    refine ⟨w,hw,rfl,?_⟩
    rintro q (hq|⟨l,hl,u,hu,k,i,j,rfl⟩)
    · exact hg q hq
    exact (rel_iff f p F hom w ⟨hw,hx⟩).mp h l hl u hu k i j
  rintro ⟨w,hw,rfl,h⟩
  have hx := (vG _).mpr ⟨w,hw,rfl,fun q hq => h q (.inl hq)⟩
  refine ⟨hx,(rel_iff f p F hom w ⟨hw,hx⟩).mpr ?_⟩
  exact fun l hl u hu k i j => h _ (.inr ⟨l,hl,u,hu,k,i,j,rfl⟩)
end Incidence

theorem smooth_incidence (H : Dominates) {X : Obj} {Z : Set X.Space} {d r t : ℕ}
    (sm : SmoothProj X.n d X.S) (F : Fin (r+1) → ConePoly X.n)
    (hom : ∀ i, (F i).IsHomogeneous t)
    (zero : ∀ z ∈ coneOf X.S, projPt z ∈ Z ↔ ∀ i, eval z (F i) = 0) :
    ∃ (A : Obj) (f : Arrow A X) (p : Arrow A (Branch.ambient r)),
      SmoothProj A.n d A.S ∧ f.f '' A.S = X.S ∧
      ∀ a ∈ A.S, ∀ z : HomVec X.n, z ≠ 0 → projPt z = f.f a → f.f a ∉ Z →
        projPt (fun i => eval z (F i)) = p.f a := by
  classical
  let R := Branch.ambient r
  let f := fst X R
  let p := snd X R
  let I := {a | a ∈ (both X R).S ∧ Incidence.Respects f p F a}
  have sub : I ⊆ (both X R).S := fun _ h => h.1
  have alg : ProjAlg (both X R).n I := Incidence.algebraic f p F hom
  have onto : f.f '' I = X.S := by
    refine Subset.antisymm (f.maps.mono_left sub).image_subset ?_
    intro x hx
    obtain ⟨w,nw,rfl⟩ := rep_of_mem X.alg hx
    let v := Incidence.val F w
    let y : HomVec r := if v = 0 then 1 else v
    have ny : y ≠ 0 := by
      dsimp only [y]
      split
      · exact one_ne_zero
      · assumption
    have hy : projPt y ∈ R.S := ⟨y,ny,rfl⟩
    obtain ⟨a,ha,e,e'⟩ := realize_two (A := X) (B := R) hx hy
    refine ⟨a,⟨ha,?_⟩,e⟩
    intro z nz ez ne
    obtain ⟨nv,eq⟩ := Incidence.same F hom nz nw (ez.trans e) ne
    have ey : y = v := if_neg nv
    exact eq.trans ((congrArg projPt ey.symm).trans e'.symm)
  obtain ⟨A,g,reg,reach⟩ := smooth_dominating H (f.restrict alg sub) onto sm
  refine ⟨A,(f.restrict alg sub).comp g,(p.restrict alg sub).comp g,reg,reach,?_⟩
  intro a ha z nz ez miss
  have h : g.f a ∈ I := g.maps ha
  apply h.2 z nz ez
  intro he
  apply miss
  rw [← ez]
  exact (zero z ⟨nz,ez.symm ▸ ((f.restrict alg sub).comp g).maps ha⟩).mpr (congrFun he)

end SmallHodge.Descent
end

noncomputable section
namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Padding Projection

lemma finite_zero_support {n : ℕ} {Y : Set (HSpace n)} (small : SmallSupport n 0 Y) :
    Y.Finite := by
  obtain ⟨alg,T,avoids⟩ := small
  have a : Avoids Y T := by
    intro z hz he
    obtain ⟨j,hj⟩ := avoids z hz.1 hz.2
    exact hj (congrFun he j)
  apply ((Normal.finite_fiber alg a 1).image projPt).subset
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
  have h : z ∈ coneOf Y := ⟨hz,hx⟩
  have ne : rows T z 0 ≠ 0 := by
    intro e
    apply a z h
    funext i
    rw [Fin.eq_zero i]
    exact e
  refine ⟨(rows T z 0)⁻¹ • z,⟨cone_scale h (inv_ne_zero ne),?_⟩,projPt_smul z (inv_ne_zero ne)⟩
  rw [rows_smul]
  funext i
  rw [Fin.eq_zero i]
  exact inv_mul_cancel₀ ne

theorem cut_infinite {A B : Obj} {d : ℕ} (f : Arrow A B)
    (hs : SmoothProj A.n d A.S) (hd : 2 ≤ d) :
    ∃ Y ⊆ A.S, SmoothProj A.n (d-1) Y ∧ ∀ y ∈ B.S, (f.fibre y).Infinite → y ∈ f.f '' Y := by
  obtain ⟨k,rfl⟩ : ∃ k, d = k+2 := ⟨d-2,by omega⟩
  have cp : ChartedProjective A.S (k+2) := ⟨hs.1,hs.2.1.nonempty,smooth_charts hs⟩
  obtain ⟨L,_,ch,_⟩ := cp.hyperplane
  have c : IsConnected (sectionOf A.S L) :=
    PrescribedSection.divisor_connected hs (SmallNerve.isCompact_of_projAlg hs.1)
      0 (equation L) (homogeneous_equation L)
  refine ⟨sectionOf A.S L,fun _ h => h.1,
    Chow.smooth_of_charts ch.charts (SmallNerve.isCompact_of_projAlg ch.alg) c,?_⟩
  intro y hy inf
  by_contra h
  exact inf (finite_zero_support (f.missed hy h))

end SmallHodge.Descent
end

open OMA.S_wp_hodge_conjecture SmallHodge SmallHodge.Descent SupportDimension
open MvPolynomial Set

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro n d S sm hd Z hZ
  let X : Obj := ⟨n,S,sm.1⟩
  let W : Set X.Space := ⋃ i, Z i
  have sub : W ⊆ X.S := iUnion_subset fun i => (hZ i).1
  have hz : SmallSupport X.n (d-2) W := Padding.small_family fun i => (hZ i).2
  obtain ⟨r,t,F,hom,zero⟩ := choose_base (X := X) sm hd hz sub
  have H : Dominates := dominant_of_analytic (Projection.dominance
    (Branch.sources (Splitting.power_split Normal.Sections.power_bases)))
  obtain ⟨A,f,p,hs,onto,co⟩ := smooth_incidence (X := X) H sm F hom zero
  obtain ⟨Y,inc,sy,hit⟩ := cut_infinite f hs hd
  refine ⟨A.n,Y,sy,f.f,f.maps.mono_left inc,?_,?_⟩
  · intro z nz zy
    obtain ⟨l,hl,nl⟩ := f.cover z ⟨nz,inc zy⟩
    refine ⟨1,fun i => MvPolynomial.X (l i),fun _ => isHomogeneous_X ℂ _,?_,?_⟩
    · simp only [eval_X]
      exact nl
    · intro w nw wy ne
      simp only [eval_X] at ne ⊢
      exact f.rep w ⟨nw,inc wy⟩ l hl ne
  · intro i x hx
    have hw : x ∈ W := mem_iUnion.mpr ⟨i,hx⟩
    exact hit x (sub hw) (exceptional_fibre f p sm hd hz onto F zero co (sub hw) hw)
