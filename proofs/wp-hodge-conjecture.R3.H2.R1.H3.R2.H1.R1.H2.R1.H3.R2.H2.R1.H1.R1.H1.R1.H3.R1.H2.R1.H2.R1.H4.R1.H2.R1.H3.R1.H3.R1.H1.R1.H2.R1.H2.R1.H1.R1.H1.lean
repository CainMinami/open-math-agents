import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @drdedge. Duality and orientation arguments adapted from @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401175
-- Credit: @William7743. Projective elimination and analytic continuation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400606
/-! Generation by rank forms. The nonthin image has a connected top stratum.
On its normal disk, a graded resolution gives a Clifford symbol. Its
finite-difference moments detect the relative class by a frame test.
Duality then converts detection to generation modulo boundaries. -/

/-!
# Injectivity of ordered cap powers on rational singular homology

-- Credit: @drdedge
The boundary and smoothing comparisons needed below are included locally.

The comparison, Lefschetz and chain lemmas are adapted from @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401175
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a97cdc1beae15b09c737cc670f14120008f638f/proofs/wp-hodge-conjecture.R1.H3.R1.H1.R2.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R1.H3.R1.H1.R2.lean
Statement by @Hennyrick. R1 by @AnilAlapati, R1.H3.R1 by Math Nerd
with blueprint by Claude, R1.H3.R1.H1.R2 by @William7743. Some simplex
integration identities are adapted from the solution of
wp-hodge-conjecture.R1.H3.R2.H2.R1.H4 by @William7743.
Additional credits are included with the component arguments.
-/

section
open OMA.S_wp_hodge_conjecture
open Set
open scoped BigOperators

noncomputable section
namespace CapChain

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

theorem map_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : Chain j E →ₗ[ℚ] V} (h : ∀ σ, L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L = M :=
  LinearMap.ext fun c ↦ on_eq _ _ c fun σ _ ↦ h σ

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

lemma split_faces {M : Type} [AddCommMonoid M] (d : t + p = j)
    (f : Fin (j+2) → M) :
    ∑ i, f i =
      (∑ i : Fin (p+1), f ⟨i.val, by omega⟩) +
      (∑ i : Fin (t+1), f ⟨p+i.val+1, by omega⟩) := by
  let e : Fin (p+1) ⊕ Fin (t+1) → Fin (j+2) :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p+i.val+1, by omega⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (i|i) (a|a) h <;>
        simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
        (try simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]) <;> omega
    · intro i
      by_cases h : i.val ≤ p
      · exact ⟨.inl ⟨i.val, by omega⟩, rfl⟩
      · refine ⟨.inr ⟨i.val-p-1, by omega⟩, Fin.ext ?_⟩
        simp only [e,Sum.elim_inr]
        omega
  rw [← Equiv.sum_comp (Equiv.ofBijective e he) f, Fintype.sum_sum_type]
  rfl

section Cap

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

/-- The two blocks of faces and the common face at the cut. -/
lemma cut_faces
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (d : t+p=j) (s : Simplex (j+1) E) :
    (∀ i : Fin (p+1),
      fr p t d (simplexFace s ⟨i.val, by omega⟩) =
        simplexFace (fr (p+1) t (by omega) s) i.castSucc ∧
      bk p t d (simplexFace s ⟨i.val, by omega⟩) = bk (p+1) t (by omega) s) ∧
    (∀ i : Fin (t+1),
      fr p t d (simplexFace s ⟨p+i.val+1, by omega⟩) = fr p (t+1) (by omega) s ∧
      bk p t d (simplexFace s ⟨p+i.val+1, by omega⟩) =
        simplexFace (bk p (t+1) (by omega) s) i.succ) ∧
    simplexFace (fr (p+1) t (by omega) s) (Fin.last (p+1)) = fr p (t+1) (by omega) s ∧
    simplexFace (bk p (t+1) (by omega) s) 0 = bk (p+1) t (by omega) s := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply ContinuousMap.ext
    intro x
    simp only [hf,hb,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 2
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, apply_ite Fin.val] <;>
    split_ifs <;> omega

/-- Alexander–Whitney on the exact singular chains of the statement. -/
lemma cap_boundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ) (c : Chain (j+1) E) :
    C₀ p t d α (boundary j c) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) c +
        (-1:ℚ)^p • boundary t (C₀ p (t+1) (by omega) α c) := by
  suffices he : (C₀ p t d α).comp (boundary j) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) +
        (-1:ℚ)^p • (boundary t).comp (C₀ p (t+1) (by omega) α) from
    DFunLike.congr_fun he c
  apply map_ext
  intro s
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces hf hb d s
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,boundary_atom,
    map_sum,map_smul,hc,Finset.sum_smul,Finset.smul_sum]
  rw [split_faces d,Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := t+1)]
  simp only [hf',hb',Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    pow_zero,one_smul,pow_succ, mul_neg_one, neg_smul, smul_eq_mul,← smul_smul]
  rw [add_assoc,neg_add_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [(hl i).1,(hl i).2]
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hr i).1,(hr i).2, pow_add, mul_smul,smul_neg,smul_neg]
    congr 2
    exact smul_comm _ _ _

lemma single_in {A : Set E} (s : Simplex j E) (h : ∀ x, s x ∈ A) :
    ChainIn A (Finsupp.single s 1) := by
  intro r hr
  by_cases he : r = s
  · exact he.symm ▸ h
  · simp [Ne.symm he] at hr

lemma linear_in {A : Set G} (L : Chain j E →ₗ[ℚ] Chain t G) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → ChainIn A (L (Finsupp.single s 1))) :
    ChainIn A (L c) := by
  rw [← atom_decomp c,map_sum]
  intro r hr x
  by_contra hx
  apply hr
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,Finsupp.smul_apply]
  have he : (L (Finsupp.single s 1)) r = 0 := by
    by_contra hn
    exact hx (h s (Finsupp.mem_support_iff.mp hs) r hn x)
  rw [he,smul_zero]

lemma cap_in
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c) :
    ChainIn A (C₀ p t d α c) := by
  apply linear_in
  intro s h r hr
  rw [hc,Finsupp.smul_apply] at hr
  apply single_in (bk p t d s) _ r (right_ne_zero_of_smul hr)
  rw [hb]
  exact fun x => hs s h _

-- Elementary chain facts from @matthewalbert-tech's R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/reductions/wp-hodge-conjecture.R2.lean#L67-L97 (via LTS Wiki)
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


end Cap
end CapChain
end
end
/-! ## Helpers -/

/-!
The following smooth face and integration identities are adapted
from the reduction wp-hodge-conjecture.R1.H3.R2.H2.R1 by @William7743.
-/
namespace RouteEight.Helpers
open OMA.S_wp_hodge_conjecture
open CapChain (atom_decomp)
open scoped BigOperators
section
variable {j p t n d k : ℕ}

lemma smooth_precompose {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s)
    (f : Fin (p+1) → Fin (j+1)) :
    IsSmoothSimplex (s.comp ⟨_root_.stdSimplex.map f,_root_.stdSimplex.continuous_map _⟩) := by
  obtain ⟨g,dg,eg⟩ := hs
  let a : Param p → Fin (p+1) → ℝ := fun x => Fin.cons (1 - ∑ i, x i) x
  have da (l : ℕ) : ContDiff ℝ l a := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [a,Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
    · simp only [a,Fin.cons_succ]
      exact contDiff_apply ℝ ℝ i
  have ea (x : BarySimplex p) : a (fun i => x.val i.succ) = x.val := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [a,Fin.cons_zero]
      have hx := x.property.2
      rw [Fin.sum_univ_succ] at hx
      linarith
    · simp [a]
  let h : (Fin (p+1) → ℝ) →L[ℝ] (Fin (j+1) → ℝ) :=
    (FunOnFinite.linearMap ℝ ℝ f).toContinuousLinearMap
  let r : Param p → Param j := fun x i => h (a x) i.succ
  have dr (l : ℕ) : ContDiff ℝ l r := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ ℝ i.succ).comp (h.contDiff.comp (da l))
  refine ⟨g ∘ r,fun l => (dg l).comp (dr l),fun x => ?_⟩
  change g (fun i => h (a (fun i => x.val i.succ)) i.succ) =
    s (_root_.stdSimplex.map f x)
  rw [ea]
  exact eg (_root_.stdSimplex.map f x)

lemma smooth_plus {a b : Chain j (HSpace n)} (ha : IsSmoothChain a)
    (hb : IsSmoothChain b) : IsSmoothChain (a+b) := by
  intro s hs
  by_cases h : a s = 0
  · exact hb _ (by simpa only [Finsupp.add_apply,h,zero_add] using hs)
  · exact ha _ h

lemma smooth_times {a : Chain j (HSpace n)} (q : ℚ) (ha : IsSmoothChain a) :
    IsSmoothChain (q • a) := by
  intro s hs
  rw [Finsupp.smul_apply] at hs
  exact ha _ (right_ne_zero_of_smul hs)

lemma period_linear (η : AmbientForm (HSpace n) j) :
    ∃ A : Chain j (HSpace n) →ₗ[ℚ] ℂ,
      (∀ c, A c = period η c) ∧ ∀ s, A (Finsupp.single s 1) = simplexPeriod η s := by
  refine ⟨Finsupp.linearCombination ℚ (simplexPeriod η),?_,?_⟩
  · intro c
    simp only [Finsupp.linearCombination_apply,period,Rat.smul_def]
  · intro s
    rw [Finsupp.linearCombination_single,one_smul]

end

section

variable {j p t n d k : ℕ} {E : Type} [TopologicalSpace E]
variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

variable
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))

include hb hc in
lemma smooth_cap (δ : t+p=j) (M : Chain p (HSpace n) →ₗ[ℚ] ℚ)
    (c : Chain j (HSpace n)) (sc : IsSmoothChain c) :
    IsSmoothChain (C₀ p t δ M c) := by
  classical
  intro s hs
  by_contra bad
  apply hs
  rw [← atom_decomp c,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  rw [map_smul,hc,Finsupp.smul_apply,Finsupp.smul_apply]
  have ne : s ≠ bk p t δ σ := by
    intro e
    apply bad
    rw [e,hb]
    exact smooth_precompose (sc σ (Finsupp.mem_support_iff.mp hσ)) _
  rw [Finsupp.single_eq_of_ne ne,smul_zero,smul_zero]

end
end RouteEight.Helpers


/-! ## BertiniAnalysis -/

/- Euclidean projectors, differentiability and the normal equation adapted from @longvvy
https://github.com/lefttosolve2/open-math-agents/pull/363294 -/
namespace BertiniGeometry

open OMA.S_wp_hodge_conjecture
open Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace

/-- Smoothness order `C^∞` in `WithTop ℕ∞`. -/
abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)
/-! ### Section 1B: Real Euclidean models for `HSpace n` and `HChartSpace d` -/

abbrev EuclIdx (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Bool

abbrev EuclSpace (n : ℕ) := EuclideanSpace ℝ (EuclIdx n)

noncomputable def toEuclLinearEquiv (n : ℕ) : HSpace n ≃ₗ[ℝ] EuclSpace n where
  toFun x := (WithLp.equiv 2 (EuclIdx n → ℝ)).symm fun idx =>
    match idx with
    | (i, j, false) => (x (i, j)).re
    | (i, j, true) => (x (i, j)).im
  invFun y ij := ⟨y.ofLp (ij.1, ij.2, false), y.ofLp (ij.1, ij.2, true)⟩
  map_add' x₁ x₂ := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  map_smul' c x := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  left_inv x := by
    ext ij
    simp
  right_inv y := by
    ext ⟨i, j, b⟩
    cases b <;> simp

noncomputable def toEucl (n : ℕ) : HSpace n ≃L[ℝ] EuclSpace n :=
  (toEuclLinearEquiv n).toContinuousLinearEquiv

abbrev ChartEucl (d : ℕ) := EuclideanSpace ℝ (Fin d × Bool)

noncomputable def toChartEuclLinearEquiv (d : ℕ) : HChartSpace d ≃ₗ[ℝ] ChartEucl d where
  toFun z := (WithLp.equiv 2 (Fin d × Bool → ℝ)).symm fun idx =>
    match idx with
    | (i, false) => (z i).re
    | (i, true) => (z i).im
  invFun y i := ⟨y.ofLp (i, false), y.ofLp (i, true)⟩
  map_add' z₁ z₂ := by
    ext ⟨i, b⟩
    cases b <;> simp
  map_smul' c z := by
    ext ⟨i, b⟩
    cases b <;> simp
  left_inv z := by
    ext i
    simp
  right_inv y := by
    ext ⟨i, b⟩
    cases b <;> simp

noncomputable def toChartEucl (d : ℕ) : HChartSpace d ≃L[ℝ] ChartEucl d :=
  (toChartEuclLinearEquiv d).toContinuousLinearEquiv

/-! ### Section 1C: Properties of `projPt` and compactness of `ProjAlg` -/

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

lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := Metric.sphere 0 1
  let Z0 : Set (Fin (n + 1) → ℂ) := S ∩ ⋂ f ∈ eqs, {w | MvPolynomial.eval w f = 0}
  have hZ0_closed : IsClosed Z0 :=
    Metric.isClosed_sphere.inter (isClosed_biInter fun f _ =>
      isClosed_eq (MvPolynomial.continuous_eval f) continuous_const)
  have hZ0_compact : IsCompact Z0 := (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).of_isClosed_subset
    hZ0_closed Set.inter_subset_left
  have hZ0_ne : ∀ w ∈ Z0, w ≠ 0 := by
    intro w hw h0
    have h1 : ‖w‖ = 1 := by simpa [S, Z0] using hw.1
    rw [h0, norm_zero] at h1
    norm_num at h1
  have himg : projPt '' Z0 = X := by
    ext x
    rw [hmem x]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hZ0_ne w hw, rfl, fun f hf => ?_⟩
      have hwf := hw.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hwf
      exact hwf f hf
    · rintro ⟨z, hz, rfl, heval⟩
      let c : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹
      have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc z⟩
      · simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, c, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        rw [eval_smul he c z, heval f hf, mul_zero]
  rw [← himg]
  exact hZ0_compact.image_of_continuousOn
    ((contDiffOn_projPt n).continuousOn.mono fun w hw => hZ0_ne w hw)

/-! ### Section 1D: Multivariable holomorphic smoothness (`DifferentiableOn ℂ → ContDiffOn ℝ CInf`) -/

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


section TubularNeighborhood

variable {T E : Type*}
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Gram operator `L† ∘ L` for a linear map between finite-dimensional Euclidean spaces. -/
noncomputable def gramOp (L : T →L[ℝ] E) : T →L[ℝ] T :=
  (ContinuousLinearMap.adjoint L).comp L

lemma gramOp_injective {L : T →L[ℝ] E} (hL : Function.Injective L) :
    Function.Injective (gramOp L) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : ⟪gramOp L v, v⟫ = 0 := by rw [hv, inner_zero_left]
  rw [gramOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq] at h0
  have hLv : L v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  exact hL (by simpa using hLv)

lemma gramOp_exists_equiv {L : T →L[ℝ] E} (hL : Function.Injective L) :
    ∃ e : T ≃L[ℝ] T, (e : T →L[ℝ] T) = gramOp L := by
  have hinj : Function.Injective (gramOp L).toLinearMap := gramOp_injective hL
  have hbij : Function.Bijective (gramOp L).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : T ≃L[ℝ] T := (LinearEquiv.ofBijective (gramOp L).toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ E] in
lemma inner_sub_nearest_eq_zero {X' : Set E} {U : Set T} {f : T → E} {y : E} {u : T}
    (hU : IsOpen U) (hu : u ∈ U) (hf : DifferentiableAt ℝ f u)
    (hmaps : ∀ t ∈ U, f t ∈ X')
    (hmin : ∀ q ∈ X', ‖y - f u‖ ≤ ‖y - q‖) (v : T) :
    ⟪y - f u, fderiv ℝ f u v⟫ = 0 := by
  let φ : ℝ → ℝ := fun s => ‖y - f (u + s • v)‖ ^ 2
  have hloc : IsLocalMin φ 0 := by
    have hcont : Continuous (fun s : ℝ => u + s • v) := by fun_prop
    have hmem : (fun s : ℝ => u + s • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hu)
    filter_upwards [hmem] with s hs
    have hle : ‖y - f u‖ ≤ ‖y - f (u + s • v)‖ := hmin _ (hmaps _ hs)
    dsimp [φ]
    simpa [zero_smul, add_zero] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hline : HasDerivAt (fun s : ℝ => y - f (u + s • v)) (-(fderiv ℝ f u v)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => u + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have h2 : HasFDerivAt f (fderiv ℝ f u) ((fun s : ℝ => u + s • v) 0) := by
      simpa using hf.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).const_sub y
  have hφ_deriv : HasDerivAt φ (2 * ⟪y - f u, -(fderiv ℝ f u v)⟫) 0 := by
    have hsq := hline.norm_sq
    simpa [φ, zero_smul, add_zero, real_inner_comm] using hsq
  have h0 : 2 * ⟪y - f u, -(fderiv ℝ f u v)⟫ = 0 := by
    rw [← hφ_deriv.deriv]
    exact hloc.deriv_eq_zero
  rw [inner_neg_right] at h0
  linarith

end TubularNeighborhood
end BertiniGeometry

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

def holRayPath (x v : Fin d → ℂ) (z : ℂ) := x + z • v

lemma holRayPath_deriv (x v : Fin d → ℂ) (z : ℂ) :
    HasDerivAt (holRayPath x v) v z := by
  have h := HasDerivAt.const_add x ((hasDerivAt_id z).smul_const v)
  rw [one_smul] at h
  exact h

lemma hol_iterated_diff (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (hx : x ∈ U)
    (n : ℕ) : DifferentiableAt ℂ (iteratedFDeriv ℂ n f) x :=
  ((differentiableOn_complex_contDiffOn_nat (n+1) op hf).contDiffAt
    (op.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)

theorem ray_jet (op : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z : ℂ} (hz : holRayPath x v z ∈ U) (n : ℕ) :
    iteratedDeriv n (f ∘ holRayPath x v) z =
      iteratedFDeriv ℂ n f (holRayPath x v z) (fun _ => v) := by
  induction n generalizing z with
  | zero => rw [iteratedDeriv_zero,iteratedFDeriv_zero_apply]; rfl
  | succ n ih =>
    have e : iteratedDeriv n (f ∘ holRayPath x v) =ᶠ[𝓝 z]
        fun w => iteratedFDeriv ℂ n f (holRayPath x v w) (fun _ => v) := by
      filter_upwards [(holRayPath_deriv x v z).continuousAt (op.mem_nhds hz)] with w hw
      exact ih hw
    rw [iteratedDeriv_succ,e.deriv_eq,iteratedFDeriv_succ_apply_left]
    let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin d → ℂ) F (fun _ => v)
    have a := (hol_iterated_diff op hf hz n).hasFDerivAt.comp_hasDerivAt z (holRayPath_deriv x v z)
    exact (L.hasFDerivAt.comp_hasDerivAt z a).deriv

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

omit [CompleteSpace F] in
lemma hol_first (pr : 0 < r) (pm : 0 ≤ M)
    (hf : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bd : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) : ‖fderiv ℂ f x‖ ≤ M / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg pm pr.le)
  intro v hv
  have sub : MapsTo (holRayPath x v) (closedBall 0 r) (closedBall x r) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub,holRayPath,add_sub_cancel_left,norm_smul,hv,mul_one]
    rwa [mem_closedBall,dist_zero_right] at hz
  have hd : DifferentiableOn ℂ (f ∘ holRayPath x v) (closedBall 0 r) :=
    fun z hz => ((hf _ (sub hz)).comp z (holRayPath_deriv x v z).differentiableAt).differentiableWithinAt
  have a := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr
    (hd.diffContOnCl_ball Subset.rfl) (fun z hz => bd _ (sub (sphere_subset_closedBall hz)))
  have d := ((hf _ (sub (mem_closedBall_self pr.le))).hasFDerivAt.comp_hasDerivAt 0
    (holRayPath_deriv x v 0)).deriv
  rw [d] at a
  simpa [holRayPath] using a

theorem hol_height (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (pr : 0 < r)
    (pm : 0 ≤ M) (n : ℕ) (sub : closedBall x (n*r) ⊆ U)
    (bd : ∀ y ∈ closedBall x (n*r), ‖f y‖ ≤ M) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ M / r^n := by
  induction n generalizing x with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,div_one]
    exact bd x (mem_closedBall_self (by simp))
  | succ n ih =>
    have incl (y : Fin d → ℂ) (hy : y ∈ closedBall x r) :
        closedBall y (n*r) ⊆ closedBall x ((↑(n+1:ℕ):ℝ)*r) := by
      intro z hz
      rw [mem_closedBall] at hy hz ⊢
      push_cast
      linarith [dist_triangle z y x]
    rw [← norm_fderiv_iteratedFDeriv,pow_succ,div_mul_eq_div_div]
    refine hol_first pr (by positivity) ?_ ?_
    · intro y hy
      exact hol_iterated_diff op hf (sub (incl y hy (mem_closedBall_self (by positivity)))) n
    · intro y hy
      exact ih ((incl y hy).trans sub) (fun z hz => bd z (incl y hy hz))

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

def holCoefficients (f : (Fin d → ℂ) → F) (x : Fin d → ℂ) :
    FormalMultilinearSeries ℂ (Fin d → ℂ) F :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x

theorem hol_sum (op : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (sub : ball x r ⊆ U) (hv : 2 * ‖v‖ < r) :
    HasSum (fun n => holCoefficients f x n (fun _ => v)) (f (x+v)) := by
  have into : MapsTo (holRayPath x v) (closedBall 0 ((2:ℝ≥0):ℝ)) U := by
    intro z hz
    have bz : ‖z‖ ≤ 2 := by simpa [mem_closedBall] using hz
    refine sub ?_
    rw [mem_ball,dist_eq_norm_sub,holRayPath,add_sub_cancel_left,norm_smul]
    exact (mul_le_mul_of_nonneg_right bz (norm_nonneg _)).trans_lt hv
  have hd : DifferentiableOn ℂ (f ∘ holRayPath x v) (closedBall 0 ((2:ℝ≥0):ℝ)) :=
    hf.comp (fun z _ => (holRayPath_deriv x v z).differentiableAt.differentiableWithinAt) into
  have one : (1:ℂ) ∈ eball 0 ((2:ℝ≥0):ENNReal) := by
    rw [Metric.eball_coe]
    norm_num [mem_ball]
  have zero : holRayPath x v 0 ∈ U := into (mem_closedBall_self (by positivity))
  have h := (hd.hasFPowerSeriesOnBall (by norm_num)).hasSum_iteratedFDeriv one
  have eq (n : ℕ) : (iteratedFDeriv ℂ n (f ∘ holRayPath x v) 0) (fun _ => (1:ℂ)) =
      iteratedFDeriv ℂ n f x (fun _ => v) := by
    rw [← iteratedDeriv_eq_iteratedFDeriv,ray_jet op hf zero]
    simp [holRayPath]
  simp_rw [eq] at h
  simpa only [holCoefficients,smul_apply,Function.comp_apply,
    holRayPath,zero_add,one_smul] using h

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

variable {t R M : ℝ} {n : ℕ}

lemma hol_factor (n : ℕ) : (n:ℝ)^n / (n.factorial:ℝ) ≤ (Real.exp 1)^n := by
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) _

lemma hol_estimate (pm : 0 ≤ M) (pr : 0 < R) (pt : 0 ≤ t) (le : t ≤ R / Real.exp 1)
    (n : ℕ) :
    ((n.factorial:ℝ)⁻¹ * (M / (R / n)^n)) * t^n ≤ M := by
  have h : Real.exp 1 * (t / R) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ pr,one_mul,mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp le
  calc
    _ = M * ((n:ℝ)^n / (n.factorial:ℝ)) * (t / R)^n := by
      rw [div_pow,div_pow]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    _ ≤ M * (Real.exp 1)^n * (t / R)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hol_factor n) pm) (by positivity)
    _ = M * (Real.exp 1 * (t / R))^n := by rw [mul_pow,mul_assoc]
    _ ≤ M := mul_le_of_le_one_right pm (pow_le_one₀ (by positivity) h)

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

lemma hol_radius (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (pr : 0 < r)
    (sub : closedBall x r ⊆ U) (pm : 0 ≤ M)
    (bd : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    {t : ℝ≥0} (le : (t:ℝ) ≤ r / Real.exp 1) :
    (t:ENNReal) ≤ (holCoefficients f x).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ M
  intro n
  unfold holCoefficients
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  by_cases hn : n = 0
  · subst n
    simpa [norm_iteratedFDeriv_zero] using bd x (mem_closedBall_self pr.le)
  have pn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (n:ℝ) * (r / n) = r := by field_simp
  have b := hol_height (x:=x) op hf (div_pos pr pn) pm n (by rwa [e]) (by rwa [e])
  refine le_trans ?_ (hol_estimate pm pr t.2 le n)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

theorem hol_analytic (op : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  intro x hx
  obtain ⟨R,pR,s⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  let r := R/2
  have pr : 0 < r := by unfold r; positivity
  have sub : closedBall x r ⊆ U := (closedBall_subset_ball (by unfold r; linarith)).trans s
  obtain ⟨M,b⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hf.continuousOn.mono sub)
  have pm := (norm_nonneg _).trans (b x (mem_closedBall_self pr.le))
  let t : ℝ≥0 := ⟨min (r/2) (r / Real.exp 1),by positivity⟩
  have lo : (t:ℝ) ≤ r / Real.exp 1 := min_le_right _ _
  have pt : 0 < t := NNReal.coe_pos.mp (show 0 < min (r/2) (r / Real.exp 1) by positivity)
  refine ⟨holCoefficients f x,t,hol_radius op hf pr sub pm b lo,by exact_mod_cast pt,?_⟩
  intro v hv
  rw [Metric.eball_coe,mem_ball,dist_zero_right] at hv
  exact hol_sum op hf (ball_subset_closedBall.trans sub) (by
    linarith [show (t:ℝ) ≤ r/2 from min_le_left _ _])

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff RealInnerProductSpace
variable {T E : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : T → E} {u : T} {x : E} {U : Set T} {Y V : Set E}

def normalEq (f : T → E) (z : E × T) :=
  (ContinuousLinearMap.adjoint (fderiv ℝ f z.2)) (f z.2 - z.1)

lemma normalEq_base (f : T → E) (u : T) : normalEq f (f u,u) = 0 := by
  simp [normalEq]

lemma normalEq_nearest (op : IsOpen U) (hu : u ∈ U) (hf : DifferentiableAt ℝ f u)
    (maps : ∀ v ∈ U, f v ∈ Y) (hit : ∀ y ∈ Y, ‖x - f u‖ ≤ ‖x - y‖) :
    normalEq f (x,u) = 0 := by
  apply ext_inner_right ℝ
  intro v
  dsimp only [normalEq]
  rw [ContinuousLinearMap.adjoint_inner_left,inner_zero_left,← neg_sub,inner_neg_left,
    inner_sub_nearest_eq_zero op hu hf maps hit v,neg_zero]

lemma adjoint_field (h : AnalyticAt ℝ f u) (x : E) :
    ContDiffAt ℝ ω (fun z : E × T => ContinuousLinearMap.adjoint (fderiv ℝ f z.2)) (x,u) := by
  have a : ContDiff ℝ ω (fun L : T →L[ℝ] E => ContinuousLinearMap.adjoint L) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := T) (F := E)).toContinuousLinearEquiv.contDiff
  exact a.contDiffAt.comp (x,u) ((h.fderiv.contDiffAt).comp (x,u) contDiffAt_snd)

lemma normalEq_analytic (h : AnalyticAt ℝ f u) (x : E) :
    ContDiffAt ℝ ω (normalEq f) (x,u) :=
  (adjoint_field h x).clm_apply ((h.contDiffAt.comp (x,u) contDiffAt_snd).sub contDiffAt_fst)

lemma normalEq_partial (h : AnalyticAt ℝ f u) :
    (fderiv ℝ (normalEq f) (f u,u)).comp (ContinuousLinearMap.inr ℝ E T) =
      gramOp (fderiv ℝ f u) := by
  have adj := (adjoint_field h (f u)).differentiableAt (by simp)
  have fd := h.differentiableAt.hasFDerivAt.comp (f:=@Prod.snd E T) (f u,u) (hasFDerivAt_snd (𝕜:=ℝ))
  have df := adj.hasFDerivAt.clm_apply (fd.sub hasFDerivAt_fst)
  have eq := congrArg (fun L : (E × T) →L[ℝ] T =>
    L.comp (ContinuousLinearMap.inr ℝ E T)) df.fderiv
  refine eq.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [gramOp]

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {n d : ℕ} {s : Set (HChartSpace d)} {X : Set (HSpace n)}
    {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HSpace n} {u : HChartSpace d}

theorem projective_analytic {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    AnalyticAt ℝ (projPt (n:=n)) z := by
  apply ContDiffAt.analyticAt
  rw [contDiffAt_pi]
  intro i
  have entry (j : Fin (n+1)) : ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).contDiff.contDiffAt
  have gram (j k : Fin (n+1)) :
      ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (entry j).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (entry k))
  have den : ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    ContDiffAt.sum fun j _ => gram j j
  change ContDiffAt ℝ ω (fun a => a i.1 * star (a i.2) / (∑ j, a j * star (a j))) z
  simp_rw [div_eq_mul_inv]
  exact (gram i.1 i.2).mul (den.inv (projPt_denom_ne_zero hz))

theorem chart_analytic (hg : HolLiftInto X s g) :
    AnalyticOnNhd ℝ (fun v => projPt (g v)) s := by
  intro v hv
  have h : AnalyticAt ℝ g v := (hol_analytic hg.1 hg.2.1 v hv).restrictScalars
  exact (projective_analytic (hg.2.2 v hv).1).comp h

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {e : G ≃L[ℝ] E} {X V : Set G} {x : G} {p : G → G}

def minimizes (e : G ≃L[ℝ] E) (X : Set G) (p : G → G) : Prop :=
  ∀ y, p y ∈ X ∧ ∀ z ∈ X, ‖e y - e (p y)‖ ≤ ‖e y - e z‖

lemma minimizes.exists (e : G ≃L[ℝ] E) (co : IsCompact X) (ne : X.Nonempty) :
    ∃ p, minimizes e X p := by
  have h (y : G) : ∃ w ∈ X, ∀ z ∈ X, ‖e y - e w‖ ≤ ‖e y - e z‖ := by
    have c : ContinuousOn (fun z => ‖e y - e z‖) X := by fun_prop
    obtain ⟨w,hw,b⟩ := co.exists_isMinOn ne c
    exact ⟨w,hw,fun z hz => b hz⟩
  choose p hp hmin using h
  exact ⟨p,fun y => ⟨hp y,hmin y⟩⟩

lemma minimizes.fix (h : minimizes e X p) (hx : x ∈ X) : p x = x := by
  have b := (h x).2 x hx
  rw [sub_self,norm_zero] at b
  exact e.injective (sub_eq_zero.mp (norm_le_zero_iff.mp b)).symm

lemma minimizes.limit (h : minimizes e X p) (hx : x ∈ X) : Tendsto p (𝓝 x) (𝓝 x) := by
  have a : Tendsto (fun y => e (p y)) (𝓝 x) (𝓝 (e x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pe
    filter_upwards [e.continuous.continuousAt (ball_mem_nhds (e x) (half_pos pe))] with y hy
    have b : dist (e y) (e (p y)) ≤ dist (e y) (e x) := by
      simpa only [dist_eq_norm_sub] using (h y).2 x hx
    have l : dist (e y) (e x) < ε/2 := hy
    refine lt_of_le_of_lt (dist_triangle (e (p y)) (e y) (e x)) ?_
    rw [dist_comm _ (e y)]
    linarith
  simpa [Function.comp_def] using (e.symm.continuous.continuousAt.tendsto.comp a)

lemma minimizes.inChart (h : minimizes e X p) (hx : x ∈ X) (op : IsOpen V) (hv : x ∈ V) :
    Tendsto p (𝓝 x) (𝓝[X ∩ V] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨h.limit hx,?_⟩
  filter_upwards [(h.limit hx).eventually (op.eventually_mem hv)] with y hy
  exact ⟨(h y).1,hy⟩

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff RealInnerProductSpace
variable {T E : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : T → E} {u : T} {x : E} {U : Set T} {Y V : Set E}

theorem normalEq_solve (h : AnalyticAt ℝ f u) (inj : Function.Injective (fderiv ℝ f u)) :
    ∃ φ : E → T, AnalyticAt ℝ φ (f u) ∧ φ (f u) = u ∧
      ∀ᶠ z in 𝓝 (f u,u), normalEq f z = 0 → φ z.1 = z.2 := by
  have inv : ((fderiv ℝ (normalEq f) (f u,u)).comp
      (ContinuousLinearMap.inr ℝ E T)).IsInvertible := by
    rw [normalEq_partial h]
    exact gramOp_exists_equiv inj
  have a := normalEq_analytic h (f u)
  have p : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨a.implicitFunction p inv,(a.contDiffAt_implicitFunction p inv).analyticAt,
    a.implicitFunction_apply_self p inv,?_⟩
  filter_upwards [a.eventually_apply_eq_iff_implicitFunction p inv] with z hz
  rw [normalEq_base] at hz
  exact hz.mp

theorem normalEq_branch (op : IsOpen U) (hu : u ∈ U) (h : AnalyticOnNhd ℝ f U)
    (inj : Function.Injective (fderiv ℝ f u)) {W : Type} [TopologicalSpace W] {x₀ : W}
    {y : W → E} {v : W → T} (ty : Tendsto y (𝓝 x₀) (𝓝 (f u)))
    (tv : Tendsto v (𝓝 x₀) (𝓝 u))
    (minim : ∀ᶠ x in 𝓝 x₀, ∀ w ∈ U, ‖y x - f (v x)‖ ≤ ‖y x - f w‖) :
    ∃ φ : E → T, AnalyticAt ℝ φ (f u) ∧ φ (f u) = u ∧
      ∀ᶠ x in 𝓝 x₀, φ (y x) = v x := by
  obtain ⟨φ,an,eq,use⟩ := normalEq_solve (h u hu) inj
  refine ⟨φ,an,eq,?_⟩
  filter_upwards [(ty.prodMk_nhds tv).eventually use,tv.eventually (op.eventually_mem hu),
      minim] with z hz hv m
  refine hz (normalEq_nearest (Y:=f '' U) op hv (h _ hv).differentiableAt
    (fun _ hw => mem_image_of_mem _ hw) ?_)
  rintro _ ⟨w,hw,rfl⟩
  exact m w hw

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {T E G F : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → G} {u : F} {x : G} {U : Set F} {X V : Set G}
    {e : G ≃L[ℝ] E} {t : F ≃L[ℝ] T} {p : G → G} {b : G → F}

def transportChart (e : G ≃L[ℝ] E) (t : F ≃L[ℝ] T) (f : F → G) (v : T) := e (f (t.symm v))

theorem transportChart.analytic (e : G ≃L[ℝ] E) (t : F ≃L[ℝ] T)
    (h : AnalyticOnNhd ℝ f U) : AnalyticOnNhd ℝ (transportChart e t f) (t.symm ⁻¹' U) := by
  intro v hv
  exact (e.analyticAt _).comp ((h _ hv).comp (t.symm.analyticAt v))

theorem transportChart.immersion (e : G ≃L[ℝ] E) (t : F ≃L[ℝ] T)
    (h : DifferentiableAt ℝ f u) (inj : Function.Injective (fderiv ℝ f u)) :
    Function.Injective (fderiv ℝ (transportChart e t f) (t u)) := by
  have der : HasFDerivAt f (fderiv ℝ f u) (t.symm (t u)) := by
    rw [t.symm_apply_apply]
    exact h.hasFDerivAt
  have a := (e.hasFDerivAt.comp (t.symm (t u)) der).comp (t u) t.symm.hasFDerivAt
  change Function.Injective (fderiv ℝ ((e ∘ f) ∘ t.symm) (t u))
  rw [a.fderiv]
  exact (e.injective.comp inj).comp t.symm.injective

omit [NormedSpace ℝ F] in
theorem minimizes.chartLimit (h : minimizes e X p) (hx : x ∈ X)
    (op : IsOpen V) (hv : x ∈ V) (im : f '' U = X ∩ V) (inv : ∀ v ∈ U, b (f v) = v)
    (cont : ContinuousOn b (X ∩ V)) :
    Tendsto (fun y => b (p y)) (𝓝 x) (𝓝 (b x)) ∧
    ∀ᶠ y in 𝓝 x, b (p y) ∈ U ∧ f (b (p y)) = p y ∧
       ∀ v ∈ U, ‖e y - e (f (b (p y)))‖ ≤ ‖e y - e (f v)‖ := by
  have a := h.inChart hx op hv
  refine ⟨(cont x ⟨hx,hv⟩).tendsto.comp a,?_⟩
  filter_upwards [a.eventually self_mem_nhdsWithin] with y hy
  obtain ⟨w,hw,eq⟩ := (show p y ∈ f '' U from im.symm ▸ hy)
  have ee := (congrArg b eq).symm.trans (inv w hw)
  rw [ee]
  refine ⟨hw,eq,?_⟩
  intro v hv
  rw [eq]
  exact (h y).2 _ (show f v ∈ X ∩ V by rw [← im]; exact mem_image_of_mem f hv).1

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {T E G F : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → G} {u : F} {x : G} {U : Set F} {X V : Set G}
    {e : G ≃L[ℝ] E} {t : F ≃L[ℝ] T} {p : G → G} {b : G → F}

theorem minimizes.implicitChart (t : F ≃L[ℝ] T)
    (h : minimizes e X p) (op : IsOpen V) (hu : u ∈ U) (ou : IsOpen U)
    (im : f '' U = X ∩ V) (inv : ∀ v ∈ U, b (f v) = v)
    (cont : ContinuousOn b (X ∩ V)) (af : AnalyticOnNhd ℝ f U)
    (inj : Function.Injective (fderiv ℝ f u)) :
    ∃ ψ : G → F, AnalyticAt ℝ ψ (f u) ∧ ψ (f u) = u ∧
      p =ᶠ[𝓝 (f u)] f ∘ ψ := by
  have hx : f u ∈ X ∩ V := by rw [← im]; exact mem_image_of_mem _ hu
  obtain ⟨lim,close⟩ := h.chartLimit hx.1 op hx.2 im inv cont
  rw [inv u hu] at lim
  let z := transportChart e t f
  have a : z (t u) = e (f u) := by simp [z,transportChart]
  have ty : Tendsto e (𝓝 (f u)) (𝓝 (z (t u))) := by
    rw [a]
    exact e.continuous.continuousAt.tendsto
  have tv : Tendsto (fun y => t (b (p y))) (𝓝 (f u)) (𝓝 (t u)) :=
    t.continuous.continuousAt.tendsto.comp lim
  have htu : t u ∈ t.symm ⁻¹' U := by simpa using hu
  have m : ∀ᶠ y in 𝓝 (f u), ∀ w ∈ t.symm ⁻¹' U,
      ‖e y - z (t (b (p y)))‖ ≤ ‖e y - z w‖ := by
    filter_upwards [close] with y hy
    intro w hw
    simpa only [z,transportChart,t.symm_apply_apply] using hy.2.2 (t.symm w) hw
  obtain ⟨φ,an,eq,loc⟩ := normalEq_branch (ou.preimage t.symm.continuous) htu
    (transportChart.analytic e t af)
    (transportChart.immersion e t (af u hu).differentiableAt inj) ty tv m
  change transportChart e t f (t u) = e (f u) at a
  rw [a] at an eq
  refine ⟨fun y => t.symm (φ (e y)),(t.symm.analyticAt _).comp (an.comp (e.analyticAt _)),?_,?_⟩
  · exact (congrArg t.symm eq).trans (t.symm_apply_apply _)
  filter_upwards [close,loc] with y hy l
  simp only [Function.comp_apply,l,t.symm_apply_apply]
  exact hy.2.1.symm

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {n d : ℕ} {s : Set (HChartSpace d)} {X : Set (HSpace n)}
    {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HSpace n} {u : HChartSpace d}

variable {p : HSpace n → HSpace n} {m : ℕ} {α : AmbientForm (HSpace n) m}

def localFactor (X : Set (HSpace n)) (d : ℕ) (p : HSpace n → HSpace n) (x : HSpace n) : Prop :=
  ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ))
    (ψ : HSpace n → HChartSpace d), HolLiftInto X U g ∧ ψ x ∈ U ∧ AnalyticAt ℝ ψ x ∧
      p =ᶠ[𝓝 x] (fun z => projPt (g z)) ∘ ψ

lemma localFactor.openness (X : Set (HSpace n)) (d : ℕ) (p : HSpace n → HSpace n) :
    IsOpen {x | localFactor X d p x} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨U,g,ψ,hg,hx,hψ,eq⟩
  filter_upwards [hψ.eventually_analyticAt,hψ.continuousAt.eventually (hg.1.eventually_mem hx),
    eq.eventuallyEq_nhds] with y ha hy he
  exact ⟨U,g,ψ,hg,hy,ha,he⟩

lemma localFactor.analytic (h : localFactor X d p x) : AnalyticAt ℝ p x := by
  obtain ⟨U,g,ψ,hg,hx,hψ,eq⟩ := h
  exact ((chart_analytic hg _ hx).comp hψ).congr eq.symm

lemma localFactor.maps (h : localFactor X d p x) : p x ∈ X := by
  obtain ⟨U,g,ψ,hg,hx,hψ,eq⟩ := h
  rw [eq.self_of_nhds]
  exact (hg.2.2 _ hx).2

theorem minimizes.localFactor (sm : SmoothProj n d X) (h : minimizes (toEucl n) X p)
    (hx : x ∈ X) : localFactor X d p x := by
  obtain ⟨U,V,g,b,hg,op,xv,im,c,inv,inj⟩ := sm.2.2 x hx
  obtain ⟨u,hu,e⟩ := (show x ∈ (fun z => projPt (g z)) '' U by rw [im]; exact ⟨hx,xv⟩)
  obtain ⟨ψ,a,w,eq⟩ := h.implicitChart (toChartEucl d) op hu hg.1 im inv c
    (chart_analytic hg) (inj u hu)
  change projPt (g u) = x at e
  subst x
  exact ⟨U,g,ψ,hg,w.symm ▸ hu,a,eq⟩

end
end RouteEight.TaylorRead

/-! ## BertiniMorse -/

namespace RouteEight.Nets
noncomputable section
open Set

variable {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Param (d : ℕ) := Fin d → ℝ

def cover (j : ℕ) (Y : Set E) (K : ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ T : Finset E, T.card ≤ K*b^j ∧
    ∀ x ∈ Y, ∃ y ∈ T, dist x y ≤ (b:ℝ)⁻¹

lemma floor_cell {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (N : ℕ) (hn : 0 < N) :
    ∃ i : Fin (N+1), (i.val:ℝ) / N ∈ Set.Icc (0:ℝ) 1 ∧
        dist x ((i.val:ℝ)/N) ≤ (N:ℝ)⁻¹ := by
  let a := ⌊x*N⌋₊
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have up : x*N ≤ (N:ℝ) := mul_le_of_le_one_left np.le hx.2
  have le : a ≤ N := Nat.floor_le_of_le up
  have lo : (a:ℝ) ≤ x*N := Nat.floor_le (mul_nonneg hx.1 np.le)
  have below := (div_le_iff₀ np).mpr lo
  refine ⟨⟨a,Nat.lt_succ_of_le le⟩,⟨div_nonneg (Nat.cast_nonneg _) np.le,
    below.trans hx.2⟩,?_⟩
  change dist x ((a:ℝ)/N) ≤ _
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr below),← one_div,
    sub_le_iff_le_add,← add_div,le_div_iff₀ np]
  rw [add_comm]
  exact (Nat.lt_floor_add_one (x*N)).le

lemma cube_net (j N : ℕ) (hn : 0 < N) :
    ∃ A : Finset (Param j), A.card ≤ (N+1)^j ∧
      ∀ x ∈ Set.Icc (0:Param j) 1, ∃ y ∈ A, y ∈ Set.Icc (0:Param j) 1 ∧
          dist x y ≤ (N:ℝ)⁻¹ := by
  classical
  let F : (Fin j → Fin (N+1)) → Param j :=
    fun i l => ((i l).val:ℝ) / N
  refine ⟨Finset.univ.image F,Finset.card_image_le.trans ?_,?_⟩
  · simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,le_refl]
  · intro x hx
    choose i hi hd using (fun l => floor_cell (x := x l) ⟨hx.1 l,hx.2 l⟩ N hn)
    exact ⟨F i, Finset.mem_image_of_mem F (Finset.mem_univ i),
      ⟨fun l => (hi l).1, fun l => (hi l).2⟩,
      (dist_pi_le_iff (inv_nonneg.mpr (Nat.cast_nonneg _))).mpr hd⟩

lemma smooth_cover (g : Param j → E) (hg : ContDiff ℝ 1 g) :
    ∃ K, cover j (g '' Set.Icc (0:Param j) 1) K := by
  classical
  let D := Icc (0:Param j) 1
  have compact : IsCompact D := isCompact_Icc
  have cv : Convex ℝ D := convex_Icc _ _
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 M)
  have kp : 0 < (K:ℝ) := (le_max_left _ _).trans_lt hK
  have kn : 0 < K := by exact_mod_cast kp
  have bnd (x) (hx : x ∈ D) : ‖fderiv ℝ g x‖ ≤ (K : ℝ) :=
    (hM x hx).trans ((le_max_right _ _).trans hK.le)
  refine ⟨(K+1)^j,?_⟩
  intro b hb
  obtain ⟨A,hA,hd⟩ := cube_net j (K*b) (Nat.mul_pos kn hb)
  refine ⟨A.image g,?_,?_⟩
  · apply Finset.card_image_le.trans
    apply hA.trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_left hb _) _
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,dy,xy⟩ := hd x hx
    refine ⟨g y,Finset.mem_image_of_mem g hy,?_⟩
    have e := cv.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (hg.differentiable one_ne_zero) u) bnd dy hx
    rw [← dist_eq_norm,← dist_eq_norm] at e
    refine e.trans ((mul_le_mul_of_nonneg_left xy kp.le).trans ?_)
    rw [Nat.cast_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ kp.ne',one_mul]

end
end RouteEight.Nets
namespace RouteEight.Mask
open Set
variable {E : Type} [NormedAddCommGroup E] {j C : ℕ}
lemma product_cover {F : Type} [NormedAddCommGroup F] {X : Set E} {W : Set F} {D b : ℕ}
    (hx : Nets.cover j X C) (hw : Nets.cover b W D) :
    Nets.cover (j+b) (X ×ˢ W) (C*D) := by
  classical
  intro s pos
  obtain ⟨T,t,xt⟩ := hx s pos
  obtain ⟨A,a,wa⟩ := hw s pos
  refine ⟨T ×ˢ A,?_,?_⟩
  · rw [Finset.card_product,pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul t a
  intro x h
  obtain ⟨y,hy,cy⟩ := xt x.1 h.1
  obtain ⟨z,hz,cz⟩ := wa x.2 h.2
  exact ⟨(y,z),Finset.mem_product.mpr ⟨hy,hz⟩,by rw [Prod.dist_eq]; exact max_le cy cz⟩

end RouteEight.Mask

namespace RouteEight.Nets
noncomputable section
open scoped ENNReal NNReal
open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology
variable {E : Type} [NormedAddCommGroup E] {C : Set E} {j K : ℕ}

lemma cancellation (K j : ℕ) {b : ℕ} (hb : 0 < b) :
    (↑(K * b ^ j) : ℝ≥0∞) * (ENNReal.ofReal (2 * (b:ℝ)⁻¹)) ^ j =
      ENNReal.ofReal ((K:ℝ) * 2 ^ j) := by
  have hb' : (b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,← mul_pow,mul_left_comm,mul_inv_cancel₀ hb',mul_one]

/-- The actual finite net bound in the point-cloud proofs implies finite
Hausdorff measure at the stated dimension, including dimension zero. -/
theorem dimension (h : cover j C K) : dimH C ≤ (j:ℝ≥0∞) := by
  classical
  borelize E
  choose A cnt approx using (fun n : ℕ => h (n+1) (Nat.succ_pos n))
  let r : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (2 * (↑(n+1):ℝ)⁻¹)
  let t : (n : ℕ) → ↥(A n) → Set E := fun n a => closedBall a.val (↑(n+1):ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝 0) := by
    have lim := ENNReal.tendsto_ofReal
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2)
    simpa only [r,one_div,Nat.cast_add,Nat.cast_one,mul_zero,ENNReal.ofReal_zero] using lim
  have ht (n : ℕ) (a : ↥(A n)) : ediam (t n a) ≤ r n := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    rw [two_mul]
    exact (dist_triangle_right x y a.val).trans
      (add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy))
  have hc (n : ℕ) : C ⊆ ⋃ a, t n a := by
    intro x hx
    obtain ⟨a,ha,close⟩ := approx n x hx
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,mem_closedBall.mpr close⟩
  have bd (n : ℕ) :
      (∑ i, ediam (t n i) ^ (j:ℝ)) ≤ ENNReal.ofReal ((K:ℝ)*2^j) := by
    calc
      _ ≤ ∑ _i : ↥(A n), r n ^ j := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [ENNReal.rpow_natCast]
        exact pow_le_pow_left' (ht n i) _
      _ = (↑(A n).card:ℝ≥0∞) * r n ^ j := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      _ ≤ (↑(K*(n+1)^j):ℝ≥0∞) * r n ^ j :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cnt n)) bot_le
      _ = _ := cancellation _ _ (Nat.succ_pos _)
  rw [← ENNReal.coe_natCast]
  apply dimH_le_of_hausdorffMeasure_ne_top
  rw [NNReal.coe_natCast]
  have estimate := hausdorffMeasure_le_liminf_sum (j:ℝ) C r hr t
    (Eventually.of_forall ht) (Eventually.of_forall hc)
  have limit := liminf_le_liminf (f:=atTop) (Eventually.of_forall bd)
  rw [liminf_const] at limit
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (estimate.trans limit)

end
end RouteEight.Nets

namespace RouteEight.Nets
noncomputable section
open scoped ENNReal
open Set Module OMA.S_wp_hodge_conjecture
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {C : Set E} {j K : ℕ}

lemma parameter_cover (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ D : ℕ → Set F, univ = ⋃ b, D b ∧ ∀ b, ∃ K, cover (finrank ℝ F) (D b) K := by
  let m := finrank ℝ F
  let e : F ≃L[ℝ] Param m := ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm
  let f : ℕ → Param m → F := fun b u => e.symm (fun i => 2*(b:ℝ)*u i - b)
  refine ⟨fun b => f b '' Icc 0 1,?_,?_⟩
  · symm
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨b,hb⟩ := exists_nat_gt ‖e y‖
    have bp : (0:ℝ) < b := (norm_nonneg _).trans_lt hb
    let u := fun i => (e y i + (b:ℝ))/(2*b)
    have lowup (i) := abs_lt.mp (show |e y i| < (b:ℝ) by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (e y) i).trans_lt hb)
    refine Set.mem_iUnion.mpr ⟨b,u,⟨?_,?_⟩,?_⟩
    · intro i
      exact div_nonneg (by linarith [(lowup i).1]) (by positivity)
    · intro i
      exact (div_le_iff₀ (by positivity : (0:ℝ) < 2*b)).mpr (by
        change e y i + (b:ℝ) ≤ 1 * _
        linarith [(lowup i).2])
    · have sides : (fun i => 2*(b:ℝ)*u i - b) = e y := by
        funext i
        unfold u
        rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*b ≠ 0),add_sub_cancel_right]
      unfold f
      rw [sides,e.symm_apply_apply]
  · intro b
    apply smooth_cover
    unfold f
    exact e.symm.contDiff.comp (by apply contDiff_pi.mpr; intro i; fun_prop)

/-- Simultaneous avoidance is available even if the compactum is
not given by smooth parametrizations. -/
theorem family_dimension (h : cover j C K) {f : E × F → G} (sm : ContDiff ℝ 1 f) :
    dimH (f '' (C ×ˢ univ)) ≤ (↑(j+finrank ℝ F):ℝ≥0∞) := by
  apply (sm.contDiffOn.dimH_image_le convex_univ (subset_univ _)).trans
  obtain ⟨D,eq,cov⟩ := parameter_cover F
  rw [eq,Set.prod_iUnion,dimH_iUnion]
  apply iSup_le
  intro b
  obtain ⟨L,hL⟩ := cov b
  exact dimension (RouteEight.Mask.product_cover h hL)

end
end RouteEight.Nets

namespace RouteEight.Nets
noncomputable section
open scoped Classical ENNReal
open Set Module Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {j k a : ℕ} {X : Set E} {Y : Set F}

/-- Covered by countably many pieces with controlled covering numbers.
The constants are allowed to depend on the piece. -/
def Thin (j : ℕ) (X : Set E) :=
  ∃ (I : Type) (_ : Countable I) (U : I → Set E),
    X ⊆ ⋃ i, U i ∧ ∀ i, ∃ K, cover j (U i) K

theorem cover.thin (c : cover j X a) : Thin j X :=
  ⟨Unit,inferInstance,fun _ => X,fun _ hx => mem_iUnion.mpr ⟨(),hx⟩,fun _ => ⟨a,c⟩⟩

theorem Thin.mono (h : Thin j X) {Z : Set E} (sub : Z ⊆ X) : Thin j Z := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  exact ⟨I,ci,U,sub.trans hU,t⟩

theorem Thin.increase (h : Thin j X) (le : j ≤ k) : Thin k X := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  refine ⟨I,ci,U,hU,?_⟩
  intro i
  obtain ⟨K,c⟩ := t i
  refine ⟨K,?_⟩
  intro b hb
  obtain ⟨S,hs,d⟩ := c b hb
  exact ⟨S,hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb le)),d⟩

theorem thin_union {I : Type} [Countable I] (U : I → Set E) (h : ∀ i, Thin j (U i)) :
    Thin j (⋃ i, U i) := by
  choose A ca V sub cov using h
  let _ : ∀ i, Countable (A i) := ca
  refine ⟨Sigma A,inferInstance,fun u => V u.1 u.2,?_,fun u => cov u.1 u.2⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp (sub i hi)
  exact mem_iUnion.mpr ⟨⟨i,a⟩,ha⟩

theorem Thin.product (h : Thin j X) (g : Thin k Y) : Thin (j+k) (X ×ˢ Y) := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  obtain ⟨L,cl,V,hV,p⟩ := g
  refine ⟨I × L,inferInstance,fun u => U u.1 ×ˢ V u.2,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hU hx.1)
    obtain ⟨l,hl⟩ := mem_iUnion.mp (hV hx.2)
    exact mem_iUnion.mpr ⟨(i,l),hi,hl⟩
  intro u
  obtain ⟨b,hb⟩ := t u.1
  obtain ⟨c,hc⟩ := p u.2
  exact ⟨b*c,Mask.product_cover hb hc⟩

theorem Thin.dim (h : Thin j X) : dimH X ≤ (j:ℝ≥0∞) := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  apply (dimH_mono hU).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro i
  obtain ⟨K,c⟩ := t i
  exact dimension c

theorem thin_space (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Thin (finrank ℝ E) (univ : Set E) := by
  obtain ⟨U,eq,c⟩ := parameter_cover E
  exact ⟨ℕ,inferInstance,U,eq.le,c⟩

end
end RouteEight.Nets

namespace RouteEight.Nets
noncomputable section
open scoped Classical
open Set Filter Topology
variable {E F U : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {j k a : ℕ} {S : Set U} {X : Set E} {f : U → E} {g : U → F}
    {L : ℝ}

lemma cover.transport (cov : cover j (f '' S) a)
    (l : 0 ≤ L) (t : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ L * dist (f x) (f y)) :
    ∃ K, cover j (g '' S) K := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*L)
  have pm : 0 < (M:ℝ) := by linarith
  have pm' : 0 < M := Nat.cast_pos.mp pm
  refine ⟨a * M^j,?_⟩
  intro b pb
  obtain ⟨T,card,near⟩ := cov (M*b) (Nat.mul_pos pm' pb)
  let r := ((M*b:ℕ):ℝ)⁻¹
  let P := fun y x => x ∈ S ∧ dist (f x) y ≤ r
  let h := fun y => if e : ∃ x, P y x then g (Classical.choose e) else 0
  refine ⟨T.image h,Finset.card_image_le.trans (card.trans ?_),?_⟩
  · rw [mul_pow,mul_assoc]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,dy⟩ := near (f x) (mem_image_of_mem _ hx)
  have e : ∃ z, P y z := ⟨x,hx,dy⟩
  obtain ⟨hz,dz⟩ := Classical.choose_spec e
  refine ⟨h y,Finset.mem_image_of_mem _ hy,?_⟩
  rw [show h y = g (Classical.choose e) from dif_pos e]
  apply le_trans (t _ hx _ hz)
  have d := (dist_triangle_right (f x) (f (Classical.choose e)) y).trans (add_le_add dy dz)
  apply le_trans (mul_le_mul_of_nonneg_left d l)
  change L * (r + r) ≤ (b:ℝ)⁻¹
  calc
    _ = (2*L)*r := by ring
    _ ≤ (M:ℝ)*r := mul_le_mul_of_nonneg_right hM.le (by unfold r; positivity)
    _ = _ := by unfold r; rw [Nat.cast_mul,mul_inv]; field_simp

theorem Thin.transport (cov : Thin j (f '' S))
    (l : 0 ≤ L) (t : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ L * dist (f x) (f y)) :
    Thin j (g '' S) := by
  obtain ⟨I,ci,V,sub,c⟩ := cov
  let D := fun i => S ∩ f ⁻¹' V i
  refine ⟨I,ci,fun i => g '' D i,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub (mem_image_of_mem _ hx))
    exact mem_iUnion.mpr ⟨i,x,⟨hx,hi⟩,rfl⟩
  intro i
  obtain ⟨K,hK⟩ := c i
  have sm : cover j (f '' D i) K := by
    intro b pb
    obtain ⟨T,hT,near⟩ := hK b pb
    exact ⟨T,hT,fun _ ⟨x,hx,eq⟩ => eq ▸ near _ hx.2⟩
  exact sm.transport l (fun x hx y hy => t _ hx.1 _ hy.1)

lemma thin_local_image {f : E → F} [SecondCountableTopology E]
    (loc : ∀ x ∈ X, ∃ V ∈ 𝓝 x, Thin j (f '' (X ∩ V))) : Thin j (f '' X) := by
  choose V hV t using fun x : X => loc x x.property
  have sub : X ⊆ ⋃ u : X, interior (V u) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hV ⟨x,hx⟩)⟩
  obtain ⟨T,ct,cover⟩ := (HereditarilyLindelofSpace.isLindelof X).elim_countable_subcover
    _ (fun _ => isOpen_interior) sub
  let _ := ct.to_subtype
  apply (thin_union (fun u : T => f '' (X ∩ V u.val)) (fun u => t u.val)).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,h⟩ := mem_iUnion₂.mp (cover hx)
  exact mem_iUnion.mpr ⟨⟨u,hu⟩,x,⟨hx,interior_subset h⟩,rfl⟩

lemma thin_local [SecondCountableTopology E]
    (loc : ∀ x ∈ X, ∃ V ∈ 𝓝 x, Thin j (X ∩ V)) : Thin j X := by
  simpa only [image_id] using thin_local_image (f:=id) (j:=j) (X:=X) (by simpa only [image_id])

end
end RouteEight.Nets

namespace RouteEight.Nets
noncomputable section
open scoped Classical NNReal
open Set Filter Topology
variable {𝕂 E F : Type} [RCLike 𝕂] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕂 E] [NormedSpace 𝕂 F]
    {j k : ℕ} {X : Set E} {Y : Set F} {f : E → F}

omit [RCLike 𝕂] [NormedSpace 𝕂 E] [NormedSpace 𝕂 F] in
lemma Thin.image {L : ℝ≥0} (h : Thin j X) (t : LipschitzOnWith L f X) : Thin j (f '' X) := by
  have hi : Thin j (id '' X) := by simpa using h
  exact hi.transport L.coe_nonneg t.dist_le_mul

theorem Thin.smooth [SecondCountableTopology E] (h : Thin j X)
    (t : ∀ x ∈ X, ContDiffAt 𝕂 1 f x) : Thin j (f '' X) := by
  apply thin_local_image
  intro x hx
  obtain ⟨L,V,hV,l⟩ := (t x hx).exists_lipschitzOnWith
  exact ⟨V,hV,(h.mono inter_subset_left).image (l.mono inter_subset_right)⟩

theorem local_lower [FiniteDimensional 𝕂 E] {g : E → E} {x : E}
    (d : ContDiffAt 𝕂 1 g x) (inj : Function.Injective (fderiv 𝕂 g x)) :
    ∃ V ∈ 𝓝 x, ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ L * dist (g y) (g z) := by
  let A : E ≃L[𝕂] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv 𝕂 g x).toLinearMap inj).toContinuousLinearEquiv
  have h : HasStrictFDerivAt g (A : E →L[𝕂] E) x := d.hasStrictFDerivAt one_ne_zero
  rcases subsingleton_or_nontrivial E with sub|nontriv
  · exact ⟨univ,univ_mem,0,le_rfl,fun y _ z _ => by rw [sub.elim y z,dist_self,zero_mul]⟩
  obtain ⟨c,pc,le⟩ := exists_between (inv_pos.mpr A.nnnorm_symm_pos)
  obtain ⟨V,hV,a⟩ := h.approximates_deriv_on_nhds (Or.inr pc)
  let K : ℝ≥0 := (‖(A.symm : E →L[𝕂] E)‖₊⁻¹ - c)⁻¹
  have t : AntilipschitzWith K (V.domRestrict g) := a.antilipschitz (Or.inr le)
  exact ⟨V,hV,K,K.coe_nonneg,fun y hy z hz => t.le_mul_dist ⟨y,hy⟩ ⟨z,hz⟩⟩

theorem Thin.pull [FiniteDimensional 𝕂 E] [SecondCountableTopology E] {g : E → E}
    (h : Thin j (g '' X)) (reg : ∀ x ∈ X,
      ContDiffAt 𝕂 1 g x ∧ Function.Injective (fderiv 𝕂 g x)) : Thin j X := by
  apply thin_local
  intro x hx
  obtain ⟨V,hV,L,p,t⟩ := local_lower (reg x hx).1 (reg x hx).2
  have sub : Thin j (g '' (X ∩ V)) := h.mono (image_mono inter_subset_left)
  refine ⟨V,hV,?_⟩
  simpa only [image_id] using sub.transport (g:=id) p (fun y hy z hz => t y hy.2 z hz.2)

end
end RouteEight.Nets

/-! ## BertiniTop -/

/-!
# A nonzero top cycle for a smooth projective section
Credit to @William7743 for the fundamental cycle argument
https://github.com/lefttosolve2/open-math-agents/blob/e60c83cdb21abe8325079aff306d774a0a2c48eb/proofs/wp-hodge-conjecture.R2.H1.R2.H2.R1.H1.lean
and to @matthewalbert-tech for the elementary projector and barycenter identities
https://github.com/lefttosolve2/open-math-agents/blob/e60c83cdb21abe8325079aff306d774a0a2c48eb/reductions/wp-hodge-conjecture.R2.lean
The word boundary below uses the direct cone argument in the same source.
The ambient compactness, local orientation and excision arguments are reused.
-/
namespace CycleSources
open OMA.S_wp_hodge_conjecture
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

theorem baryZero_eq (t t' : BarySimplex 0) : t = t' := by
  have : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact Subsingleton.elim t t'

end CycleSources

/-!
# Existence of a rational top cycle in the projector model

Credit: @William7743. Original statement by @Hennyrick. Uses R2 by
@matthewalbert-tech and the two potential reductions by @William7743.
This reuses @William7743's singular-chain tools from R2.H1.R2.H3 and
the compact gluing argument from the companion cap surjectivity proof. Earlier sources are identified below. For the
general orientation theorem see Hatcher, Algebraic Topology, section 3.3,
https://pi.math.cornell.edu/~hatcher/AT/AT.pdf .

We first construct a nonzero relative cycle at the origin. Cutting a
putative filling one dimension higher recovers a filling in the previous
dimension. The base obstruction is the augmentation on a pair of
disjoint half spaces.

For a chart, stamp this class at a point after centering its coordinates.
Excision makes a representative in the available domain. A small change
of the center leaves the local class unchanged, using straight prisms
on the boundary. On an overlap, compare the two centered coordinates
after shrinking the representative. Differentiability gives a straight
homotopy to the derivative avoiding the puncture. A complex linear
isomorphism acts trivially because the complex interpolation is singular
at only finitely many parameters and their complement is connected.

The inverse coordinate functions in SmoothProj are only required to
be continuous. To prove complex differentiability of transitions we
normalize a common homogeneous coordinate. The derivative of each
normalized lift is injective by the real rank condition on the projector.
A linear left inverse of this derivative and the pointwise chain rule
give the complex derivative of the transition. Reversing the two charts
proves injectivity. Finally glue the compatible normalized local classes
over the compact set and detect nonvanishing at one point.
-/

section

/-!
The following support, subdivision, and word homotopy arguments
are taken from my proofs of R1.H3.R1.H1.R1.H2 and H3 in the same
branch, with the earlier word construction adapted from @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
-/

namespace SmallChainsProof

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

end W863SupportClasses

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
    (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ}
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) / T.card * D := by
  have hT : T.Nonempty := hS.mono sub
  have pos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have centered : (∑ i ∈ S, (v i - mean v S)) = 0 := by
    rw [← card_smul_centered v S hS, sub_self, smul_zero]
  have keep : (∑ i ∈ T \ S, (v i - mean v S)) = ∑ i ∈ T, (v i - mean v S) := by
    have h : (∑ i ∈ T \ S, (v i - mean v S)) + (∑ i ∈ S, (v i - mean v S)) =
        ∑ i ∈ T, (v i - mean v S) := Finset.sum_sdiff sub
    simpa only [centered, add_zero] using h
  have near (i : ι) (hi : i ∈ T) : ‖v i - mean v S‖ ≤ D := by
    have inside : mean v S ∈ closedBall (v i) D :=
      mean_mem_convex v S hS (convex_closedBall _ _) fun j hj => diam j (sub hj) i hi
    rw [mem_closedBall, dist_comm, dist_eq_norm] at inside
    exact inside
  have bound : (T.card : ℝ) * dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) * D := calc
    _ = ‖(T.card : ℝ) • (mean v T - mean v S)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos.le, dist_eq_norm]
    _ = ‖∑ i ∈ T \ S, (v i - mean v S)‖ := by rw [card_smul_centered v T hT, keep]
    _ ≤ ∑ i ∈ T \ S, ‖v i - mean v S‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, D := Finset.sum_le_sum fun i hi => near i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp
  calc
    _ ≤ (((T \ S).card : ℝ) * D) / T.card :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm (dist (mean v T) (mean v S))] using bound)
    _ = _ := by ring

/-- The standard mesh contraction m/(m+1); it also covers m=0 and S=T. -/
theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
    (sub : S ⊆ T) {m : ℕ} (size : T.card ≤ m+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((m : ℝ) / (m+1)) * D := by
  have tp : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono sub).card_pos
  have sn : 1 ≤ S.card := hS.card_pos
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast sn
  have cap : (T.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast size
  have nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have below : (T.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) :=
    cap.trans (le_mul_of_one_le_left nonneg sp)
  have count : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have frac : ((T \ S).card : ℝ) / T.card ≤ (m : ℝ) / (m+1) := by
    apply (div_le_div_iff₀ tp (by positivity)).mpr
    rw [show ((T \ S).card : ℝ) = (T.card : ℝ) - S.card by linarith only [count]]
    nlinarith only [below]
  exact (nested_ratio v hS sub diam).trans (mul_le_mul_of_nonneg_right frac hD)

/-- Every pair of points in the convex hull inherits the vertex diameter bound. -/
theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
    (diam : ∀ i ∈ S, ∀ j ∈ S, dist (v i) (v j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (v '' (S : Set ι))) (hy : y ∈ convexHull ℝ (v '' (S : Set ι))) :
    dist x y ≤ D := by
  have first (i : ι) (hi : i ∈ S) : y ∈ closedBall (v i) D := by
    apply convexHull_min _ (convex_closedBall _ _) hy
    rintro _ ⟨j, hj, rfl⟩
    exact diam j hj i hi
  apply convexHull_min (t := closedBall y D) _ (convex_closedBall _ _) hx
  rintro _ ⟨i, hi, rfl⟩
  simpa only [mem_closedBall, dist_comm (v i) y] using first i hi

end W863SubdivisionMesh

-- W863AffineWords
/- Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

/-- Reindexing target coordinates is a linear operation on the ambient
vectors; it therefore acts separately on every word vertex. -/
theorem mix_post {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n)
    (u : BarySimplex j) :
    _root_.stdSimplex.map f (mix v u) = mix (fun i => _root_.stdSimplex.map f (v i)) u := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (∑ a, u.val a • (v a).val) =
    ∑ a, u.val a • FunOnFinite.linearMap ℝ ℝ f (v a).val
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

theorem map_mean {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n) :
    _root_.stdSimplex.map f (mean v) = mean (fun i => _root_.stdSimplex.map f (v i)) :=
  mix_post f v _

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

theorem evaluate_under_face {j n : ℕ} (s : Simplex (n+1) E) (v : Fin (j+1) → BarySimplex n)
    (i : Fin (n+2)) :
    evaluate (simplexFace s i) v = evaluate s (fun a => _root_.stdSimplex.map i.succAbove (v a)) :=
  ContinuousMap.ext fun u => congrArg s (mix_post i.succAbove v u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single

theorem realize_inside {j n : ℕ} {X : Set E} (s : Simplex n E) (inside : ∀ u, s u ∈ X)
    (c : (Fin (j+1) → BarySimplex n) →₀ ℚ) : ChainIn X (realize s j c) := by
  classical
  intro t ht u
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := evaluate s) (s := c) (Finsupp.mem_support_iff.mpr ht))
  exact inside (mix v u)

end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

theorem center_map {j p q : ℕ} (f : Fin (p+1) → Fin (q+1)) (v : Fin (j+1) → BarySimplex p) :
    _root_.stdSimplex.map f (center j v) = center j (fun i => _root_.stdSimplex.map f (v i)) :=
  W863AffineWords.map_mean f v

theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    {S T : Finset (Fin (j+1))} (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a ∈ T, ∀ b ∈ T, dist (v a) (v b) ≤ D) :
    dist (faceCenter v T (hS.mono sub)) (faceCenter v S hS) ≤ (j : ℝ) / (j+1) * D := by
  exact W863SubdivisionMesh.nested (fun i => (v i).val) hS sub
    (by simpa using Finset.card_le_univ T) hD diam

end W863SubdivisionCenters

-- W863SubdivisionFlags
/- An affine word in the barycentric subdivision consists of centers of a flag
of nonempty faces of the original indexed word. The flag may be constructed
one coning step at a time. -/

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

/-- Comparability by inclusion suffices; no independent ordering convention for
the prism or alternating boundary is imposed. -/
def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
  refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
  · intro i k
    obtain rfl : i = k := Fin.ext (by
      have hi := i.isLt
      have hk := k.isLt
      omega)
    exact Or.inl (fun _ h => h)
  · intro i
    exact (faceCenter_singleton v i).symm

/-- Deleting position i embeds every face of the child as an indexed face of
the parent. The last vertex added by coning is the center of all positions. -/
theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
    (w : Fin (j+1) → BarySimplex p) (flag : Flag (fun k => v (i.succAbove k)) w) :
    Flag v (Fin.cons (center (j+1) v) w) := by
  obtain ⟨F, hn, cmp, eqn⟩ := flag
  let e : Fin (j+1) ↪ Fin (j+2) := ⟨i.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  let G : Fin (j+2) → Finset (Fin (j+2)) := Fin.cons Finset.univ (fun a => (F a).image e)
  have ng (k : Fin (j+2)) : (G k).Nonempty :=
    Fin.cases Finset.univ_nonempty (fun a => (hn a).image e) k
  refine ⟨G, ng, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact Or.inl (Finset.subset_univ _)
      · change (F a').image e ⊆ (F b').image e ∨ (F b').image e ⊆ (F a').image e
        exact (cmp a' b').imp (fun h => Finset.image_mono e h) (fun h => Finset.image_mono e h)
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact center_eq_full v
    · exact (eqn b).trans (faceCenter_image v e _ (hn b))

theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b, dist (v a) (v b) ≤ D) :
    ∀ a b, dist (w a) (w b) ≤ ((j : ℝ) / (j+1)) * D := by
  obtain ⟨F, hn, comparable, eqn⟩ := flag
  intro a b
  rw [eqn a, eqn b]
  rcases comparable a b with ab | ba
  · rw [dist_comm]
    exact nested_distance v (hn a) ab hD (fun i _ k _ => diam i k)
  · exact nested_distance v (hn b) ba hD (fun i _ k _ => diam i k)

/-- The common quantitative bound goes to zero at every fixed dimension,
including the zero-dimensional case. -/
theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ((j : ℝ) / (j+1))^N * D < ε := by
  have nonneg : (0 : ℝ) ≤ (j : ℝ) / (j+1) := by positivity
  have below : (j : ℝ) / (j+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have tend : Tendsto (fun N : ℕ => ((j : ℝ) / (j+1))^N * D) atTop (𝓝 ((0 : ℝ)*D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg below).mul tendsto_const_nhds
  rw [zero_mul] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Iio_mem_nhds hε))

end W863SubdivisionFlags

-- W863WordSubdivision
/- Rational chains on ordered lists of vertices, with deletion boundary and prefix cone. -/

namespace W863WordSubdivision

open scoped BigOperators
noncomputable section
abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  ∑ i : Fin (j + 2), (-1 : ℤ)^i.val •
    Finsupp.lmapDomain ℚ ℚ (fun v : Word (j+1) V => drop v i)

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  exact congrArg (fun c : Words j V => (-1 : ℤ)^i.val • c) Finsupp.mapDomain_single

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j+2) V) :
    boundary j (boundary (j+1) c) = 0 := by
  induction j with
  | zero =>
    have e : (boundary 0).comp (boundary (V := V) 1) = 0 := by
      apply ext_single_one
      intro v
      let u : Word 1 V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary 0 (boundary 1 (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone_zero,augmentation_boundary,
        Finsupp.single_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c
  | succ j ih =>
    have e : (boundary (j+1)).comp (boundary (V := V) (j+2)) = 0 := by
      apply ext_single_one
      intro v
      let u : Word (j+2) V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary (j+1) (boundary (j+2) (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c

end
end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

abbrev Centers (V : Type*) := (j : ℕ) → Word j V → V

noncomputable def subdivide {V : Type*} (center : Centers V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

theorem subdivide_zero {V : Type*} (center : Centers V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

theorem subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivide {V : Type*} (center : Centers V) (j : ℕ) (c : Words (j + 1) V) :
    boundary j (subdivide center (j + 1) c) = subdivide center j (boundary j c) := by
  induction j with
  | zero =>
    have h : (boundary 0).comp (subdivide center 1) = (subdivide center 0).comp (boundary 0) := by
      apply ext_single_one
      intro v
      change boundary 0 (subdivide center 1 (Finsupp.single v 1)) =
        subdivide center 0 (boundary 0 (Finsupp.single v 1))
      rw [subdivide_single_succ]
      simp only [subdivide_zero, boundary_cone_zero, augmentation_boundary, Finsupp.single_zero,
        sub_zero]
    exact DFunLike.congr_fun h c
  | succ j ih =>
    have h : (boundary (j+1)).comp (subdivide center (j+2)) =
        (subdivide center (j+1)).comp (boundary (j+1)) := by
      apply ext_single_one
      intro v
      change boundary (j+1) (subdivide center (j+2) (Finsupp.single v 1)) =
        subdivide center (j+1) (boundary (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, boundary_cone, ih, boundary_boundary, map_zero, map_zero,
        sub_zero]
    exact DFunLike.congr_fun h c

theorem map_subdivide {V W : Type*} (f : V → W) (centerV : Centers V) (centerW : Centers W)
    (hcenter : ∀ j (v : Word j V), f (centerV j v) = centerW j (f ∘ v))
    (j : ℕ) (c : Words j V) :
    mapVertices f j (subdivide centerV j c) = subdivide centerW j (mapVertices f j c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (mapVertices f (j+1)).comp (subdivide centerV (j+1)) =
        (subdivide centerW (j+1)).comp (mapVertices f (j+1)) := by
      apply ext_single_one
      intro v
      change mapVertices f (j+1) (subdivide centerV (j+1) (Finsupp.single v 1)) =
        subdivide centerW (j+1) (mapVertices f (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, map_cone, ih, map_boundary]
      simp only [mapVertices_single, subdivide_single_succ, hcenter]
    exact DFunLike.congr_fun h c

private theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

/-- Every surviving top word is the full-word center followed by a word from
one of the subdivided facets. Cancellations can only remove possibilities. -/
theorem mem_subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j+1) V) (t : Word (j+1) V)
    (ht : t ∈ (subdivide center (j+1) (Finsupp.single v 1)).support) :
    ∃ i : Fin (j+2), ∃ w ∈ (subdivide center j (Finsupp.single (drop v i) 1)).support,
      t = prepend (center (j+1) v) w := by
  classical
  rw [subdivide_single_succ] at ht
  obtain ⟨w, hw, rfl⟩ := cone_support _ _ _ ht
  rw [boundary_single, map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finsupp.mem_support_finsetSum w hw
  refine ⟨i, w, ?_, rfl⟩
  rw [map_zsmul, Finsupp.mem_support_iff] at hi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hi (by rw [Finsupp.smul_apply, hz, smul_zero])

end W863WordSubdivision

-- W863WordMesh
/- Certified mesh of the surviving words of the signed, iterated subdivision
operator. Support is read after rational coefficients of identical words have
been combined. -/

namespace W863WordMesh

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters W863SubdivisionFlags
open W863WordSubdivision
open scoped Function BigOperators

theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
    (hw : w ∈ (subdivide center j (Finsupp.single v 1)).support) : Flag v w := by
  classical
  induction j with
  | zero =>
    have e : w = v := by simpa [subdivide_zero] using hw
    subst w
    exact W863SubdivisionFlags.zero v
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_subdivide_single_succ center v w hw
    exact W863SubdivisionFlags.cons v i u (ih (drop v i) u hu)

def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ w ∈ (((subdivide center j)^[N]) c).support,
      ∀ u v : BarySimplex j, dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) < ε := by
  let D := Metric.diam (Set.univ : Set (BarySimplex p))
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : c ∈ bounded j p D := (mem_bounded D c).mpr fun w _ a b =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (w a)) (Set.mem_univ (w b))
  obtain ⟨K, hK⟩ := W863SubdivisionFlags.eventually_small j D hε
  refine ⟨K, fun N hN w hw u v => ?_⟩
  exact (mix_diameter w ((mem_bounded _ _).mp (iterated D hD c hc N) w hw) u v).trans_lt (hK N hN)

end W863WordMesh

-- W863WordRealization
/- Evaluation on a singular simplex transports both the alternating
boundary and any operation natural under affine evaluation of vertex lists. -/
namespace W863WordRealization

open OMA.S_wp_hodge_conjecture W863AffineWords
open W863WordSubdivision hiding boundary
open scoped BigOperators

theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
    (c : Words j (BarySimplex n)) :
    realize (evaluate s v) j c = realize s j (mapVertices (mix v) j c) := by
  have h : realize (evaluate s v) j = (realize s j).comp (mapVertices (mix v) j) := by
    apply ext_single_one
    intro w
    rw [LinearMap.comp_apply, mapVertices_single, realize_single, realize_single]
    exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
      (ContinuousMap.ext fun u => congrArg s (mix_assoc v w u))
  exact DFunLike.congr_fun h c

private theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
    boundary j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
    boundary j (realize s (j+1) c) = realize s j (W863WordSubdivision.boundary j c) := by
  have h : (boundary j).comp (realize s (j+1)) =
      (realize s j).comp (W863WordSubdivision.boundary j) := by
    apply ext_single_one
    intro v
    change boundary j (realize s (j+1) (Finsupp.single v 1)) =
      realize s j (W863WordSubdivision.boundary j (Finsupp.single v 1))
    rw [realize_single, boundary_unit, boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, realize_single, evaluate_face, W863WordSubdivision.drop]
  exact DFunLike.congr_fun h c

/-- Use the same chain in the model simplex on every singular generator. -/
noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
    (natural : ∀ (p : ℕ) (v : Word j (BarySimplex p)) (w : Words j (BarySimplex j)),
      mapVertices (mix v) l (F j w) = F p (mapVertices (mix v) j w))
    (s : Simplex n E) (c : Words j (BarySimplex n)) :
    lift j l (F j (original j)) (realize s j c) = realize s l (F n c) := by
  have h : (lift j l (F j (original j))).comp (realize s j) = (realize s l).comp (F n) := by
    apply ext_single_one
    intro v
    simp only [LinearMap.comp_apply, realize_single, lift_single, one_smul]
    rw [realize_under, natural, map_original]
  exact DFunLike.congr_fun h c

/-- Every nonzero output simplex maps into the image of a single nonzero input
simplex. This remains true even when multiple words have the same realization. -/
theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
    (t : Simplex l E) (ht : lift j l T c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s := by
  classical
  let S := {t : Simplex l E | ∃ s ∈ c.support, Set.range t ⊆ Set.range s}
  let V := Finsupp.supported ℚ ℚ S
  have good (s : Simplex j E) (hs : s ∈ c.support) : realize s l T ∈ V := by
    change ↑(realize s l T).support ⊆ S
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := evaluate s) (s := T) hz)
    exact ⟨s, hs, by rintro _ ⟨u, rfl⟩; exact ⟨mix v u, rfl⟩⟩
  have total : lift j l T c ∈ V := by
    change (∑ s ∈ c.support, c s • realize s l T) ∈ V
    exact V.sum_mem fun s hs => V.smul_mem _ (good s hs)
  have hsub : ↑(lift j l T c).support ⊆ S := total
  exact hsub (Finsupp.mem_support_iff.mpr ht)

end W863WordRealization

-- W863WordHomotopy
/- A natural chain homotopy from subdivision to the identity on vertex
words. Cone each generator's discrepancy to its first vertex after removing
the correction already constructed on the boundary. -/

namespace W863WordHomotopy

open W863WordSubdivision

variable {V W : Type*}

noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) V
  | 0 => 0
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (v 0) (j+1)
        (Finsupp.single v 1 - subdivide center (j+1) (Finsupp.single v 1) -
          homotopy center j (boundary j (Finsupp.single v 1)))

private noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

private theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

private theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

private theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  induction j with
  | zero =>
    apply step
    intro c
    rw [residual_apply, map_sub, map_sub, boundary_subdivide]
    simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]
  | succ j ih =>
    apply step
    intro c
    have prev := DFunLike.congr_fun ih (boundary (j+1) c)
    change boundary (j+1) (homotopy center (j+1) (boundary (j+1) c)) = _ at prev
    rw [residual_apply, map_sub, map_sub, boundary_subdivide, prev, residual_apply,
      boundary_boundary, map_zero, sub_zero, sub_self]

theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
    (wCenter : (j : ℕ) → Word j W → W)
    (centers : ∀ j v, f (vCenter j v) = wCenter j (f ∘ v)) (j : ℕ) (c : Words j V) :
    mapVertices f (j+1) (homotopy vCenter j c) = homotopy wCenter j (mapVertices f j c) := by
  have natural (j : ℕ) : (mapVertices f (j+1)).comp (homotopy vCenter j) =
      (homotopy wCenter j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, homotopy, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply, mapVertices_single, homotopy_unit, map_cone,
        residual_apply, map_sub, map_subdivide f vCenter wCenter centers]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices f (j+1) (homotopy vCenter j _) = homotopy wCenter j _ at prev
      rw [prev, map_boundary, mapVertices_single]
      simp only [Function.comp_apply]
  exact DFunLike.congr_fun (natural j) c

end W863WordHomotopy

-- W863RegisteredSubdivision
/- Signed barycentric subdivision and its support-preserving chain
homotopy on the literal rational singular chains of the registered problem. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    correction j (realize s j c) = realize s (j+1) (W863WordHomotopy.homotopy center j c) :=
  lift_realize (fun p => W863WordHomotopy.homotopy (center (p := p)) j)
    (fun _ v w => W863WordHomotopy.map_homotopy (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Chain j E →ₗ[ℚ] M) (he : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro s q
  have split : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, he]

theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

theorem boundary_correction_zero (c : Chain 0 E) :
    boundary 0 (correction 0 c) = c - subdivision 0 c := by
  have h : (boundary 0).comp (correction (E := E) 0) = LinearMap.id - subdivision 0 := by
    apply ext_chain
    intro s
    change boundary 0 (correction 0 (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision 0 (Finsupp.single s 1)
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_zero, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (correction (j+1) c) =
      c - subdivision (j+1) c - correction j (boundary j c) := by
  have h : (boundary (j+1)).comp (correction (E := E) (j+1)) =
      (LinearMap.id - subdivision (j+1)) - (correction j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary (j+1) (correction (j+1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision (j+1) (Finsupp.single s 1) -
        correction j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_succ, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
    ((subdivision j)^[N]) (Finsupp.single s 1) =
      realize s j (((subdivide center j)^[N]) (original j)) := by
  rw [← realize_original s, iterate_realize]

private theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
    ((subdivision j)^[N]) c =
      ∑ s ∈ c.support, c s • ((subdivision j)^[N]) (Finsupp.single s 1) := by
  classical
  induction N with
  | zero =>
    change c = ∑ s ∈ c.support, c s • Finsupp.single s 1
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single c).symm
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']

/-- The same iterate works on a finite chain and on each of its generators.
Any output with nonzero coefficient survives on at least one original generator. -/
theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
    (ht : ((subdivision j)^[N]) c t ≠ 0) :
    ∃ s ∈ c.support, t ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support := by
  classical
  let A := {u : Simplex j E | ∃ s ∈ c.support,
    u ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support}
  let V := Finsupp.supported ℚ ℚ A
  have total : ((subdivision j)^[N]) c ∈ V := by
    rw [iterate_decomp N c]
    exact V.sum_mem fun s hs => V.smul_mem _ (show ((subdivision j)^[N]) (Finsupp.single s 1) ∈ V from
      fun _ hu => ⟨s, hs, hu⟩)
  have contained : ↑(((subdivision j)^[N]) c).support ⊆ A := total
  exact contained (Finsupp.mem_support_iff.mpr ht)

end W863RegisteredSubdivision

-- W863SmallChains
/- Lebesgue subdivision in the literal registered rational singular chains.
For an open family it is enough that its union covers the input chain's
actual simplices. A single depth works for every term and every later depth. -/

namespace W863SmallChains

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization
open W863SubdivisionCenters W863RegisteredSubdivision
open scoped Function
open Set

variable {E I : Type*} [TopologicalSpace E]

noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) (Finsupp.single s (1:ℚ)) ∈ small j U := by
  classical
  have covered : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ i, s ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (opened i).preimage s.continuous) covered
  obtain ⟨K, mesh⟩ := W863WordMesh.eventually_small (original j) hδ
  refine ⟨K, fun N hN => ?_⟩
  rw [iterate_single]
  apply (mem_small U _).mpr
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := evaluate s) (s := ((W863WordSubdivision.subdivide center j)^[N]) (original j)) ht)
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  obtain ⟨i, hi⟩ := ball (mix w z) (Set.mem_univ _)
  exact ⟨i, fun x => hi (mesh N hN w hw x z)⟩

/-- Finite support permits one depth, even with duplicate or cancelling
simplices. No global Lebesgue number on the target space is necessary. -/
theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) c ∈ small j U := by
  classical
  have good (s : ↥c.support) := eventually_single s.val U opened (cover s.val s.property)
  let threshold (s : ↥c.support) := Classical.choose (good s)
  refine ⟨Finset.univ.sup threshold, fun N hN => ?_⟩
  apply (mem_small U _).mpr
  intro w hw
  obtain ⟨s, hs, sw⟩ := iterate_preimage c N w (Finsupp.mem_support_iff.mp hw)
  let t : ↥c.support := ⟨s, hs⟩
  have low : threshold t ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ t)
  exact (mem_small U _).mp (Classical.choose_spec (good t) N (low.trans hN)) w sw

/-- The diameter bound is strict and is uniform over all simplices that
survive at every depth beyond the selected input-chain threshold. -/
theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ s ∈ (((subdivision j)^[N]) c).support,
      ∀ x y, dist (s x) (s y) < r := by
  let U : A → Set A := fun a => Metric.ball a (r/2)
  have cov (s : Simplex j A) (_ : s ∈ c.support) (x : BarySimplex j) : ∃ a, s x ∈ U a :=
    ⟨s x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨K, hK⟩ := eventually_subordinate c U (fun _ => Metric.isOpen_ball) cov
  refine ⟨K, fun N hN s hs x y => ?_⟩
  obtain ⟨a, ha⟩ := (mem_small U _).mp (hK N hN) s hs
  have hx : dist (s x) a < r/2 := ha x
  have hy : dist (s y) a < r/2 := ha y
  calc
    _ ≤ dist (s x) a + dist a (s y) := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add hx (by rwa [dist_comm])
    _ = r := add_halves r

end W863SmallChains

-- W863SubdivisionInvariance
/- Every finite subdivision iterate of a supported cycle is homologous to
that cycle through a chain in the same subset. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

private theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
    (inside : ChainIn X c)
    (ranges : ∀ t, a t ≠ 0 → ∃ s ∈ c.support, Set.range t ⊆ Set.range s) : ChainIn X a := by
  intro t ht u
  obtain ⟨s, hs, sub⟩ := ranges t ht
  obtain ⟨v, he⟩ := sub (Set.mem_range_self u)
  rw [← he]
  exact inside s (Finsupp.mem_support_iff.mp hs) v

theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _), by simp⟩
  | succ N ih =>
    obtain ⟨b, hb, hbc⟩ := ih
    let d := ((subdivision j)^[N]) c
    have hdx : ChainIn X d := iterate_inside N c hx
    have hdc : IsCycle d := iterate_cycle N c hc
    refine ⟨b + correction j d, (mem_supportedChains X _).mp
      ((supportedChains (j+1) X).add_mem ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside d hdx))), ?_⟩
    rw [map_add, hbc, boundary_correction_cycle d hdc, Function.iterate_succ_apply']
    change c - d + (d - subdivision j d) = c - subdivision j d
    abel

theorem iterate_representative {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ChainIn X (((subdivision j)^[N]) c) ∧ IsCycle (((subdivision j)^[N]) c) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c :=
  ⟨iterate_inside N c hx, iterate_cycle N c hc, iterate_filling N c hx hc⟩

end W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SmallChains W863RegisteredSubdivision
end SmallChainsProof

/-!
The elementary word and cone identities are adapted from @tharunekam
via the author's proof of R3.H2.R1.H2. Here boundary squared is
derived by induction on cones. The prism below uses two copies of
the vertices and applies to local homotopies.
-/

namespace WordPrism
open scoped BigOperators
noncomputable section
abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  ∑ i : Fin (j + 2), (-1 : ℤ)^i.val •
    Finsupp.lmapDomain ℚ ℚ (fun v : Word (j+1) V => drop v i)

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  exact congrArg (fun c : Words j V => (-1 : ℤ)^i.val • c) Finsupp.mapDomain_single

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j+2) V) :
    boundary j (boundary (j+1) c) = 0 := by
  induction j with
  | zero =>
    have e : (boundary 0).comp (boundary (V := V) 1) = 0 := by
      apply ext_single_one
      intro v
      let u : Word 1 V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary 0 (boundary 1 (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone_zero,augmentation_boundary,
        Finsupp.single_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c
  | succ j ih =>
    have e : (boundary (j+1)).comp (boundary (V := V) (j+2)) = 0 := by
      apply ext_single_one
      intro v
      let u : Word (j+2) V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary (j+1) (boundary (j+2) (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
variable {V W : Type*}

def level (r : Fin 2) (v : V) := (v,r)
def both (f : V → W) (v : V × Fin 2) := (f v.1,v.2)

def ends (j : ℕ) : Words j V →ₗ[ℚ] Words j (V × Fin 2) :=
  mapVertices (level 0) j - mapVertices (level 1) j

theorem ends_single {j : ℕ} (v : Word j V) :
    ends j (Finsupp.single v 1) = Finsupp.single (level 0 ∘ v) 1 -
      Finsupp.single (level 1 ∘ v) 1 := by
  rw [ends,LinearMap.sub_apply,mapVertices_single,mapVertices_single]

theorem ends_boundary (j : ℕ) (c : Words (j+1) V) :
    boundary j (ends (j+1) c) = ends j (boundary j c) := by
  rw [ends,ends,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_boundary,map_boundary]

def bridge : (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) (V × Fin 2)
  | 0 => Finsupp.linearCombination ℚ fun v => cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1))
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
        bridge j (boundary j (Finsupp.single v 1)))

lemma base_unit (v : Word 0 V) : bridge 0 (Finsupp.single v 1) =
    cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1)) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

lemma step_unit {j : ℕ} (v : Word (j+1) V) : bridge (j+1) (Finsupp.single v 1) =
    cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

theorem base_bridge (c : Words 0 V) : boundary 0 (bridge 0 c) = ends 0 c := by
  have h : (boundary 0).comp (bridge (V := V) 0) = ends 0 := by
    apply ext_single_one
    intro v
    rw [LinearMap.comp_apply,base_unit,boundary_cone_zero,ends_single,
      map_sub,augmentation_single,augmentation_single,sub_self,Finsupp.single_zero,sub_zero]
  exact DFunLike.congr_fun h c

theorem step_bridge (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (bridge (j+1) c) = ends (j+1) c - bridge j (boundary j c) := by
  suffices eq : (boundary (j+1)).comp (bridge (V := V) (j+1)) =
      ends (j+1) - (bridge j).comp (boundary j) from DFunLike.congr_fun eq c
  apply ext_single_one
  intro v
  have closed : boundary j (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) = 0 := by
    rw [map_sub,ends_boundary]
    cases j with
    | zero => rw [base_bridge,sub_self]
    | succ j => rw [step_bridge j,boundary_boundary,map_zero,sub_zero,sub_self]
  rw [LinearMap.comp_apply,step_unit,boundary_cone,closed,map_zero,sub_zero]
  rfl

theorem bridge_natural (f : V → W) (j : ℕ) (c : Words j V) :
    mapVertices (both f) (j+1) (bridge j c) = bridge j (mapVertices f j c) := by
  have e (j : ℕ) : (mapVertices (both f) (j+1)).comp (bridge j) =
      (bridge j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,base_unit,map_cone,mapVertices_single,ends_single,map_sub]
      rfl
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,step_unit,map_cone,mapVertices_single,ends_single,map_sub]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices (both f) (j+1) (bridge j _) = bridge j _ at prev
      rw [prev,map_boundary,mapVertices_single]
      rfl
  exact DFunLike.congr_fun (e j) c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary

variable {V W E : Type} [TopologicalSpace E]

abbrev edge (j : ℕ) {E : Type} [TopologicalSpace E] :
    Chain (j+1) E →ₗ[ℚ] Chain j E := OMA.S_wp_hodge_conjecture.boundary j

lemma agree {A B : Type} [AddCommGroup B] [Module ℚ B]
    (f g : (A →₀ ℚ) →ₗ[ℚ] B) (c : A →₀ ℚ)
    (h : ∀ a, c a ≠ 0 → f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f c = g c := by
  have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul,map_smul,h a (Finsupp.mem_support_iff.mp ha)]

lemma carry {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ) (P : B → Prop)
    (h : ∀ a, c a ≠ 0 → ∀ b, (f (Finsupp.single a 1)) b ≠ 0 → P b) :
    ∀ b, f c b ≠ 0 → P b := by
  let S := Finsupp.supported ℚ ℚ {b | P b}
  have sub : f c ∈ S := by
    have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single c).symm
    rw [e,map_sum]
    apply S.sum_mem
    intro a ha
    rw [map_smul]
    apply S.smul_mem
    apply (Finsupp.mem_supported ℚ _).mpr
    exact fun b hb => h a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
  exact fun b hb => (Finsupp.mem_supported ℚ _).mp sub (Finsupp.mem_support_iff.mpr hb)

lemma on_single {B : Type} (P : B → Prop) (b : B) (h : P b) (q : ℚ) :
    ∀ z, (Finsupp.single b q) z ≠ 0 → P z := by
  intro z nz
  by_cases e : b = z
  · exact e ▸ h
  · exact (nz (Finsupp.single_eq_of_ne (Ne.symm e))).elim

theorem edge_unit {j : ℕ} (s : Simplex (j+1) E) :
    edge j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold edge OMA.S_wp_hodge_conjecture.boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

def readWords (f : (j : ℕ) → Word j V → Simplex j E) (j : ℕ) :
    Words j V →ₗ[ℚ] Chain j E := Finsupp.lmapDomain ℚ ℚ (f j)

lemma read_unit (f : (j : ℕ) → Word j V → Simplex j E) {j : ℕ} (v : Word j V) :
    readWords f j (Finsupp.single v 1) = Finsupp.single (f j v) 1 :=
  Finsupp.mapDomain_single

lemma read_edge (f : (j : ℕ) → Word j V → Simplex j E)
    (hf : ∀ j (v : Word (j+1) V) i, simplexFace (f (j+1) v) i = f j (drop v i))
    (j : ℕ) (c : Words (j+1) V) :
    edge j (readWords f (j+1) c) = readWords f j (boundary j c) := by
  apply agree ((edge j).comp (readWords f (j+1))) ((readWords f j).comp (boundary j)) c
  intro v _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,read_unit,edge_unit,boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,read_unit,hf]

def precompose {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word j (Fin (n+1))) : Simplex j E :=
  s.comp ⟨_root_.stdSimplex.map v, _root_.stdSimplex.continuous_map v⟩

lemma precompose_face {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word (j+1) (Fin (n+1))) (i : Fin (j+2)) :
    simplexFace (precompose s (j+1) v) i = precompose s j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_comp_apply _ _ x)

lemma read_id {n : ℕ} (s : Simplex n E) :
    readWords (precompose s) n (Finsupp.single id 1) = Finsupp.single s 1 := by
  rw [read_unit]
  have e : precompose s n id = s := by
    apply ContinuousMap.ext
    intro x
    exact congrArg s (_root_.stdSimplex.map_id_apply x)
  rw [e]

lemma edge_square (j : ℕ) (c : Chain (j+2) E) : edge j (edge (j+1) c) = 0 := by
  apply agree ((edge j).comp (edge (j+1))) 0 c
  intro s _
  rw [LinearMap.comp_apply,← read_id s,read_edge _ (precompose_face s),
    read_edge _ (precompose_face s),boundary_boundary,map_zero]
  rfl

lemma edge_cycle (j : ℕ) (c : Chain (j+1) E) : IsCycle (edge j c) := by
  cases j with
  | zero => trivial
  | succ j => exact edge_square _ _

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E] {n j : ℕ}

abbrev Block (n : ℕ) (E : Type) [TopologicalSpace E] :=
  C(BarySimplex n × BarySimplex 1, E)

def blockSimplex (H : Block n E) (j : ℕ) (v : Word j (Fin (n+1) × Fin 2)) : Simplex j E :=
  H.comp ⟨fun u => (_root_.stdSimplex.map (Prod.fst ∘ v) u, _root_.stdSimplex.map (Prod.snd ∘ v) u),
    (_root_.stdSimplex.continuous_map _).prodMk (_root_.stdSimplex.continuous_map _)⟩

def slice (H : Block n E) (r : Fin 2) : Simplex n E :=
  H.comp ⟨fun u => (u,_root_.stdSimplex.vertex r),continuous_id.prodMk continuous_const⟩

lemma map_fixed (r : Fin 2) (x : BarySimplex j) :
    _root_.stdSimplex.map (fun _ => r) x = _root_.stdSimplex.vertex r := by
  apply Subtype.ext
  funext i
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => r) x.val i =
    (Pi.single r (1:ℝ) : Fin 2 → ℝ) i
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases e : r = i
  · subst i
    simp [x.property.2]
  · simp [e,Ne.symm e]

lemma block_level (H : Block n E) (r : Fin 2) :
    blockSimplex H n (level r ∘ id) = slice H r := by
  apply ContinuousMap.ext
  intro x
  change H (_root_.stdSimplex.map id x,_root_.stdSimplex.map (fun _ => r) x) =
    H (x,_root_.stdSimplex.vertex r)
  rw [map_fixed,_root_.stdSimplex.map_id_apply]

lemma block_edge (H : Block n E) (j : ℕ) (v : Word (j+1) (Fin (n+1) × Fin 2)) (i : Fin (j+2)) :
    simplexFace (blockSimplex H (j+1) v) i = blockSimplex H j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  simp only [blockSimplex,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]
  rfl

def prism (H : Block n E) : Chain (n+1) E :=
  readWords (blockSimplex H) (n+1) (bridge n (Finsupp.single id 1))

lemma read_ends (H : Block n E) :
    readWords (blockSimplex H) n (ends n (Finsupp.single id 1)) =
      Finsupp.single (slice H 0) 1 - Finsupp.single (slice H 1) 1 := by
  rw [ends_single,map_sub,read_unit,read_unit,block_level,block_level]

lemma prism_inside {X : Set E} {H : Block n E} (h : ∀ x, H x ∈ X) : ChainIn X (prism H) := by
  unfold prism
  refine carry (readWords (blockSimplex H) (n+1)) _ (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) ?_
  intro v _
  rw [read_unit]
  exact on_single (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) _ (fun _ => h _) _

lemma prism_face (H : Block (n+1) E) (G : Block n E) (i : Fin (n+2))
    (e : ∀ x r, H (_root_.stdSimplex.map i.succAbove x,r) = G (x,r)) :
    readWords (blockSimplex H) (n+1)
        (bridge n (Finsupp.single (drop id i) 1)) = prism G := by
  have ed : Finsupp.single (drop id i) (1:ℚ) =
      mapVertices i.succAbove n (Finsupp.single id 1) := by rw [mapVertices_single]; rfl
  rw [ed,← bridge_natural,prism]
  apply agree ((readWords (blockSimplex H) (n+1)).comp (mapVertices (both i.succAbove) (n+1)))
    (readWords (blockSimplex G) (n+1))
  intro v _
  rw [LinearMap.comp_apply,mapVertices_single,read_unit,read_unit]
  have eq : blockSimplex H (n+1) (both i.succAbove ∘ v) = blockSimplex G (n+1) v := by
    apply ContinuousMap.ext
    intro u
    have he := e (_root_.stdSimplex.map (Prod.fst ∘ v) u) (_root_.stdSimplex.map (Prod.snd ∘ v) u)
    rw [_root_.stdSimplex.map_comp_apply] at he
    exact he
  rw [eq]

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E]

abbrev Motion (E : Type) [TopologicalSpace E] := (n : ℕ) → Simplex n E → Block n E

def sweep (H : Motion E) (n : ℕ) : Chain n E →ₗ[ℚ] Chain (n+1) E :=
  Finsupp.linearCombination ℚ (fun s => prism (H n s))

def push (f : (n : ℕ) → Simplex n E → Simplex n E) (n : ℕ) :
    Chain n E →ₗ[ℚ] Chain n E := Finsupp.lmapDomain ℚ ℚ (f n)

lemma push_one (f : (n : ℕ) → Simplex n E → Simplex n E) {n : ℕ} (s : Simplex n E) :
    push f n (Finsupp.single s 1) = Finsupp.single (f n s) 1 := Finsupp.mapDomain_single

lemma sweep_one (H : Motion E) {n : ℕ} (s : Simplex n E) :
    sweep H n (Finsupp.single s 1) = prism (H n s) := by
  rw [sweep,Finsupp.linearCombination_single,one_smul]

/-- The family only needs face compatibility on the chosen simplices.
The endpoint at time zero is the input. -/
lemma sweep_bound (G : (n : ℕ) → Simplex n E → Prop)
    (H : Motion E) (f : (n : ℕ) → Simplex n E → Simplex n E)
    (start : ∀ n s, G n s → slice (H n s) 0 = s)
    (finish : ∀ n s, G n s → slice (H n s) 1 = f n s)
    (nat : ∀ n s, G (n+1) s → ∀ i x r,
      H (n+1) s (_root_.stdSimplex.map (Fin.succAbove i) x,r) =
        H n (simplexFace s i) (x,r))
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    edge j (sweep H j c) = c - push f j c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (sweep H 0)) (LinearMap.id - push f 0) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,sweep_one,push_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      start _ _ (good _ hs),finish _ _ (good _ hs)]
  | succ j =>
    have h : edge (j+1) (sweep H (j+1) c) =
        (c - push f (j+1) c) - sweep H j (edge j c) := by
      refine agree ((edge (j+1)).comp (sweep H (j+1)))
        ((LinearMap.id - push f (j+1)) - (sweep H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        LinearMap.id_apply,LinearMap.comp_apply,sweep_one,push_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,start _ _ (good _ hs),
        finish _ _ (good _ hs),boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,sweep_one]
      exact congrArg (fun z : Chain (j+1) E => (-1:ℤ)^i.val • z)
        (prism_face _ _ i (nat j s (good s hs) i))
    change edge j c = 0 at hc
    rw [h,hc,map_zero,sub_zero]

lemma sweep_inside {X : Set E} (H : Motion E) {j : ℕ} {c : Chain j E}
    (inside : ∀ s, c s ≠ 0 → ∀ x, H j s x ∈ X) : ChainIn X (sweep H j c) := by
  refine carry (sweep H j) c (fun s : Simplex (j+1) E => ∀ x, s x ∈ X) ?_
  intro s hs
  rw [sweep_one]
  exact prism_inside (inside s hs)

lemma moved_cycle {j : ℕ} {a c : Chain j E} {b : Chain (j+1) E}
    (hc : IsCycle c) (h : edge j b = c - a) : IsCycle a := by
  cases j with
  | zero => trivial
  | succ j =>
    have e := edge_square j b
    change edge j c = 0 at hc
    change edge j a = 0
    rw [h,map_sub,hc,zero_sub,neg_eq_zero] at e
    exact e

end
end WordPrism

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {j : ℕ} {X U V Y : Set E}

def On (X : Set E) {j : ℕ} (c : Chain j E) : Prop := ChainIn X c

namespace On
open SmallChainsProof.W863SupportClasses
variable {c d : Chain j E}

lemma mem (X : Set E) (c : Chain j E) : c ∈ supportedChains j X ↔ On X c :=
  mem_supportedChains X c

lemma mono (h : On X c) (s : X ⊆ Y) : On Y c :=
  fun t ht x => s (h t ht x)

lemma both (h : On X c) (g : On Y c) : On (X ∩ Y) c :=
  fun s hs x => ⟨h s hs x,g s hs x⟩

lemma zero (X : Set E) : On X (0 : Chain j E) :=
  (mem X 0).mp (zero_mem _)

lemma univ (c : Chain j E) : On Set.univ c := fun _ _ _ => trivial

lemma empty (h : On ∅ c) : c = 0 := by
  ext s
  by_contra hn
  exact h s hn (_root_.stdSimplex.vertex 0)

lemma add (h : On X c) (g : On X d) : On X (c+d) :=
  (mem X _).mp (add_mem ((mem X c).mpr h) ((mem X d).mpr g))

lemma sub (h : On X c) (g : On X d) : On X (c-d) :=
  (mem X _).mp (sub_mem ((mem X c).mpr h) ((mem X d).mpr g))

lemma neg (h : On X c) : On X (-c) :=
  (mem X _).mp (neg_mem ((mem X c).mpr h))

lemma scale (h : On X c) (r : ℚ) : On X (r • c) :=
  (mem X _).mp ((supportedChains j X).smul_mem r ((mem X c).mpr h))

lemma sum {I : Type} {S : Finset I} {u : I → Chain j E}
    (h : ∀ i ∈ S, On X (u i)) : On X (∑ i ∈ S, u i) :=
  (mem X _).mp (Submodule.sum_mem _ fun i hi => (mem X _).mpr (h i hi))

lemma atom {s : Simplex j E} (r : ℚ) (h : ∀ x, s x ∈ X) :
    On X (Finsupp.single s r) := by
  classical
  intro t ht
  have : t = s := by
    by_contra ne
    exact ht (Finsupp.single_eq_of_ne ne)
  exact this.symm ▸ h

lemma bd {c : Chain (j+1) E} (h : On X c) : On X (boundary j c) := by
  apply WordPrism.carry (boundary j) c (fun s => ∀ t, s t ∈ X)
  intro s hs
  change On X (boundary j (Finsupp.single s 1))
  rw [boundary,Finsupp.linearCombination_single,one_smul]
  exact sum fun _ _ => atom _ fun x => h s hs _

lemma support {s : Simplex j E} (h : On X c) (hs : s ∈ c.support) (x) :
    s x ∈ X := h s (Finsupp.mem_support_iff.mp hs) x

end On

def carrier (c : Chain j E) : Set E := ⋃ s ∈ c.support, range s

lemma compact_carrier (c : Chain j E) : IsCompact (carrier c) :=
  c.support.isCompact_biUnion fun s _ => isCompact_range s.continuous

lemma on_carrier (c : Chain j E) : On (carrier c) c :=
  fun s hs t => mem_iUnion.mpr ⟨s,mem_iUnion.mpr
    ⟨Finsupp.mem_support_iff.mpr hs,t,rfl⟩⟩

lemma On.carrier_sub {c : Chain j E} (h : On X c) : carrier c ⊆ X := by
  intro x hx
  obtain ⟨s,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hs,t,rfl⟩ := mem_iUnion.mp hx
  exact h.support hs t

lemma misses {x : E} {c : Chain j E} :
    On {x}ᶜ c ↔ x ∉ carrier c := by
  constructor
  · intro h hx
    exact h.carrier_sub hx rfl
  · intro h
    exact (on_carrier c).mono fun y hy he => h ((show y = x from he) ▸ hy)

lemma On.near [T2Space E] {x : E} {c : Chain j E} (h : On {x}ᶜ c) :
    ∀ᶠ y in 𝓝 x, On {y}ᶜ c :=
  ((compact_carrier c).isClosed.isOpen_compl.eventually_mem (misses.mp h)).mono
    fun _ hy => misses.mpr hy

def Cut (U V : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  ∃ u v, On U u ∧ On V v ∧ c = u+v

namespace Cut

lemma of_small {c : Chain j E}
    (h : ∀ s ∈ c.support, (∀ x, s x ∈ U) ∨ (∀ x, s x ∈ V)) : Cut U V c := by
  classical
  let u := c.filter (fun s => ∀ x, s x ∈ U)
  refine ⟨u,c-u,?_,?_,by abel⟩
  · intro s hs
    by_contra hn
    exact hs (by simp only [u,Finsupp.filter_apply,if_neg hn])
  · intro s hs
    by_cases e : ∀ x, s x ∈ U
    · exact False.elim (hs (by simp only [u,Finsupp.sub_apply,Finsupp.filter_apply,if_pos e,sub_self]))
    have a : s ∈ c.support := by
      rw [Finsupp.mem_support_iff]
      simpa only [u,Finsupp.sub_apply,Finsupp.filter_apply,if_neg e,sub_zero] using hs
    exact (h s a).resolve_left e

lemma left {c : Chain j E} (h : On U c) (V : Set E) : Cut U V c :=
  ⟨c,0,h,On.zero V,(add_zero _).symm⟩

lemma zero (U V : Set E) : Cut U V (0 : Chain j E) := left (On.zero U) V

lemma add {c d : Chain j E} (h : Cut U V c) (g : Cut U V d) : Cut U V (c+d) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨r,s,hr,hs,rfl⟩ := g
  exact ⟨_,_,hu.add hr,hv.add hs,by abel⟩

open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SmallChains

lemma corrections {c : Chain j E} (h : Cut U V c) : Cut U V (correction j c) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_,correction_inside _ hu,correction_inside _ hv,map_add _ _ _⟩

lemma subdivide {c : Chain j E} (h : Cut U V c) : Cut U V (subdivision j c) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_,iterate_inside 1 u hu,iterate_inside 1 v hv,map_add _ _ _⟩

lemma descend (N : ℕ) (c : Chain (j+1) E) (hc : On X c)
    (b : Cut U V (boundary j c)) (h : Cut U V (((subdivision (j+1))^[N]) c)) :
    ∃ w : Chain (j+2) E, On X w ∧ Cut U V (c - boundary (j+1) w) := by
  induction N generalizing c with
  | zero => exact ⟨0,On.zero X,by rw [map_zero,sub_zero]; exact h⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply] at h
    have d := b.subdivide
    rw [← boundary_subdivision] at d
    obtain ⟨w,hw,cut⟩ := ih _ (show On X (subdivision (j+1) c) from iterate_inside 1 _ hc) d h
    refine ⟨w+correction (j+1) c,hw.add (correction_inside _ hc),?_⟩
    rw [map_add,boundary_correction_succ]
    convert cut.add b.corrections using 1
    abel

lemma split {A B : Set E} {c : Chain (j+1) E}
    (hc : On X c) (op : IsOpen A) (oq : IsOpen B) (cov : On (A ∪ B) c)
    (l : X ∩ A ⊆ U) (r : X ∩ B ⊆ V) (b : Cut U V (boundary j c)) :
    ∃ w : Chain (j+2) E, On X w ∧ Cut U V (c - boundary (j+1) w) := by
  let O : Bool → Set E := fun u => if u then B else A
  have os (u : Bool) : IsOpen (O u) := by cases u <;> simp [O,op,oq]
  have cv (s : Simplex (j+1) E) (hs : s ∈ c.support) (y) : ∃ i, s y ∈ O i := by
    rcases cov.support hs y with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨N,hN⟩ := eventually_subordinate c O os cv
  apply descend N c hc b
  have hy : On X (((subdivision (j+1))^[N]) c) := iterate_inside _ _ hc
  apply of_small
  intro s hs
  obtain ⟨i,hi⟩ := (mem_small O _).mp (hN N le_rfl) s hs
  cases i
  · exact Or.inl fun y => l ⟨hy.support hs y,hi y⟩
  · exact Or.inr fun y => r ⟨hy.support hs y,hi y⟩

end Cut

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j : ℕ}
    {X U V : Set E} {Y : Set F} {c d : Chain j E}

/-- Bounds in a set. The right hand side is an equality of actual chains. -/
def Fills (X : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  ∃ w : Chain (j+1) E, On X w ∧ boundary j w = c

namespace Fills

lemma mono (h : Fills X c) (g : X ⊆ U) : Fills U c := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w,hw.mono g,rfl⟩

lemma add (h : Fills X c) (g : Fills X d) : Fills X (c+d) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨_,hw.add hv,map_add _ _ _⟩

lemma sub (h : Fills X c) (g : Fills X d) : Fills X (c-d) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨_,hw.sub hv,map_sub _ _ _⟩

lemma zero (X : Set E) : Fills X (0 : Chain j E) := ⟨0,On.zero _,map_zero _⟩

lemma plus (h : Fills X (c-d)) (g : Fills X d) : Fills X c := by
  simpa only [sub_add_cancel] using h.add g

lemma bd {w : Chain (j+1) E} (h : On X w) : Fills X (boundary j w) := ⟨w,h,rfl⟩

end Fills

def wt (j : ℕ) : Chain j E →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => 1)

lemma wt_one (s : Simplex j E) : wt j (Finsupp.single s 1) = 1 := by
  rw [wt,Finsupp.linearCombination_single,one_smul]

def parity (j : ℕ) := ∑ i : Fin (j+2), (-1 : ℚ)^i.val

lemma parity_zero : parity 0 = 0 := by simp [parity,Fin.sum_univ_two]

lemma parity_succ (j : ℕ) : parity (j+1) = 1-parity j := by
  unfold parity
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,mul_neg_one,Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

lemma wt_bd (z : Chain (j+1) E) : wt j (boundary j z) = parity j * wt (j+1) z := by
  let L := (wt j (E:=E)).comp (boundary j)
  have h : L z = (parity j • wt (j+1)) z := by
    apply WordPrism.agree
    intro s _
    unfold L
    rw [LinearMap.comp_apply,LinearMap.smul_apply,wt_one,smul_eq_mul,mul_one]
    rw [boundary,Finsupp.linearCombination_single,one_smul,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [wt,Finsupp.linearCombination_single,smul_eq_mul,mul_one]
  exact h

def Closed {j : ℕ} (z : Chain j E) : Prop := IsCycle z ∧ (j = 0 → wt j z = 0)

namespace Closed

lemma bd (w : Chain (j+1) E) : Closed (boundary j w) := by
  refine ⟨WordPrism.edge_cycle j w,?_⟩
  intro h
  subst j
  rw [wt_bd,parity_zero,zero_mul]

lemma sub (h : Closed c) (g : Closed d) : Closed (c-d) := by
  constructor
  · cases j with
    | zero => trivial
    | succ j =>
      change boundary j (c-d) = 0
      rw [map_sub,show boundary j c = 0 from h.1,show boundary j d = 0 from g.1,sub_zero]
  · intro e
    rw [map_sub,h.2 e,g.2 e,sub_zero]

lemma scale (h : Closed c) (r : ℚ) : Closed (r • c) := by
  constructor
  · cases j with
    | zero => trivial
    | succ j =>
      change boundary j (r • c) = 0
      rw [map_smul,show boundary j c = 0 from h.1,smul_zero]
  · intro e
    rw [map_smul,h.2 e,smul_zero]

lemma pos {c : Chain (j+1) E} (h : boundary j c = 0) : Closed c :=
  ⟨h,fun e => by omega⟩

end Closed

section Transport
variable [Zero F] {f : E → F}

open scoped Classical in
def sendSimplex (f : E → F) (s : Simplex j E) : Simplex j F :=
  if h : Continuous (f ∘ s) then ⟨_,h⟩ else ContinuousMap.const _ 0

def send (f : E → F) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (sendSimplex f)

lemma send_one (f : E → F) (s : Simplex j E) : send f j (Finsupp.single s 1) =
    Finsupp.single (sendSimplex f s) 1 := Finsupp.mapDomain_single

lemma send_eval (df : ContinuousOn f X) {s : Simplex j E} (hs : ∀ z, s z ∈ X)
    (y : BarySimplex j) : sendSimplex f s y = f (s y) := by
  rw [sendSimplex,dif_pos (df.comp_continuous s.continuous hs)]
  rfl

lemma On.send_to (h : On X c) (df : ContinuousOn f X) (hf : MapsTo f X Y) :
    On Y (send f j c) := by
  apply WordPrism.carry (send f j) c (fun t => ∀ y, t y ∈ Y)
  intro s hs
  change On Y (send f j (Finsupp.single s 1))
  rw [send_one]
  exact On.atom _ fun y => (send_eval df (h s hs) y).symm ▸ hf (h s hs y)

lemma On.send_carrier (h : On X c) (df : ContinuousOn f X) {W : Set E}
    (w : On W c) (hf : ∀ x ∈ X, x ∈ W → f x ∈ Y) : On Y (send f j c) :=
  (h.both w).send_to (df.mono inter_subset_left) (fun x hx => hf x hx.1 hx.2)

lemma send_bd {c : Chain (j+1) E} (df : ContinuousOn f X) (h : On X c) :
    boundary j (send f (j+1) c) = send f j (boundary j c) := by
  apply WordPrism.agree ((boundary j).comp (send f (j+1))) ((send f j).comp (boundary j)) c
  intro s hs
  rw [LinearMap.comp_apply,LinearMap.comp_apply,send_one,boundary,boundary,
    Finsupp.linearCombination_single,Finsupp.linearCombination_single,one_smul,one_smul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : simplexFace (sendSimplex f s) i = sendSimplex f (simplexFace s i) := by
    apply ContinuousMap.ext
    intro y
    rw [send_eval df (fun x => h s hs (_root_.stdSimplex.map i.succAbove x))]
    exact send_eval df (h s hs) _
  rw [e]
  exact Finsupp.mapDomain_single.symm

lemma send_back [Zero E] {g : F → E} (df : ContinuousOn f X) (dg : ContinuousOn g Y)
    (hf : MapsTo f X Y) (left : ∀ x ∈ X, g (f x) = x) (h : On X c) :
    send g j (send f j c) = c := by
  apply WordPrism.agree ((send g j).comp (send f j)) LinearMap.id c
  intro s hs
  rw [LinearMap.comp_apply,LinearMap.id_apply,send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro y
  have ht (x) : sendSimplex f s x ∈ Y := by
    rw [send_eval df (h s hs)]
    exact hf (h s hs x)
  rw [send_eval dg ht,send_eval df (h s hs),left _ (h s hs y)]

lemma Fills.send_to (h : Fills X c) (df : ContinuousOn f X) (hf : MapsTo f X Y) :
    Fills Y (send f j c) := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨_,hb.send_to df hf,send_bd df hb⟩

lemma send_closed (hc : Closed c) (df : ContinuousOn f X) (h : On X c) :
    Closed (send f j c) := by
  cases j with
  | zero =>
    refine ⟨trivial,fun _ => Eq.trans ?_ (hc.2 rfl)⟩
    apply WordPrism.agree ((wt 0).comp (send f 0)) (wt 0) c
    intro s _
    rw [LinearMap.comp_apply,send_one,wt_one,wt_one]
  | succ j =>
    apply Closed.pos
    rw [send_bd df h,show boundary j c = 0 from hc.1,map_zero]

end Transport

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

section Points
variable {E : Type} [TopologicalSpace E] {X : Set E} {j : ℕ}
    {p : E} {c : Chain j E}

def point (j : ℕ) (p : E) : Chain j E :=
  Finsupp.single (ContinuousMap.const _ p) 1

lemma point_on (hp : p ∈ X) (j : ℕ) : On X (point j p) :=
  On.atom _ fun _ => hp

lemma point_wt (j : ℕ) (p : E) : wt j (point j p) = 1 := wt_one _

lemma point_bd (j : ℕ) (p : E) :
    boundary j (point (j+1) p) = parity j • point j p := by
  rw [point,boundary,Finsupp.linearCombination_single,one_smul,parity,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [point,Finsupp.smul_single,smul_eq_mul,mul_one]
  rfl

lemma Fills.constant [Zero E] (hc : Closed c) (hp : p ∈ X) :
    Fills X (send (fun _ : E => p) j c) := by
  have eq : send (fun _ : E => p) j c = wt j c • point j p := by
    let g : Chain j E →ₗ[ℚ] Chain j E := (wt j).smulRight (point j p)
    apply WordPrism.agree _ g c
    intro s _
    rw [send_one]
    change _ = wt j (Finsupp.single s 1) • point j p
    rw [wt_one,one_smul]
    unfold point
    congr 1
    apply ContinuousMap.ext
    intro y
    exact send_eval (f:=fun _ : E => p) (s:=s) (X:=Set.univ) continuous_const.continuousOn
      (fun _ => trivial) y
  rw [eq]
  cases j with
  | zero =>
    rw [hc.2 rfl,zero_smul]
    exact Fills.zero _
  | succ j =>
    have he := wt_bd c
    rw [show boundary j c = 0 from hc.1,map_zero] at he
    refine ⟨_,(point_on hp (j+2)).scale (wt (j+1) c),?_⟩
    rw [map_smul,point_bd,smul_smul,parity_succ,mul_sub,mul_one,mul_comm _ (parity j),
      ← he,sub_zero]

end Points

section Segment
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ} {X : Set E}
    {c : Chain j E} {f : E → E}

def line (f : E → E) (x : E) (r : ℝ) := x + r • (f x - x)

def move (f : E → E) (hf : Continuous f) : WordPrism.Motion E :=
  fun n s =>
    ⟨fun p => line f (s p.1) (p.2.val 1),by
      have h := s.continuous.comp (continuous_fst (Y:=BarySimplex 1))
      have t : Continuous (fun p : BarySimplex n × BarySimplex 1 => p.2.val 1) :=
        (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
      exact h.add (t.smul ((hf.comp h).sub h))⟩

lemma line_fill (hf : Continuous f) (hc : IsCycle c)
    (good : ∀ s, c s ≠ 0 → ∀ x, ∀ r ∈ Icc (0:ℝ) 1, line f (s x) r ∈ X) :
    Fills X (c - send f j c) := by
  let H := move f hf
  refine ⟨WordPrism.sweep H j c,WordPrism.sweep_inside H ?_,?_⟩
  · exact fun s hs p => good s hs p.1 _ ⟨p.2.property.1 _,_root_.stdSimplex.le_one _ _⟩
  · refine WordPrism.sweep_bound (fun _ _ => True) H (fun _ => sendSimplex f)
      ?_ ?_ ?_ c hc (fun _ _ => trivial)
    · intro n s _
      apply ContinuousMap.ext
      intro y
      change line f (s y) ((_root_.stdSimplex.vertex (0 : Fin 2) : BarySimplex 1).val 1) = _
      simp [line]
    · intro n s _
      apply ContinuousMap.ext
      intro y
      rw [send_eval (hf.continuousOn (s:=Set.univ)) (fun _ => trivial)]
      change line f (s y) ((_root_.stdSimplex.vertex (1 : Fin 2) : BarySimplex 1).val 1) = _
      simp [line]
    · intros
      rfl

lemma line_inside {U : Set E} (hf : Continuous f) (hc : IsCycle c) (h : On U c)
    (good : ∀ x ∈ U, ∀ r ∈ Icc (0:ℝ) 1, line f x r ∈ X) :
    Fills X (c - send f j c) :=
  line_fill hf hc fun s hs x => good _ (h s hs x)

lemma cone (hc : Closed c) {p : E} (hp : p ∈ X)
    (good : ∀ s, c s ≠ 0 → ∀ x, ∀ r ∈ Icc (0:ℝ) 1,
      line (fun _ => p) (s x) r ∈ X) : Fills X c :=
  (line_fill continuous_const hc.1 good).plus (Fills.constant hc hp)

lemma fill_all (hc : Closed c) : Fills Set.univ c :=
  cone hc (p:=(0:E)) trivial fun _ _ _ _ _ => trivial

lemma fill_convex (cv : Convex ℝ X) (ne : X.Nonempty) (h : On X c)
    (hc : Closed c) : Fills X c := by
  obtain ⟨p,hp⟩ := ne
  apply cone hc hp
  intro s hs x r hr
  rw [line,smul_sub,show s x + (r • p - r • s x) = (1-r) • s x + r • p by
    rw [sub_smul,one_smul]; abel]
  exact cv (h s hs x) hp (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

end Segment

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {j r : ℕ} {U V X : Set E}

def Acyclic (U : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain j E, On U z → Closed z → Fills U z

def RankOne (U : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain j E, On U z → Closed z → ¬ Fills U z →
  ∀ c : Chain j E, On U c → Closed c → ∃ s : ℚ, Fills U (c-s • z)

def Profile (U : Set E) (r : ℕ) : Prop :=
  ∀ j, (j+1 ≠ r → Acyclic U j) ∧ RankOne U j

lemma profile_empty : Profile (∅ : Set E) 0 := by
  have a (j) : Acyclic (∅ : Set E) j := by
    intro z hz _
    rw [hz.empty]
    exact Fills.zero _
  exact fun j => ⟨fun _ => a j,fun z h g nf => (nf (a j z h g)).elim⟩

structure Sides (U V : Set E) (c u v : Chain j E) : Prop where
  left : On U u
  right : On V v
  eqn : Fills (U ∪ V) (c-(u+v))

namespace Sides
variable {c u v z p q : Chain j E}

lemma exist (op : IsOpen U) (oq : IsOpen V) (h : On (U ∪ V) c) (g : Closed c) :
    ∃ u v, Sides U V c u v := by
  cases j with
  | zero =>
    have a : Cut U V c := by
      apply Cut.of_small
      intro s hs
      let t : BarySimplex 0 := _root_.stdSimplex.vertex 0
      rcases h.support hs t with hy|hy
      · exact .inl fun y => by rw [CycleSources.baryZero_eq y t]; exact hy
      · exact .inr fun y => by rw [CycleSources.baryZero_eq y t]; exact hy
    obtain ⟨u,v,hu,hv,rfl⟩ := a
    exact ⟨_,_,hu,hv,by rw [sub_self]; exact Fills.zero _⟩
  | succ j =>
    have b : Cut U V (boundary j c) := by rw [show boundary j c = 0 from g.1]; exact Cut.zero _ _
    obtain ⟨w,hw,u,v,hu,hv,e⟩ :=
      Cut.split h op oq h inter_subset_right inter_subset_right b
    exact ⟨_,_,hu,hv,w,hw,by rw [← e]; abel⟩

lemma diff (a : Sides U V c u v) (b : Sides U V z p q) (s : ℚ) :
    Sides U V (c-s • z) (u-s • p) (v-s • q) := by
  obtain ⟨r,hr,er⟩ := a.eqn
  obtain ⟨w,hw,ew⟩ := b.eqn
  refine ⟨a.left.sub (b.left.scale s),a.right.sub (b.right.scale s),_,hr.sub (hw.scale s),?_⟩
  rw [map_sub,map_smul,er,ew,smul_sub,smul_add]
  abel

lemma close (a : Sides U V c u v) (g : Closed c) : Closed (u+v) := by
  obtain ⟨w,_,e⟩ := a.eqn
  have b := g.sub (Closed.bd w)
  rwa [e,sub_sub_cancel] at b

lemma join (a : Sides U V c u v) {p q : Chain j E}
    (l : Fills U p) (r : Fills V q) (e : p+q = u+v) : Fills (U ∪ V) c := by
  apply a.eqn.plus
  rw [← e]
  exact (l.mono subset_union_left).add (r.mono subset_union_right)

variable (al : ∀ j, Acyclic U j) (ar : ∀ j, Acyclic V j)
include al ar

lemma if_zero {c u v : Chain 0 E} (a : Sides U V c u v) (g : Closed c)
    (zero : wt 0 u = 0) : Fills (U ∪ V) c := by
  have z := (a.close g).2 rfl
  rw [map_add,zero,zero_add] at z
  exact a.join (al _ _ a.left ⟨trivial,fun _ => zero⟩)
    (ar _ _ a.right ⟨trivial,fun _ => z⟩) rfl

lemma at_zero {c u v : Chain 0 E} (a : Sides U V c u v) (g : Closed c)
    (hp : (U ∩ V).Nonempty) : Fills (U ∪ V) c := by
  obtain ⟨x,hx⟩ := hp
  let w := wt 0 u • point 0 x
  have hw : wt 0 w = wt 0 u := by simp [w,point_wt]
  have z := (a.close g).2 rfl
  rw [map_add] at z
  have gl : Closed (u-w) := ⟨trivial,fun _ => by rw [map_sub,hw,sub_self]⟩
  have gr : Closed (w+v) := ⟨trivial,fun _ => by rw [map_add,hw,z]⟩
  exact a.join (al _ _ (a.left.sub ((point_on hx.1 0).scale _)) gl)
    (ar _ _ (((point_on hx.2 0).scale _).add a.right) gr) (by abel)

omit al ar in
lemma balance {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c) :
    boundary j v = -boundary j u := by
  have h : boundary j (u+v) = 0 := (a.close g).1
  rw [map_add,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

omit al ar in
lemma cut_on {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c) :
    On (U ∩ V) (boundary j u) := by
  have h := a.right.bd.neg
  rw [a.balance g,neg_neg] at h
  exact a.left.bd.both h

lemma at_pos {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c)
    (hf : Fills (U ∩ V) (boundary j u)) : Fills (U ∪ V) c := by
  obtain ⟨w,hw,e⟩ := hf
  have gl : Closed (u-w) := Closed.pos (by rw [map_sub,e,sub_self])
  have gr : Closed (w+v) := Closed.pos (by rw [map_add,e,a.balance g,add_neg_cancel])
  exact a.join (al _ _ (a.left.sub (hw.mono inter_subset_left)) gl)
    (ar _ _ ((hw.mono inter_subset_right).add a.right) gr) (by abel)

end Sides

lemma profile_union (op : IsOpen U) (oq : IsOpen V)
    (al : ∀ j, Acyclic U j) (ar : ∀ j, Acyclic V j)
    (h : Profile (U ∩ V) r) (ne : r ≠ 0 → (U ∩ V).Nonempty) :
    Profile (U ∪ V) (r+1) := by
  intro j
  constructor
  · intro hj c hc gc
    obtain ⟨u,v,a⟩ := Sides.exist op oq hc gc
    cases j with
    | zero => exact a.at_zero al ar gc (ne (by omega))
    | succ j => exact a.at_pos al ar gc ((h j).1 (by omega) _ (a.cut_on gc) (Closed.bd _))
  · intro z hz gz nf c hc gc
    obtain ⟨u,v,a⟩ := Sides.exist op oq hc gc
    obtain ⟨p,q,b⟩ := Sides.exist op oq hz gz
    cases j with
    | zero =>
      have nz : wt 0 p ≠ 0 := fun e => nf (b.if_zero al ar gz e)
      let s := wt 0 u / wt 0 p
      refine ⟨s,(a.diff b s).if_zero al ar (gc.sub (gz.scale s)) ?_⟩
      rw [map_sub,map_smul,smul_eq_mul,show s * wt 0 p = wt 0 u from div_mul_cancel₀ _ nz,sub_self]
    | succ j =>
      have nb : ¬ Fills (U ∩ V) (boundary j p) := fun f => nf (b.at_pos al ar gz f)
      obtain ⟨s,fs⟩ := (h j).2 _ (b.cut_on gz) (Closed.bd _) nb _ (a.cut_on gc) (Closed.bd _)
      refine ⟨s,(a.diff b s).at_pos al ar (gc.sub (gz.scale s)) ?_⟩
      rwa [map_sub,map_smul]

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {I : Finset ι} {i : ι} {S : Set ℝ}

def outside (a b : ι → ℝ) (I : Finset ι) : Set (ι → ℝ) :=
  {x | ∃ i ∈ I, x i < a i ∨ b i < x i}

def slab (i : ι) (S : Set ℝ) : Set (ι → ℝ) := {x | x i ∈ S}

omit [Fintype ι] in
lemma outside_open (a b : ι → ℝ) (I : Finset ι) : IsOpen (outside a b I) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨i,hi,e⟩
  refine ⟨(fun y : ι → ℝ => y i) ⁻¹' (Iio (a i) ∪ Ioi (b i)),
    fun y hy => ⟨i,hi,hy⟩,?_,e⟩
  exact (isOpen_Iio.union isOpen_Ioi).preimage (continuous_apply i)

omit [Fintype ι] in
lemma slab_open (op : IsOpen S) (i : ι) : IsOpen (slab i S) :=
  op.preimage (continuous_apply i)

omit [Fintype ι] in
lemma slab_convex (cs : Convex ℝ S) (i : ι) : Convex ℝ (slab i S) :=
  fun _ hx _ hy _ _ p q e => cs hx hy p q e

lemma spread_coordinate (hi : i ∉ I) (a b : ι → ℝ) (cs : Convex ℝ S) (ne : S.Nonempty)
    (j : ℕ) : Acyclic (outside a b I ∪ slab i S) j := by
  classical
  intro c hc gc
  obtain ⟨t,ht⟩ := ne
  let f : (ι → ℝ) → (ι → ℝ) := fun x => Function.update x i t
  have df : Continuous f := continuous_id.update i continuous_const
  have h : MapsTo f (outside a b I ∪ slab i S) (slab i S) := by
    intro x _
    change Function.update x i t i ∈ S
    simpa only [Function.update_self] using ht
  have g (x) (hx : x ∈ outside a b I ∪ slab i S) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      line f x r ∈ outside a b I ∪ slab i S := by
    rcases hx with ⟨k,hk,e⟩|hx
    · left
      refine ⟨k,hk,?_⟩
      have hki : k ≠ i := by rintro rfl; exact hi hk
      have eq : line f x r k = x k := by simp [line,f,hki]
      rwa [eq]
    · right
      rw [line,smul_sub,show x + (r • f x - r • x) = (1-r) • x + r • f x by
        rw [sub_smul,one_smul]; abel]
      exact slab_convex cs i hx (h (Or.inr hx)) (sub_nonneg.mpr hr.2)
        hr.1 (sub_add_cancel _ _)
  apply (line_inside df gc.1 hc g).plus
  have nt : (slab i S).Nonempty := ⟨fun _ => t,ht⟩
  exact (fill_convex (slab_convex cs i) nt (hc.send_to df.continuousOn h)
    (send_closed gc df.continuousOn hc)).mono subset_union_right

lemma outside_profile (ab : a ≤ b) (I : Finset ι) :
    Profile (outside a b I) I.card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [show outside a b ∅ = ∅ by ext; simp [outside],Finset.card_empty]
    exact profile_empty
  | @insert i I hi ih =>
    let D := outside a b I
    let U := D ∪ slab i (Iio (a i))
    let V := D ∪ slab i (Ioi (b i))
    have inter : U ∩ V = D := by
      ext x
      constructor
      · rintro ⟨h|h,g|g⟩
        · exact h
        · exact h
        · exact g
        · exact False.elim ((not_lt.mpr (ab i)) (lt_trans (show b i < x i from g)
            (show x i < a i from h)))
      · exact fun h => ⟨.inl h,.inl h⟩
    have union : outside a b (insert i I) = U ∪ V := by
      ext x
      constructor
      · rintro ⟨k,hk,e⟩
        rcases Finset.mem_insert.mp hk with rfl|h
        · exact e.elim (fun m => .inl (.inr m)) (fun m => .inr (.inr m))
        · exact .inl (.inl ⟨k,h,e⟩)
      · have h : x ∈ D → x ∈ outside a b (insert i I) := by
          rintro ⟨k,hk,e⟩
          exact ⟨k,Finset.mem_insert_of_mem hk,e⟩
        rintro ((g|g)|(g|g))
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inl g⟩
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inr g⟩
    rw [union,Finset.card_insert_of_notMem hi]
    have op : IsOpen D := outside_open _ _ _
    refine profile_union (op.union (slab_open isOpen_Iio _))
      (op.union (slab_open isOpen_Ioi _))
      (spread_coordinate hi a b (convex_Iio _) Set.nonempty_Iio)
      (spread_coordinate hi a b (convex_Ioi _) Set.nonempty_Ioi) ?_ ?_
    · rwa [inter]
    · rw [inter]
      intro pos
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero pos)
      exact ⟨fun _ => a k - 1,k,hk,.inl (sub_lt_self _ zero_lt_one)⟩

lemma box_profile (ab : a ≤ b) :
    Profile (Icc a b)ᶜ (Fintype.card ι) := by
  have eq : (Icc a b)ᶜ = outside a b Finset.univ := by
    ext x
    change ¬ (a ≤ x ∧ x ≤ b) ↔ ∃ i ∈ (Finset.univ : Finset ι), x i < a i ∨ b i < x i
    constructor
    · intro h
      by_contra hn
      have e (i) : ¬ x i < a i ∧ ¬ b i < x i := not_or.mp (fun g => hn ⟨i,Finset.mem_univ i,g⟩)
      exact h ⟨fun i => le_of_not_gt (e i).1,fun i => le_of_not_gt (e i).2⟩
    · rintro ⟨i,_,h|h⟩ ⟨l,r⟩
      · exact (not_lt.mpr (l i)) h
      · exact (not_lt.mpr (r i)) h
  rw [eq]
  exact outside_profile ab _

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j m : ℕ}
    {X Y A B K L O : Set E} {P Q : Set F}

lemma bd_bd (j : ℕ) (c : Chain (j+2) E) : boundary j (boundary (j+1) c) = 0 :=
  WordPrism.edge_square j c

structure Rel (X K : Set E) (c : Chain (j+1) E) : Prop where
  inside : On X c
  bd : On Kᶜ (boundary j c)

def Van (X K : Set E) (c : Chain j E) : Prop :=
  ∃ w, On X w ∧ On Kᶜ (c-boundary j w)

def TrivAt (X K : Set E) (j : ℕ) : Prop :=
  ∀ c : Chain (j+1) E, Rel X K c → Van X K c

def TopOne (X K : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain (j+1) E, Rel X K z → ¬ Van X K z →
  ∀ c : Chain (j+1) E, Rel X K c → ∃ r : ℚ, Van X K (c-r • z)

structure Facts (m : ℕ) (X K : Set E) : Prop where
  off : ∀ j, j+1 ≠ m → TrivAt X K j
  rank : ∀ j, TopOne X K j
  persist : ∀ {j : ℕ} {c : Chain (j+1) E}, Rel X K c → ∀ x ∈ K, Van X {x} c → Van X K c

namespace Rel
variable {c d : Chain (j+1) E}

lemma restrict (h : Rel X K c) (g : L ⊆ K) : Rel X L c :=
  ⟨h.inside,h.bd.mono (compl_subset_compl.mpr g)⟩

lemma sub (h : Rel X K c) (g : Rel X K d) : Rel X K (c-d) :=
  ⟨h.inside.sub g.inside,by rw [map_sub]; exact h.bd.sub g.bd⟩

lemma add (h : Rel X K c) (g : Rel X K d) : Rel X K (c+d) :=
  ⟨h.inside.add g.inside,by rw [map_add]; exact h.bd.add g.bd⟩

lemma scale (h : Rel X K c) (r : ℚ) : Rel X K (r • c) :=
  ⟨h.inside.scale _,by rw [map_smul]; exact h.bd.scale r⟩

lemma cycle (h : On X c) (g : boundary j c = 0) (K : Set E) : Rel X K c :=
  ⟨h,by rw [g]; exact On.zero _⟩

lemma send_to [Zero F] {f : E → F} (h : Rel X K c) (df : ContinuousOn f X)
    (hf : MapsTo f X P) (hp : ∀ x ∈ X, x ∉ K → f x ∉ Q) : Rel P Q (send f (j+1) c) :=
  ⟨h.inside.send_to df hf,by
    rw [send_bd df h.inside]
    exact h.inside.bd.send_carrier df h.bd hp⟩

end Rel

namespace Van
variable {c d : Chain j E}

lemma mono (h : Van X K c) (s : X ⊆ Y) : Van Y K c := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u,hu.mono s,e⟩

lemma restrict (h : Van X K c) (s : L ⊆ K) : Van X L c := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u,hu,e.mono (compl_subset_compl.mpr s)⟩

lemma off (h : On Kᶜ c) (X : Set E) : Van X K c :=
  ⟨0,On.zero _,by rw [map_zero,sub_zero]; exact h⟩

lemma zero (X K : Set E) : Van X K (0 : Chain j E) := off (On.zero _) X

lemma empty (X : Set E) (c : Chain j E) : Van X ∅ c :=
  off (by rw [compl_empty]; exact On.univ _) _

lemma sub (h : Van X K c) (g : Van X K d) : Van X K (c-d) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  refine ⟨_,hu.sub hv,?_⟩
  rw [map_sub]
  convert h.sub g using 1
  abel

lemma add (h : Van X K c) (g : Van X K d) : Van X K (c+d) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  refine ⟨_,hu.add hv,?_⟩
  rw [map_add]
  convert h.add g using 1
  abel

lemma scale (h : Van X K c) (r : ℚ) : Van X K (r • c) := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,hu.scale r,by rw [map_smul,← smul_sub]; exact h.scale r⟩

lemma cancel {s : ℚ} (h : Van X K (s • c)) (hs : s ≠ 0) : Van X K c := by
  simpa only [inv_smul_smul₀ hs] using h.scale s⁻¹

lemma plus (h : Van X K (c-d)) (g : Van X K d) : Van X K c := by
  simpa only [sub_add_cancel] using h.add g

lemma bd {u : Chain (j+1) E} (h : On X u) (K : Set E) : Van X K (boundary j u) :=
  ⟨_,h,by rw [sub_self]; exact On.zero _⟩

lemma near [T2Space E] {x : E} (h : Van X {x} c) : ∀ᶠ y in 𝓝 x, Van X {y} c := by
  obtain ⟨u,hu,g⟩ := h
  exact g.near.mono fun _ hy => ⟨u,hu,hy⟩

lemma send_to [Zero F] {f : E → F} (v : Van X K c) (h : On X c)
    (df : ContinuousOn f X) (hf : MapsTo f X P)
    (hp : ∀ x ∈ X, x ∉ K → f x ∉ Q) : Van P Q (send f j c) := by
  obtain ⟨u,hu,g⟩ := v
  refine ⟨_,hu.send_to df hf,?_⟩
  rw [send_bd df hu,← map_sub]
  exact (h.sub hu.bd).send_carrier df g hp

lemma fill_bd {z : Chain (j+1) E} (v : Van X K z) : Fills Kᶜ (boundary j z) := by
  obtain ⟨u,_,h⟩ := v
  exact ⟨_,h,by rw [map_sub,bd_bd,sub_zero]⟩

lemma of_fill_bd {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {K : Set D}
    {z : Chain (j+1) D} (h : Fills Kᶜ (boundary j z)) : Van Set.univ K z := by
  obtain ⟨u,hu,e⟩ := h
  have g : Closed (z-u) := Closed.pos (by rw [map_sub,e,sub_self])
  obtain ⟨w,hw,b⟩ := fill_all g
  exact ⟨w,hw,by rw [b,sub_sub_cancel]; exact hu⟩

lemma excise (o : IsOpen O) (ck : IsClosed K) (s : K ⊆ O)
    (v : Van X K c) (h : On (X ∩ O) c) : Van (X ∩ O) K c := by
  obtain ⟨w,hw,e⟩ := v
  have b : Cut (X ∩ O) (X ∩ Kᶜ) (boundary j w) :=
    ⟨c,boundary j w - c,h,(hw.bd.sub (h.mono inter_subset_left)).both
      (by rw [← neg_sub]; exact e.neg),by abel⟩
  have cov : On (O ∪ Kᶜ) w := by
    intro t _ y
    exact (em (t y ∈ K)).elim (fun m => Or.inl (s m)) Or.inr
  obtain ⟨d,_,u,r,hu,hr,eq⟩ := Cut.split hw o ck.isOpen_compl cov Subset.rfl Subset.rfl b
  have rel := congrArg (boundary j) eq
  rw [map_sub,bd_bd,sub_zero,map_add] at rel
  refine ⟨u,hu,?_⟩
  have e' := e.add (hr.bd.mono inter_subset_right)
  rw [rel] at e'
  convert e' using 1
  abel

end Van

lemma Rel.localize {c : Chain (j+1) E} (h : Rel X K c)
    (o : IsOpen O) (ck : IsClosed K) (s : K ⊆ O) :
    ∃ u, Rel (X ∩ O) K u ∧ Van X K (c-u) := by
  have b : Cut (X ∩ O) (X ∩ Kᶜ) (boundary j c) :=
    ⟨0,_,On.zero _,h.inside.bd.both h.bd,(zero_add _).symm⟩
  have cov : On (O ∪ Kᶜ) c := by
    intro t _ y
    exact (em (t y ∈ K)).elim (fun m => Or.inl (s m)) Or.inr
  obtain ⟨w,hw,u,r,hu,hr,eq⟩ :=
    Cut.split h.inside o ck.isOpen_compl cov Subset.rfl Subset.rfl b
  have rel := congrArg (boundary j) eq
  rw [map_sub,bd_bd,sub_zero,map_add] at rel
  refine ⟨u,⟨hu,?_⟩,w,hw,?_⟩
  · have e' := h.bd.sub (hr.bd.mono inter_subset_right)
    rw [rel,add_sub_cancel_right] at e'
    exact e'
  · rw [sub_right_comm,eq,add_sub_cancel_left]
    exact hr.mono inter_subset_right

lemma Van.union_of_triv {c : Chain (j+1) E} (ck : IsClosed K) (cl : IsClosed L)
    (tr : TrivAt X (K ∩ L) (j+1)) (hc : On X c) (a : Van X K c) (b : Van X L c) :
    Van X (K ∪ L) c := by
  obtain ⟨u,hu,h⟩ := a
  obtain ⟨v,hv,g⟩ := b
  have cut : Cut (X ∩ Kᶜ) (X ∩ Lᶜ) (boundary (j+1) (u-v)) :=
    ⟨_,_,((hc.sub hu.bd).both h).neg,(hc.sub hv.bd).both g,by rw [map_sub]; abel⟩
  have r : Rel X (K ∩ L) (u-v) := by
    refine ⟨hu.sub hv,?_⟩
    rw [map_sub]
    have a := g.mono (compl_subset_compl.mpr (show K ∩ L ⊆ L from inter_subset_right))
    have b := h.mono (compl_subset_compl.mpr (show K ∩ L ⊆ K from inter_subset_left))
    convert a.sub b using 1
    abel
  obtain ⟨w,hw,ew⟩ := tr _ r
  rw [compl_inter] at ew
  have cut' : Cut (X ∩ Kᶜ) (X ∩ Lᶜ)
      (boundary (j+1) (u-v-boundary (j+2) w)) := by
    rw [map_sub,bd_bd,sub_zero]
    exact cut
  obtain ⟨d,_,p,q,hp,hq,eq⟩ :=
    Cut.split (r.inside.sub hw.bd) ck.isOpen_compl cl.isOpen_compl ew Subset.rfl Subset.rfl cut'
  have e := congrArg (boundary (j+1)) eq
  simp only [map_sub,map_add,bd_bd,sub_zero] at e
  have e' : boundary (j+1) (u-p) = boundary (j+1) (v+q) := by
    rw [map_sub,map_add]
    exact sub_eq_iff_eq_add.mpr (by rw [← sub_add_cancel (boundary (j+1) u) (boundary (j+1) v),e]; abel)
  refine ⟨_,hu.sub (hp.mono inter_subset_left),?_⟩
  rw [compl_union]
  apply On.both
  · rw [map_sub]
    convert h.add (hp.bd.mono inter_subset_right) using 1
    abel
  · rw [e',map_add]
    convert g.sub (hq.bd.mono inter_subset_right) using 1
    abel

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

section Coord
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {m : ℕ}

lemma facts_of_profile (h : Profile Kᶜ m)
    (p : ∀ {j : ℕ} {c : Chain (j+1) E}, Rel univ K c → ∀ x ∈ K,
      Van univ {x} c → Van univ K c) : Facts m univ K := by
  refine ⟨?_,?_,p⟩
  · intro j ne c g
    exact Van.of_fill_bd ((h j).1 ne _ g.bd (Closed.bd _))
  · intro j z hz nz c hc
    obtain ⟨r,u⟩ := (h j).2 _ hz.bd (Closed.bd _) (fun f => nz (Van.of_fill_bd f))
      _ hc.bd (Closed.bd _)
    exact ⟨r,Van.of_fill_bd (by rw [map_sub,map_smul]; exact u)⟩

def dil (p : E) (s : ℝ) (x : E) := x + s • (x-p)

lemma dil_cont (p : E) (s : ℝ) : Continuous (dil p s) :=
  continuous_id.add (continuous_const.smul (continuous_id.sub continuous_const))

lemma dil_far {p : E} {D : Set E} (hD : IsCompact D) (hp : p ∉ D) (hK : IsCompact K) :
    ∃ s : ℝ, 0 ≤ s ∧ MapsTo (dil p s) D Kᶜ := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hD.isClosed.isOpen_compl.mem_nhds hp)
  obtain ⟨R,hR,sR⟩ := hK.isBounded.subset_ball_lt 0 p
  let s := R/r
  have hs : 0 ≤ s := le_of_lt (div_pos hR hr)
  refine ⟨s,hs,?_⟩
  intro x hx hk
  have e : dil p s x - p = (1+s) • (x-p) := by
    rw [dil,add_smul,one_smul]
    abel
  have a : r ≤ dist x p := le_of_not_gt (fun g => (sub (Metric.mem_ball.mpr g)) hx)
  have b := Metric.mem_ball.mp (sR hk)
  rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1+s),
    ← dist_eq_norm] at b
  have f : R ≤ s * dist x p := by
    calc
      R = s * r := (div_mul_cancel₀ R hr.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left a hs
  rw [add_mul,one_mul] at b
  linarith

lemma dil_compl (cv : Convex ℝ K) {p : E} (hp : p ∈ K) {s : ℝ} (hs : 0 ≤ s)
    {x : E} (hx : x ∉ K) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    line (dil p s) x r ∉ K := by
  intro h
  let t := r*s
  have t0 : 0 ≤ t := mul_nonneg hr.1 hs
  have o : 0 < 1+t := by linarith
  have a : (1+t)⁻¹ + t/(1+t) = 1 := by
    rw [← one_div,← add_div,div_self o.ne']
  have k := cv h hp (inv_nonneg.mpr o.le) (div_nonneg t0 o.le) a
  apply hx
  have e : (1+t)⁻¹ • line (dil p s) x r + (t/(1+t)) • p = x := by
    have el : line (dil p s) x r = (1+t) • x - t • p := by
      rw [line,dil,add_sub_cancel_left,smul_smul,add_smul,one_smul,smul_sub]
      unfold t
      abel
    rw [el,smul_sub,inv_smul_smul₀ o.ne',smul_smul,mul_comm (1+t)⁻¹ t,← div_eq_mul_inv,
      sub_add_cancel]
  rwa [e] at k

lemma persist_convex (cv : Convex ℝ K) (hK : IsCompact K)
    {j : ℕ} {c : Chain (j+1) E} (h : Rel univ K c) (p : E) (hp : p ∈ K)
    (v : Van univ {p} c) : Van univ K c := by
  obtain ⟨u,hu,e⟩ := v.fill_bd
  obtain ⟨s,hs,m⟩ := dil_far (compact_carrier u) (misses.mp hu) hK
  have df := dil_cont p s
  apply Van.of_fill_bd
  apply (line_inside df (WordPrism.edge_cycle j c) h.bd (fun _ hx => dil_compl cv hp hs hx)).plus
  rw [← e]
  exact (Fills.bd (on_carrier u)).send_to df.continuousOn m

end Coord

lemma coord_facts {ι : Type} [Fintype ι] {a b : ι → ℝ} (ab : a ≤ b) :
    Facts (Fintype.card ι) univ (Icc a b) :=
  facts_of_profile (box_profile ab) (persist_convex (convex_Icc _ _) isCompact_Icc)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {X : Set E}

structure Window (X : Set E) (F : Type) [TopologicalSpace F] where
  O : Set E
  op : IsOpen O
  f : E → F
  g : F → E
  df : ContinuousOn f (X ∩ O)
  dg : Continuous g
  hits : ∀ y, g y ∈ X ∩ O
  left : ∀ x ∈ X ∩ O, g (f x) = x
  right : ∀ y, f (g y) = y

namespace Window
variable (w : Window X F) {B : Set F} {j m : ℕ}

def dom := X ∩ w.O

lemma dom_mem (y : F) : w.g y ∈ w.dom := w.hits y

lemma inj : Function.Injective w.g := Function.LeftInverse.injective w.right

lemma image_dom (B : Set F) : w.g '' B ⊆ w.dom := image_subset_iff.mpr fun y _ => w.hits y

lemma image_x (B : Set F) : w.g '' B ⊆ X := (w.image_dom B).trans inter_subset_left

lemma image_o (B : Set F) : w.g '' B ⊆ w.O := (w.image_dom B).trans inter_subset_right

lemma avoid (x : E) (hx : x ∈ w.dom) (h : x ∉ w.g '' B) : w.f x ∉ B :=
  fun m => h ⟨_,m,w.left x hx⟩

lemma avoid_back (y : F) (_ : y ∈ (univ : Set F)) (h : y ∉ B) : w.g y ∉ w.g '' B :=
  by
    rintro ⟨z,hz,e⟩
    exact h (w.inj e ▸ hz)

variable [Zero E] [Zero F]

omit [Zero E] in
lemma transfer_rel {c : Chain (j+1) E} (h : Rel w.dom (w.g '' B) c) :
    Rel univ B (send w.f (j+1) c) :=
  h.send_to w.df (fun _ _ => trivial) w.avoid

lemma transfer_van {c : Chain j E} (h : On w.dom c) :
    Van w.dom (w.g '' B) c ↔ Van univ B (send w.f j c) := by
  constructor
  · intro v
    exact v.send_to h w.df (fun _ _ => trivial) w.avoid
  · intro v
    have k := v.send_to (On.univ _) w.dg.continuousOn
      (show MapsTo w.g univ w.dom from fun y _ => w.hits y) w.avoid_back
    rwa [send_back (Y:=Set.univ) w.df w.dg.continuousOn (fun _ _ => trivial) w.left h] at k

lemma local_facts (h : Facts m univ B) :
    Facts m w.dom (w.g '' B) := by
  constructor
  · intro j hj c hc
    exact (w.transfer_van hc.inside).mpr (h.off _ hj _ (w.transfer_rel hc))
  · intro j z hz nz c hc
    obtain ⟨r,hr⟩ := h.rank _ _ (w.transfer_rel hz)
      (fun e => nz ((w.transfer_van hz.inside).mpr e)) _ (w.transfer_rel hc)
    refine ⟨r,(w.transfer_van (hc.sub (hz.scale r)).inside).mpr ?_⟩
    rwa [map_sub,map_smul]
  · intro j c hc x hx v
    obtain ⟨y,hy,rfl⟩ := hx
    apply (w.transfer_van hc.inside).mpr
    apply h.persist (w.transfer_rel hc) y hy
    apply (w.transfer_van hc.inside).mp
    rwa [Set.image_singleton]

end Window

lemma Facts.globalize [T1Space E] {O K : Set E} (op : IsOpen O) (ck : IsClosed K) (s : K ⊆ O)
    {m : ℕ} (h : Facts m (X ∩ O) K) : Facts m X K := by
  constructor
  · intro j hj c hc
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    exact e.plus ((h.off _ hj _ hd).mono inter_subset_left)
  · intro j z hz nz c hc
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    obtain ⟨u,hu,g⟩ := hz.localize op ck s
    obtain ⟨r,hr⟩ := h.rank _ _ hu (fun v => nz (g.plus (v.mono inter_subset_left))) _ hd
    refine ⟨r,Van.plus (d:=d-r • u) ?_ (hr.mono inter_subset_left)⟩
    have k := e.sub (g.scale r)
    rw [smul_sub] at k
    convert k using 1
    abel
  · intro j c hc x hx v
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    have t := v.sub (e.restrict (singleton_subset_iff.mpr hx))
    rw [sub_sub_cancel] at t
    have u := t.excise op isClosed_singleton (singleton_subset_iff.mpr (s hx)) hd.inside
    exact e.plus ((h.persist hd x hx u).mono inter_subset_left)

lemma Window.facts [T2Space E] [Zero E] [Zero F] (w : Window X F) {B : Set F}
    (hb : IsCompact B) {m : ℕ} (h : Facts m univ B) : Facts m X (w.g '' B) :=
  (w.local_facts h).globalize w.op (hb.image w.dg).isClosed (w.image_o B)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {m j : ℕ} {X K L D : Set E}

lemma compact_fold (h : IsCompact K) (P : Set E → Prop) (e : P ∅)
    (step : ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B)) :
    ∃ T, K ⊆ T ∧ P T := by
  let p := fun S : Set E => ∃ B, S ⊆ B ∧ ∀ T, P T → P (T ∪ B)
  have a : p K := by
    refine h.induction_on (p:=p) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,fun T ht => by rw [union_empty]; exact ht⟩
    · rintro U V s ⟨B,t,u⟩
      exact ⟨B,s.trans t,u⟩
    · rintro U V ⟨A,s,u⟩ ⟨B,t,v⟩
      exact ⟨A ∪ B,union_subset_union s t,fun T ht => by rw [← union_assoc]; exact v _ (u _ ht)⟩
    · intro x hx
      obtain ⟨B,g,d⟩ := step x hx
      exact ⟨B,g,B,Subset.rfl,d⟩
  obtain ⟨B,s,g⟩ := a
  exact ⟨B,s,by simpa only [empty_union] using g _ e⟩

def High (m : ℕ) (X K : Set E) : Prop := ∀ j, m < j+1 → TrivAt X K j

lemma high_empty : High m X ∅ := fun _ _ _ _ => Van.empty _ _

lemma Facts.high (h : Facts m X K) : High m X K := fun _ hj => h.off _ hj.ne'

lemma High.union (h : High m X K) (g : High m X L) (f : High m X (K ∩ L))
    (ck : IsClosed K) (cl : IsClosed L) : High m X (K ∪ L) := by
  intro j hj c hc
  refine Van.union_of_triv ck cl (f _ (by omega)) hc.inside
    (h j hj c (hc.restrict subset_union_left)) (g j hj c (hc.restrict subset_union_right))

lemma High.extend [T2Space E]
    (h : IsCompact K) (P : Set E → Prop) (emp : P ∅)
    (step : ∀ (D : Set E), IsOpen D → K ⊆ D →
      ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, IsCompact B ∧ B ⊆ D ∧ High m X B ∧
        ∀ T, IsCompact T → P T → High m X (T ∩ B) ∧ P (T ∪ B)) :
    High m X K := by
  intro j hj c hc
  let D := (carrier (boundary j c))ᶜ
  have op : IsOpen D := (compact_carrier _).isClosed.isOpen_compl
  have ks : K ⊆ D := fun x hx hy => hc.bd.carrier_sub hy hx
  let Q := fun T : Set E => IsCompact T ∧ T ⊆ D ∧ High m X T ∧ P T
  have f (x) (hx : x ∈ K) : ∃ B ∈ 𝓝[K] x, ∀ T, Q T → Q (T ∪ B) := by
    obtain ⟨B,n,cB,sB,hB,v⟩ := step D op ks x hx
    refine ⟨B,n,?_⟩
    rintro T ⟨cT,sT,hT,pT⟩
    obtain ⟨i,p⟩ := v T cT pT
    exact ⟨cT.union cB,union_subset sT sB,hT.union hB i cT.isClosed cB.isClosed,p⟩
  obtain ⟨B,s,_,d,v,_⟩ := compact_fold h Q ⟨isCompact_empty,empty_subset _,high_empty,emp⟩ f
  exact (v j hj c ⟨hc.inside,(on_carrier _).mono fun x hx hy => d hy hx⟩).restrict s

variable {ι : Type} [Fintype ι]

open Metric in
lemma coord_basis {y : ι → ℝ} {T : Set (ι → ℝ)} (ht : T ∈ 𝓝 y) :
    ∃ a b, a ≤ b ∧ Icc a b ∈ 𝓝 y ∧ Icc a b ⊆ T := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp ht
  let a := fun i => y i - r
  let b := fun i => y i + r
  have eq : closedBall y r = Icc a b := by
    rw [closedBall_pi y hr.le,← pi_univ_Icc]
    simp only [Real.closedBall_eq_Icc,a,b]
  rw [eq] at sub
  exact ⟨a,b,fun i => (sub_le_self (y i) hr.le).trans (le_add_of_nonneg_right hr.le),
    eq ▸ closedBall_mem_nhds y hr,sub⟩

namespace Window
variable (w : Window X (ι → ℝ))

def box (a b : ι → ℝ) := w.g '' Icc a b

omit [Fintype ι] in
lemma box_compact (a b : ι → ℝ) : IsCompact (w.box a b) := isCompact_Icc.image w.dg

omit [Fintype ι] in
lemma box_dom (a b : ι → ℝ) : w.box a b ⊆ w.dom := w.image_dom _

omit [Fintype ι] in
lemma box_inter (a b c d : ι → ℝ) :
    w.box a b ∩ w.box c d = w.box (a ⊔ c) (b ⊓ d) := by
  unfold box
  rw [← image_inter w.inj,Icc_inter_Icc]

lemma basis {x : E} (hx : x ∈ w.dom) (hD : D ∈ 𝓝 x) :
    ∃ a b, a ≤ b ∧ w.box a b ∈ 𝓝[X] x ∧ w.box a b ⊆ D := by
  have h : w.g ⁻¹' D ∈ 𝓝 (w.f x) := (w.dg.tendsto _)
    (show D ∈ 𝓝 (w.g (w.f x)) by rw [w.left x hx]; exact hD)
  obtain ⟨a,b,ab,nb,sub⟩ := coord_basis h
  refine ⟨a,b,ab,?_,image_subset_iff.mpr sub⟩
  rw [nhdsWithin_restrict X hx.2 w.op]
  have df := w.df x hx
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (df.preimage_mem_nhdsWithin nb))
    fun y hy => ⟨w.f y,hy.2,w.left y hy.1⟩

variable [T2Space E] [Zero E]

lemma box_facts {a b : ι → ℝ} (h : a ≤ b) : Facts (Fintype.card ι) X (w.box a b) :=
  w.facts isCompact_Icc (coord_facts h)

lemma box_high (a b : ι → ℝ) : High (Fintype.card ι) X (w.box a b) := by
  by_cases h : a ≤ b
  · exact (w.box_facts h).high
  · rw [box,Icc_eq_empty h,image_empty]; exact high_empty

lemma high (h : IsCompact K) (s : K ⊆ w.dom) : High (Fintype.card ι) X K := by
  let P := fun T : Set E => ∀ a b, High (Fintype.card ι) X (T ∩ w.box a b)
  have emp : P ∅ := fun _ _ => by rw [empty_inter]; exact high_empty
  refine High.extend h P emp ?_
  intro D op kd x hx
  obtain ⟨a,b,ab,nb,sb⟩ := w.basis (s hx) (op.mem_nhds (kd hx))
  refine ⟨_,nhdsWithin_mono x (s.trans inter_subset_left) nb,w.box_compact a b,sb,
    w.box_high a b,?_⟩
  intro T cT pT
  refine ⟨pT a b,?_⟩
  intro c d
  rw [union_inter_distrib_right,w.box_inter]
  refine (pT c d).union (w.box_high _ _) ?_
    (cT.isClosed.inter (w.box_compact _ _).isClosed) (w.box_compact _ _).isClosed
  rw [inter_assoc,w.box_inter]
  exact pT _ _

end Window

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {X K : Set E} {j m : ℕ}

/-- Only a real topological atlas is used. The charts cover all of affine space
after shrinking and reparametrization. -/
def Atlas (X : Set E) (m : ℕ) :=
  ∀ x ∈ X, ∃ w : Window X (Fin m → ℝ), x ∈ w.dom

variable [T2Space E] [Zero E]

lemma Atlas.box_near (a : Atlas X m) {x : E} (hx : x ∈ X) {D : Set E} (d : D ∈ 𝓝 x) :
    ∃ w : Window X (Fin m → ℝ), ∃ B ∈ 𝓝[X] x, IsCompact B ∧ B ⊆ w.dom ∧
      B ⊆ D ∧ Facts m X B := by
  obtain ⟨w,hw⟩ := a x hx
  obtain ⟨l,u,lu,n,s⟩ := w.basis hw d
  refine ⟨w,_,n,w.box_compact _ _,w.box_dom _ _,s,?_⟩
  simpa only [Fintype.card_fin] using w.box_facts lu

lemma Atlas.high (a : Atlas X m) (h : IsCompact K) (s : K ⊆ X) : High m X K := by
  refine High.extend h (fun _ => True) trivial ?_
  intro D op kd x hx
  obtain ⟨w,B,n,cB,g,sB,f⟩ := a.box_near (s hx) (op.mem_nhds (kd hx))
  refine ⟨B,nhdsWithin_mono x s n,cB,sB,f.high,fun T cT _ => ⟨?_,trivial⟩⟩
  simpa only [Fintype.card_fin] using w.high (cT.inter_right cB.isClosed)
    (inter_subset_right.trans g)

lemma Atlas.point (a : Atlas X m) {x : E} (hx : x ∈ X) : Facts m X {x} := by
  obtain ⟨w,hw⟩ := a x hx
  have u := w.box_facts (le_refl (w.f x))
  simpa only [Fintype.card_fin,Window.box,Icc_self,image_singleton,w.left x hw] using u

lemma Atlas.detect (a : Atlas X (j+1)) (cX : IsCompact X) {z : Chain (j+1) E}
    (hz : On X z) (v : ∀ x ∈ X, Van X {x} z) : Fills X z := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ X ∧ Van X T z
  have f : ∀ x ∈ X, ∃ B ∈ 𝓝[X] x, ∀ T, P T → P (T ∪ B) := by
    intro x hx
    obtain ⟨u,hu,h⟩ := v x hx
    obtain ⟨w,B,n,cB,sB,s,_⟩ := a.box_near hx
      ((compact_carrier _).isClosed.isOpen_compl.mem_nhds (misses.mp h))
    have b : Van X B z := ⟨u,hu,(on_carrier _).mono fun y hy h' => s h' hy⟩
    have t : B ⊆ X := sB.trans inter_subset_left
    refine ⟨_,n,?_⟩
    rintro T ⟨cT,sT,vT⟩
    refine ⟨cT.union cB,union_subset sT t,Van.union_of_triv cT.isClosed cB.isClosed ?_ hz vT b⟩
    exact a.high (cT.inter_right cB.isClosed) (inter_subset_right.trans t) _ (by omega)
  obtain ⟨T,t,_,_,u,hu,b⟩ := compact_fold cX P
    ⟨isCompact_empty,empty_subset _,Van.empty _ _⟩ f
  refine ⟨u,hu,?_⟩
  have e := (hz.sub hu.bd).both (b.mono (compl_subset_compl.mpr t))
  rw [inter_compl_self] at e
  exact (sub_eq_zero.mp e.empty).symm

lemma Atlas.nonzero (a : Atlas X (j+1)) (cX : IsCompact X) (p : IsPreconnected X)
    {z : Chain (j+1) E} (hz : On X z) (cz : boundary j z = 0) (nz : ¬ Fills X z) :
    ∀ x ∈ X, ¬ Van X {x} z := by
  have l (x) (hx : x ∈ X) : ∀ᶠ y in 𝓝[X] x, Van X {x} z ↔ Van X {y} z := by
    obtain ⟨_,B,n,_,_,_,f⟩ := a.box_near hx univ_mem
    have u := mem_of_mem_nhdsWithin hx n
    have h := Rel.cycle hz cz B
    filter_upwards [n] with y hy
    exact ⟨fun e => (f.persist h x u e).restrict (singleton_subset_iff.mpr hy),
      fun e => (f.persist h y hy e).restrict (singleton_subset_iff.mpr u)⟩
  intro x hx v
  apply nz
  apply a.detect cX hz
  intro y hy
  exact (p.induction₂ (fun u w => Van X {u} z ↔ Van X {w} z) l
    (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm) hx hy).mp v

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap
open CycleSources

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

open Metric

lemma projective_cont {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (h : HolLiftInto X U z) :
    ContinuousOn (fun v => projPt (z v)) U := by
  change ContinuousOn (projPt ∘ z) U
  apply ContinuousOn.comp _ h.2.1.continuousOn (t:={p | p ≠ 0}) (fun y hy => (h.2.2 y hy).1)
  intro u hu
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' hu)

lemma real_patch {E D F : Type} [TopologicalSpace E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃L[ℝ] D) {X V : Set E} {U : Set D} {g : D → E} {h : E → D}
    (ou : IsOpen U) (ov : IsOpen V) (dg : ContinuousOn g U)
    (im : g '' U = X ∩ V) (dh : ContinuousOn h (X ∩ V))
    (left : ∀ y ∈ U, h (g y) = y) (x : E) (hx : x ∈ X ∩ V) :
    ∃ w : Window X F, x ∈ w.dom := by
  have pair (z : E) (hz : z ∈ X ∩ V) : h z ∈ U ∧ g (h z) = z := by
    rw [← im] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [left _ hy]
    exact ⟨hy,rfl⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ou (h x) (pair x hx).1
  let B := ball (h x) r
  let P : OpenPartialHomeomorph D D := OpenPartialHomeomorph.univBall (h x) r
  have fP : ∀ z : D, z ∈ P.source := by simp [P]
  have tP : P.target = B := OpenPartialHomeomorph.univBall_target _ hr
  have hit (y : D) : P y ∈ B := tP ▸ P.map_source (fP y)
  have cp : Continuous P := OpenPartialHomeomorph.continuous_univBall _ _
  obtain ⟨S,os,es⟩ := continuousOn_iff'.mp dh B isOpen_ball
  let W := X ∩ (V ∩ S)
  have wh (u : E) (hu : u ∈ X ∩ V) : u ∈ S ↔ h u ∈ B := by
    have a := Set.ext_iff.mp es u
    simpa only [mem_inter_iff,mem_preimage,hu,and_true] using a.symm
  have ww : W ⊆ X ∩ V := fun _ hu => ⟨hu.1,hu.2.1⟩
  have hB (u : E) (hu : u ∈ W) : h u ∈ B := (wh u (ww hu)).mp hu.2.2
  let f := fun z => e.symm (P.symm (h z))
  let l := fun v => g (P (e v))
  have cf : ContinuousOn f W :=
    e.symm.continuous.comp_continuousOn
      (P.symm.continuousOn.comp (dh.mono ww) (by
        intro z hz
        change h z ∈ P.target
        rw [tP]
        exact hB z hz))
  have cl : Continuous l := dg.comp_continuous (cp.comp e.continuous) (fun u => sub (hit _))
  have hi (u : F) : l u ∈ W := by
    have i : P (e u) ∈ U := sub (hit _)
    have a : l u ∈ X ∩ V := im ▸ mem_image_of_mem g i
    refine ⟨a.1,a.2,(wh _ a).mpr ?_⟩
    rw [show l u = g (P (e u)) from rfl,left _ i]
    exact hit _
  have le (u : E) (hu : u ∈ W) : l (f u) = u := by
    have t : h u ∈ P.target := tP.symm ▸ hB _ hu
    unfold l f
    rw [e.apply_symm_apply,P.right_inv t,(pair _ (ww hu)).2]
  have ri (u : F) : f (l u) = u := by
    unfold l f
    rw [left _ (sub (hit _)),P.left_inv (fP _),e.symm_apply_apply]
  refine ⟨⟨V ∩ S,ov.inter os,f,l,cf,cl,hi,le,ri⟩,hx.1,hx.2,?_⟩
  exact (wh _ hx).mpr (mem_ball_self hr)

lemma complex_atlas {n k : ℕ} {X : Set (HSpace n)} (h : SmoothProj n (k+1) X) :
    Atlas X (2*k+2) := by
  have dim : Module.finrank ℝ (Fin (2*k+2) → ℝ) =
      Module.finrank ℝ (HChartSpace (k+1)) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    unfold HChartSpace
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    omega
  let e := Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr dim)
  intro x hx
  obtain ⟨U,V,z,f,hz,ov,xv,im,df,l,_⟩ := h.2.2 x hx
  exact real_patch e hz.1 ov (projective_cont hz) im df l x ⟨hx,xv⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {X U : Set E} {j : ℕ}
    {z : Chain (j+2) E} {x : E}

lemma Van.flip {m : ℕ} {K : Set E} {a b : Chain m E} (v : Van X K (a-b)) :
    Van X K (b-a) := by
  have h := v.scale (-1)
  rwa [neg_one_smul,neg_sub] at h

lemma Van.join {m : ℕ} {K : Set E} {a b c : Chain m E}
    (v : Van X K (a-b)) (w : Van X K (b-c)) : Van X K (a-c) := by
  simpa only [sub_add_sub_cancel] using v.add w

def Filler (X : Set E) (b : Chain (j+1) E) (x : E) (c : Chain (j+2) E) :=
  On X c ∧ On {x}ᶜ (b-boundary (j+1) c)

lemma Filler.sub {b : Chain (j+1) E} {c d : Chain (j+2) E}
    (h : Filler X b x c) (g : Filler X b x d) : Rel X {x} (c-d) := by
  refine ⟨h.1.sub g.1,?_⟩
  rw [map_sub]
  convert g.2.sub h.2 using 1
  abel

def Family (X U : Set E) (b : Chain (j+1) E) (A : E → Chain (j+2) E) : Prop :=
  ∀ x ∈ U, Filler X b x (A x) ∧ ∀ᶠ y in 𝓝[U] x, Van X {y} (A x - A y)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

lemma On.off_point {c : Chain j E} (h : On Kᶜ c) {x : E} (hx : x ∈ K) : On {x}ᶜ c :=
  h.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hx))

lemma On.all_off {c : Chain j E} (h : ∀ x ∈ K, On {x}ᶜ c) : On Kᶜ c := by
  intro s hs t hx
  exact h (s t) hx s hs t rfl

lemma Van.at_point {c : Chain j E} (h : Van X K c) {x : E} (hx : x ∈ K) :
    Van X {x} c := h.restrict (singleton_subset_iff.mpr hx)

/-- Correct two fillers. The new filler agrees with the first one on K and
the prescribed transition is retained on K ∩ L. The supported correction in
Cut.split is taken in the complement of the overlap. -/
lemma merge_fillers (ck : IsClosed K) (cl : IsClosed L) {c : Chain j E}
    {a b : Chain (j+1) E} {q : Chain (j+2) E}
    (hc : On X c) (ha : On X a) (hb : On X b) (hq : On X q)
    (ea : On Kᶜ (c-boundary j a)) (eb : On Lᶜ (c-boundary j b))
    (eq : On (K ∩ L)ᶜ (a-b-boundary (j+1) q)) :
    ∃ (d : Chain (j+1) E) (t : Chain (j+2) E),
      On X d ∧ On X t ∧ On (K ∪ L)ᶜ (c-boundary j d) ∧
      On Kᶜ (d-a) ∧ On Lᶜ (d-b-boundary (j+1) t) ∧ On (K ∩ L)ᶜ (t-q) := by
  let S := X ∩ (K ∩ L)ᶜ
  have cut : Cut (X ∩ Kᶜ) (X ∩ Lᶜ) (boundary j (a-b-boundary (j+1) q)) :=
    ⟨_,_,((hc.sub ha.bd).both ea).neg,(hc.sub hb.bd).both eb,by
      rw [map_sub,map_sub,bd_bd]; abel⟩
  have onS : On S (a-b-boundary (j+1) q) := ((ha.sub hb).sub hq.bd).both eq
  have e := eq
  rw [compl_inter] at e
  obtain ⟨w,hw,p,r,hp,hr,er⟩ :=
    Cut.split (U := X ∩ Kᶜ) (V := X ∩ Lᶜ) onS ck.isOpen_compl cl.isOpen_compl e
      (fun _ h => ⟨h.1.1,h.2⟩) (fun _ h => ⟨h.1.1,h.2⟩) cut
  have u : On Kᶜ (a-p-a) := by
    convert (hp.mono inter_subset_right).neg using 1
    abel
  have v : On Lᶜ (a-p-b-boundary (j+1) (q+w)) := by
    rw [map_add]
    convert hr.mono inter_subset_right using 1
    rw [show a - p - b - (boundary (j+1) q + boundary (j+1) w) =
        (a-b-boundary (j+1) q-boundary (j+1) w)-p by abel,er]
    abel
  refine ⟨a-p,q+w,ha.sub (hp.mono inter_subset_left),hq.add (hw.mono inter_subset_left),
    ?_,u,v,?_⟩
  · rw [compl_union]
    apply On.both
    · have f := ea.sub u.bd
      rw [map_sub] at f
      convert f using 1
      abel
    · have f := eb.sub v.bd
      rw [map_sub,map_sub,bd_bd] at f
      convert f using 1
      abel
  · rw [add_sub_cancel_left]
    exact hw.mono inter_subset_right

variable [T2Space E] [Zero E]

lemma Atlas.local_top (atlas : Atlas X (j+1)) (ck : IsCompact K)
    (sk : K ⊆ X) {z : Chain (j+1) E} (hz : On X z)
    (v : ∀ x ∈ K, Van X {x} z) : Van X K z := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ X ∧ Van X T z
  have f : ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B) := by
    intro x hx
    obtain ⟨u,hu,h⟩ := v x hx
    obtain ⟨w,B,n,cB,sB,s,_⟩ := atlas.box_near (sk hx)
      ((compact_carrier _).isClosed.isOpen_compl.mem_nhds (misses.mp h))
    have b : Van X B z := ⟨u,hu,(on_carrier _).mono fun y hy h' => s h' hy⟩
    have t : B ⊆ X := sB.trans inter_subset_left
    refine ⟨_,nhdsWithin_mono x sk n,?_⟩
    rintro T ⟨cT,sT,vT⟩
    refine ⟨cT.union cB,union_subset sT t,Van.union_of_triv cT.isClosed cB.isClosed ?_ hz vT b⟩
    exact atlas.high (cT.inter_right cB.isClosed) (inter_subset_right.trans t) _ (by omega)
  obtain ⟨T,t,_,_,h⟩ := compact_fold ck P
    ⟨isCompact_empty,empty_subset _,Van.empty _ _⟩ f
  exact h.restrict t

/-- Glue top-dimensional fillers which agree modulo local boundaries on the
overlap. Both resulting local classes, and the actual boundary condition,
are retained. -/
lemma Atlas.merge_top (atlas : Atlas X (j+2)) (ck : IsCompact K) (cl : IsCompact L)
    (sk : K ⊆ X) {c : Chain (j+1) E} {a b : Chain (j+2) E}
    (hc : On X c) (ha : On X a) (hb : On X b)
    (ea : On Kᶜ (c-boundary (j+1) a)) (eb : On Lᶜ (c-boundary (j+1) b))
    (agree : ∀ x ∈ K ∩ L, Van X {x} (a-b)) :
    ∃ d : Chain (j+2) E, On X d ∧ On (K ∪ L)ᶜ (c-boundary (j+1) d) ∧
      Van X K (d-a) ∧ Van X L (d-b) := by
  obtain ⟨q,hq,eq⟩ := atlas.local_top (ck.inter_right cl.isClosed)
    (inter_subset_left.trans sk) (ha.sub hb) agree
  obtain ⟨d,t,hd,ht,ed,u,v,_⟩ := merge_fillers ck.isClosed cl.isClosed hc ha hb hq ea eb eq
  exact ⟨d,hd,ed,Van.off u X,t,ht,v⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

variable [T2Space E] [Zero E]

/-- Turn a section of local relative fillers into one chain on a compact
subset. The values are compared modulo local top-dimensional boundaries. -/
lemma Family.compact (atlas : Atlas X (j+2))
    {b : Chain (j+1) E} {A : E → Chain (j+2) E}
    (fam : Family X U b A) (hb : On X b) (ck : IsCompact K) (sk : K ⊆ X) (su : K ⊆ U) :
    ∃ q, On X q ∧ On Kᶜ (b-boundary (j+1) q) ∧
      ∀ x ∈ K, Van X {x} (q-A x) := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ K ∧
    ∃ q, On X q ∧ On Tᶜ (b-boundary (j+1) q) ∧ ∀ x ∈ T, Van X {x} (q-A x)
  have emp : P ∅ := by
    refine ⟨isCompact_empty,empty_subset _,0,On.zero _,?_,fun _ h => h.elim⟩
    rw [compl_empty]
    exact On.univ _
  have step (x : E) (hx : x ∈ K) : ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B) := by
    obtain ⟨⟨ha,ea⟩,near⟩ := fam x (su hx)
    have good : ∀ᶠ y in 𝓝[U] x, On {y}ᶜ (b-boundary (j+1) (A x)) ∧
        Van X {y} (A x-A y) := (ea.near.filter_mono nhdsWithin_le_nhds).and near
    obtain ⟨D,nD,sD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp good
    obtain ⟨_,B,nB,cB,_,bD,_⟩ := atlas.box_near (sk hx) nD
    have r (y : E) (hy : y ∈ B ∩ K) :
        On {y}ᶜ (b-boundary (j+1) (A x)) ∧ Van X {y} (A x-A y) :=
      sD ⟨bD hy.1,su hy.2⟩
    have c := cB.inter_right ck.isClosed
    refine ⟨B ∩ K,inter_mem (nhdsWithin_mono x sk nB) self_mem_nhdsWithin,?_⟩
    rintro T ⟨cT,sT,q,hq,eq,agree⟩
    obtain ⟨d,hd,ed,l,u⟩ := atlas.merge_top cT c (sT.trans sk) hb hq ha eq
      (On.all_off fun y hy => (r y hy).1)
      (fun y hy => (agree y hy.1).join (r y hy.2).2.flip)
    refine ⟨cT.union c,union_subset sT inter_subset_right,d,hd,ed,?_⟩
    rintro y (hy|hy)
    · exact (l.at_point hy).join (agree y hy)
    · exact (u.at_point hy).join (r y hy).2
  obtain ⟨T,t,_,_,q,hq,eq,h⟩ := compact_fold ck P emp step
  exact ⟨q,hq,eq.mono (compl_subset_compl.mpr t),fun x hx => h x (t hx)⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {j : ℕ} {U V : Set E}

def Witness (A : Set E) (j : ℕ) : Prop :=
  ∃ c : Chain j E, On A c ∧ Closed c ∧ ¬ Fills A c

/-- A filling of a cycle already split into two parts admits a cut
on the intersection with exactly the prescribed boundary. -/
lemma cut_for_filling (op : IsOpen U) (oq : IsOpen V)
    {a b : Chain j E} (ha : On U a) (hb : On V b)
    (f : Fills (U ∪ V) (a-b)) :
    ∃ u, On (U ∩ V) (a - boundary j u) := by
  obtain ⟨d,hd,eq⟩ := f
  have cut : Cut U V (boundary j d) := ⟨a,-b,ha,hb.neg,by rw [eq,sub_eq_add_neg]⟩
  obtain ⟨w,_,u,v,hu,hv,e⟩ := Cut.split hd op oq hd inter_subset_right inter_subset_right cut
  have g := congrArg (boundary j) e
  rw [map_sub,bd_bd,sub_zero,eq,map_add] at g
  refine ⟨u,(ha.sub hu.bd).both ?_⟩
  rw [show a-boundary j u = b+boundary j v by
    rw [sub_eq_iff_eq_add]
    rw [sub_eq_iff_eq_add.mp g]
    abel]
  exact hb.add hv.bd

lemma witness_zero (op : IsOpen U) (oq : IsOpen V) (dis : U ∩ V = ∅)
    (l : U.Nonempty) (r : V.Nonempty) : Witness (U ∪ V) 0 := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  refine ⟨point 0 x - point 0 y,
    ((point_on hx _).mono subset_union_left).sub ((point_on hy _).mono subset_union_right),
    ⟨trivial,fun _ => by rw [map_sub,point_wt,point_wt,sub_self]⟩,?_⟩
  intro f
  obtain ⟨u,h⟩ := cut_for_filling op oq (point_on hx _) (point_on hy _) f
  rw [dis] at h
  have e := congrArg (wt 0) h.empty
  rw [map_sub,point_wt,wt_bd,parity_zero,zero_mul,sub_zero,map_zero] at e
  exact one_ne_zero e

lemma suspend (op : IsOpen U) (oq : IsOpen V)
    (al : Acyclic U j) (ar : Acyclic V j)
    (w : Witness (U ∩ V) j) : Witness (U ∪ V) (j+1) := by
  obtain ⟨z,hz,c,nf⟩ := w
  obtain ⟨a,ha,ea⟩ := al _ (hz.mono inter_subset_left) c
  obtain ⟨b,hb,eb⟩ := ar _ (hz.mono inter_subset_right) c
  refine ⟨a-b,(ha.mono subset_union_left).sub (hb.mono subset_union_right),
    Closed.pos (by rw [map_sub,ea,eb,sub_self]),?_⟩
  intro f
  obtain ⟨u,h⟩ := cut_for_filling op oq ha hb f
  exact nf ⟨_,h,by rw [map_sub,bd_bd,ea,sub_zero]⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {ι : Type} [Fintype ι] {a b : ι → ℝ}

lemma puncture_box (ab : a ≤ b) (I : Finset ι) (j : ℕ) (size : I.card = j+1) :
    Witness (outside a b I) j := by
  classical
  induction I using Finset.induction_on generalizing j with
  | empty => simp at size
  | @insert i I hi ih =>
    let D := outside a b I
    let U := D ∪ slab i (Iio (a i))
    let V := D ∪ slab i (Ioi (b i))
    have inter : U ∩ V = D := by
      ext x
      constructor
      · rintro ⟨h|h,g|g⟩
        · exact h
        · exact h
        · exact g
        · exact False.elim ((not_lt.mpr (ab i)) (lt_trans (show b i < x i from g)
            (show x i < a i from h)))
      · exact fun h => ⟨.inl h,.inl h⟩
    have union : outside a b (insert i I) = U ∪ V := by
      ext x
      constructor
      · rintro ⟨k,hk,e⟩
        rcases Finset.mem_insert.mp hk with rfl|h
        · exact e.elim (fun m => .inl (.inr m)) (fun m => .inr (.inr m))
        · exact .inl (.inl ⟨k,h,e⟩)
      · have h : x ∈ D → x ∈ outside a b (insert i I) := by
          rintro ⟨k,hk,e⟩
          exact ⟨k,Finset.mem_insert_of_mem hk,e⟩
        rintro ((g|g)|(g|g))
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inl g⟩
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inr g⟩
    rw [Finset.card_insert_of_notMem hi,Nat.succ.injEq] at size
    rw [union]
    have op : IsOpen U := (outside_open _ _ _).union (slab_open isOpen_Iio _)
    have oq : IsOpen V := (outside_open _ _ _).union (slab_open isOpen_Ioi _)
    cases j with
    | zero =>
      have g : D = ∅ := by simp [D,Finset.card_eq_zero.mp size,outside]
      exact witness_zero op oq (inter.trans g)
        ⟨fun _ => a i - 1,.inr (sub_lt_self (a i) zero_lt_one)⟩
        ⟨fun _ => b i + 1,.inr (lt_add_one (b i))⟩
    | succ j =>
      refine suspend op oq (spread_coordinate hi a b (convex_Iio _) Set.nonempty_Iio _)
        (spread_coordinate hi a b (convex_Ioi _) Set.nonempty_Ioi _) ?_
      rw [inter]
      exact ih _ size

lemma puncture_witness (ab : a ≤ b) (j : ℕ) (e : Fintype.card ι = j+1) :
    Witness (Icc a b)ᶜ j := by
  have eq : (Icc a b)ᶜ = outside a b Finset.univ := by
    ext x
    change ¬ (a ≤ x ∧ x ≤ b) ↔ ∃ i ∈ (Finset.univ : Finset ι), x i < a i ∨ b i < x i
    constructor
    · intro h
      by_contra hn
      have e (i) : ¬ x i < a i ∧ ¬ b i < x i := not_or.mp (fun g => hn ⟨i,Finset.mem_univ i,g⟩)
      exact h ⟨fun i => le_of_not_gt (e i).1,fun i => le_of_not_gt (e i).2⟩
    · rintro ⟨i,_,h|h⟩ ⟨l,r⟩
      · exact (not_lt.mpr (l i)) h
      · exact (not_lt.mpr (r i)) h
  rw [eq]
  exact puncture_box ab _ j (by rwa [Finset.card_univ])

lemma puncture_origin (j : ℕ) :
    ∃ c : Chain (j+1) (Fin (j+1) → ℝ), Rel univ {0} c ∧ ¬ Van univ {0} c := by
  obtain ⟨z,hz,cl,nf⟩ := puncture_witness (le_refl (0 : Fin (j+1) → ℝ)) j
    (Fintype.card_fin _)
  rw [Icc_self] at hz nf
  obtain ⟨c,hc,ec⟩ := fill_all cl
  refine ⟨c,⟨hc,ec.symm ▸ hz⟩,?_⟩
  intro v
  apply nf
  rw [← ec]
  exact v.fill_bd

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

open WordPrism
variable {A E : Type} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {f g : A → E} {S : Set A} {W : Set E}

def across (H : (n : ℕ) → Simplex n A → Block n E) (n : ℕ) :
    Chain n A →ₗ[ℚ] Chain (n+1) E :=
  Finsupp.linearCombination ℚ (fun s => prism (H n s))

omit [NormedSpace ℝ E] in
lemma across_one (H : (n : ℕ) → Simplex n A → Block n E) {n : ℕ} (s : Simplex n A) :
    across H n (Finsupp.single s 1) = prism (H n s) := by
  rw [across,Finsupp.linearCombination_single,one_smul]

omit [NormedSpace ℝ E] in
lemma across_bound (G : (n : ℕ) → Simplex n A → Prop)
    (H : (n : ℕ) → Simplex n A → Block n E) (f g : A → E)
    (start : ∀ n s, G n s → slice (H n s) 0 = sendSimplex f s)
    (finish : ∀ n s, G n s → slice (H n s) 1 = sendSimplex g s)
    (nat : ∀ n s, G (n+1) s → ∀ i x r,
      H (n+1) s (_root_.stdSimplex.map (Fin.succAbove i) x,r) =
        H n (simplexFace s i) (x,r))
    {j : ℕ} (c : Chain j A) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    edge j (across H j c) = send f j c - send g j c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (across H 0)) (send f 0 - send g 0) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,send_one,across_one,send_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      start _ _ (good _ hs),finish _ _ (good _ hs)]
  | succ j =>
    have h : edge (j+1) (across H (j+1) c) =
        (send f (j+1) c - send g (j+1) c) - across H j (edge j c) := by
      refine agree ((edge (j+1)).comp (across H (j+1)))
        ((send f (j+1) - send g (j+1)) - (across H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        send_one,LinearMap.comp_apply,across_one,send_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,start _ _ (good _ hs),
        finish _ _ (good _ hs),boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,across_one]
      exact congrArg (fun z : Chain (j+1) E => (-1:ℤ)^i.val • z)
        (prism_face _ _ i (nat j s (good s hs) i))
    change edge j c = 0 at hc
    rw [h,hc,map_zero,sub_zero]

def straight (f g : A → E) (n : ℕ) (s : Simplex n A) : Block n E :=
  ⟨fun p => sendSimplex f s p.1 +
      p.2.val 1 • (sendSimplex g s p.1-sendSimplex f s p.1),by
    have a := (sendSimplex f s).continuous.comp (continuous_fst (Y:=BarySimplex 1))
    have b := (sendSimplex g s).continuous.comp (continuous_fst (Y:=BarySimplex 1))
    have t : Continuous (fun p : BarySimplex n × BarySimplex 1 => p.2.val 1) :=
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
    exact a.add (t.smul (b.sub a))⟩

lemma straight_eval (df : ContinuousOn f S) (dg : ContinuousOn g S)
    {s : Simplex j A} (h : ∀ y, s y ∈ S) (x : BarySimplex j) (r : BarySimplex 1) :
    straight f g j s (x,r) = f (s x) + r.val 1 • (g (s x)-f (s x)) := by
  change sendSimplex f s x + r.val 1 • (sendSimplex g s x - sendSimplex f s x) = _
  rw [send_eval df h,send_eval dg h]

lemma straight_fill {c : Chain j A} (df : ContinuousOn f S) (dg : ContinuousOn g S)
    (hc : On S c) (cc : IsCycle c)
    (inside : ∀ x ∈ S, ∀ r ∈ Icc (0:ℝ) 1, f x + r • (g x-f x) ∈ W) :
    Fills W (send f j c - send g j c) := by
  refine ⟨across (straight f g) j c,?_,?_⟩
  · refine carry (across (straight f g) j) c (fun s : Simplex (j+1) E => ∀ x, s x ∈ W) ?_
    intro s hs
    rw [across_one]
    apply prism_inside
    rintro ⟨x,r⟩
    rw [straight_eval df dg (hc s hs)]
    exact inside _ (hc s hs x) _ ⟨r.property.1 _,_root_.stdSimplex.le_one _ _⟩
  · refine across_bound (fun _ s => ∀ x, s x ∈ S) (straight f g) f g ?_ ?_ ?_ c cc hc
    · intro n s h
      apply ContinuousMap.ext
      intro x
      simp [slice,straight]
    · intro n s h
      apply ContinuousMap.ext
      intro x
      simp [slice,straight]
    · intro n s h i x r
      rw [straight_eval df dg h,straight_eval df dg
        (s:=simplexFace s i) (fun y => h (_root_.stdSimplex.map i.succAbove y))]
      rfl

lemma straight_van {c : Chain (j+1) A} (df : ContinuousOn f S) (dg : ContinuousOn g S)
    (hc : On S c) {K : Set A} {B : Set E} (bd : On K (boundary j c))
    (inside : ∀ x ∈ S, x ∈ K → ∀ r ∈ Icc (0:ℝ) 1, f x + r • (g x-f x) ∉ B) :
    Van univ B (send f (j+1) c - send g (j+1) c) := by
  apply Van.of_fill_bd
  rw [map_sub,send_bd df hc,send_bd dg hc]
  exact straight_fill (df.mono inter_subset_left) (dg.mono inter_subset_left)
    (hc.bd.both bd) (Closed.bd c).1 (fun x hx => inside x hx.1 hx.2)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E D F : Type} [TopologicalSpace E] [NormedAddCommGroup D]
    [TopologicalSpace F] {j : ℕ} {X : Set E}

lemma send_eq [Zero F] {f g : E → F} (df : ContinuousOn f X) (dg : ContinuousOn g X)
    (e : EqOn f g X) {c : Chain j E} (hc : On X c) :
    send f j c = send g j c := by
  apply WordPrism.agree _ _ c
  intro s hs
  rw [send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro x
  rw [send_eval df (hc s hs),send_eval dg (hc s hs),e (hc s hs x)]

lemma send_then [Zero F] {f : E → D} {g : D → F} (df : ContinuousOn f X)
    (dg : Continuous g) {c : Chain j E} (hc : On X c) :
    send g j (send f j c) = send (g ∘ f) j c := by
  apply WordPrism.agree ((send g j).comp (send f j)) _ c
  intro s hs
  rw [LinearMap.comp_apply,send_one,send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro x
  rw [send_eval (dg.continuousOn (s:=univ)) (fun _ => trivial),send_eval df (hc s hs),
    send_eval (dg.comp_continuousOn df) (hc s hs)]
  rfl

lemma send_identity [Zero E] (c : Chain j E) : send id j c = c := by
  apply WordPrism.agree _ LinearMap.id c
  intro s _
  rw [LinearMap.id_apply,send_one]
  congr 1
  apply ContinuousMap.ext
  intro y
  exact send_eval (X:=univ) (f:=id) (s:=s) continuous_id.continuousOn (fun _ => trivial) y

structure Plate (X : Set E) (D : Type) [TopologicalSpace D] where
  V : Set E
  T : Set D
  up : E → D
  down : D → E
  ov : IsOpen V
  ot : IsOpen T
  df : ContinuousOn up (X ∩ V)
  dg : ContinuousOn down T
  ft : MapsTo up (X ∩ V) T
  gt : MapsTo down T (X ∩ V)
  left : ∀ y ∈ X ∩ V, down (up y) = y
  right : ∀ y ∈ T, up (down y) = y

namespace Plate
variable (w : Plate X D) {x : E} {c : Chain j E}

def dom := X ∩ w.V

def coords (x : E) (z : E) := w.up z - w.up x

def source (x : E) := (fun z => z+w.up x) ⁻¹' w.T

def chart (x : E) (z : D) := w.down (z+w.up x)

lemma os (x : E) : IsOpen (w.source x) :=
  w.ot.preimage (continuous_id.add continuous_const)

lemma oin (hx : x ∈ w.dom) : (0:D) ∈ w.source x := by
  change (0:D)+w.up x ∈ w.T
  rw [zero_add]
  exact w.ft hx

lemma lower (x : E) : MapsTo (w.chart x) (w.source x) w.dom :=
  fun _ h => w.gt h

lemma raise (x : E) : MapsTo (w.coords x) w.dom (w.source x) := by
  intro y hy
  change w.up y - w.up x + w.up x ∈ w.T
  rw [sub_add_cancel]
  exact w.ft hy

lemma cu (x : E) : ContinuousOn (w.coords x) w.dom := w.df.sub continuousOn_const

lemma cd (x : E) : ContinuousOn (w.chart x) (w.source x) :=
  w.dg.comp (continuous_id.add continuous_const).continuousOn (fun _ h => h)

lemma cu_cd (x : E) (z : D) (hz : z ∈ w.source x) : w.coords x (w.chart x z) = z := by
  rw [coords,chart,w.right _ hz,add_sub_cancel_right]

lemma cd_cu (x : E) (z : E) (hz : z ∈ w.dom) : w.chart x (w.coords x z) = z := by
  rw [coords,chart,sub_add_cancel,w.left _ hz]

lemma center (x : E) : w.coords x x = 0 := sub_self _

lemma inject (x : E) (hx : x ∈ w.dom) (z : E) (hz : z ∈ w.dom) (ne : z ∉ ({x} : Set E)) :
    w.coords x z ∉ ({0} : Set D) := by
  intro h
  have e : w.coords x z = w.coords x x := (show w.coords x z = 0 from h).trans (w.center _).symm
  apply ne
  change z = x
  calc
    _ = w.chart x (w.coords x z) := (w.cd_cu _ _ hz).symm
    _ = w.chart x (w.coords x x) := by rw [e]
    _ = x := w.cd_cu _ _ hx

lemma away (x : E) (z : D) (hz : z ∈ w.source x) (ne : z ∉ ({0} : Set D)) :
    w.chart x z ∉ ({x} : Set E) := by
  intro e
  exact ne ((w.cu_cd _ _ hz).symm.trans (by rw [show w.chart x z = x from e,w.center]))

variable [Zero E] [T2Space E]

lemma transfer (hx : x ∈ w.dom) (hc : On w.dom c) :
    Van X {x} c ↔ Van univ {0} (send (w.coords x) j c) := by
  constructor
  · intro v
    have e := v.excise w.ov isClosed_singleton (singleton_subset_iff.mpr hx.2) hc
    exact e.send_to hc (w.cu _) (fun _ _ => trivial) (w.inject _ hx)
  · intro v
    have h := hc.send_to (w.cu _) (w.raise x)
    have g := v.excise (w.os _) isClosed_singleton (singleton_subset_iff.mpr (w.oin hx))
      (h.mono (subset_inter (subset_univ _) Subset.rfl))
    rw [univ_inter] at g
    have u := g.send_to h (w.cd _) (w.lower _) (w.away _)
    rw [send_back (w.cu _) (w.cd _) (w.raise _) (w.cd_cu _) hc] at u
    exact u.mono inter_subset_left

end Plate

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] {j : ℕ}

def linearArc (L : D →L[ℂ] D) (z : ℂ) (v : D) := v + z • (L v - v)

/-- Singular parameters lie over the finite set of eigenvalues of L - 1. -/
lemma finite_bad (L : D →L[ℂ] D) :
    {z : ℂ | ∃ v : D, v ≠ 0 ∧ linearArc L z v = 0}.Finite := by
  let A : Module.End ℂ D := L.toLinearMap - LinearMap.id
  have inj : Function.Injective (fun z : ℂ => -z⁻¹) := neg_injective.comp inv_injective
  apply (A.finite_hasEigenvalue.preimage inj.injOn).subset
  rintro z ⟨v,nv,e⟩
  have nz : z ≠ 0 := by
    rintro rfl
    exact nv (by simpa [linearArc] using e)
  have ev : z • A v = -v := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x:=v)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_,nv⟩
  change A v = -z⁻¹ • v
  rw [← inv_smul_smul₀ nz (A v),ev,smul_neg,neg_smul]

omit [FiniteDimensional ℂ D] in
lemma arc_cont (L : D →L[ℂ] D) (z : ℂ) : Continuous (linearArc L z) :=
  continuous_id.add (continuous_const.smul (L.continuous.sub continuous_id))

omit [FiniteDimensional ℂ D] in
lemma arc_point (L : D →L[ℂ] D) (z w : ℂ) (v : D) (r : ℝ) :
    linearArc L z v + r • (linearArc L w v - linearArc L z v) =
      linearArc L (z + r • (w-z)) v := by
  rw [linearArc,linearArc,linearArc,add_sub_add_left_eq_sub,add_smul,
    smul_assoc,sub_smul,add_assoc]

lemma linear_orientation (L : D →L[ℂ] D) (inj : Function.Injective L)
    {c : Chain (j+1) D} (rel : Rel univ {0} c) :
    Van univ {0} (send L (j+1) c - c) := by
  let B := {z : ℂ | ∃ v : D, v ≠ 0 ∧ linearArc L z v = 0}
  have fin : B.Finite := finite_bad L
  have conn : IsConnected Bᶜ :=
    fin.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have first : (0:ℂ) ∈ Bᶜ := by
    rintro ⟨v,nv,hv⟩
    exact nv (by simpa [linearArc] using hv)
  have last : (1:ℂ) ∈ Bᶜ := by
    rintro ⟨v,nv,hv⟩
    apply nv
    apply inj
    rw [map_zero]
    simpa [linearArc] using hv
  let a := fun z => send (linearArc L z) (j+1) c
  have step (z : ℂ) (hz : z ∈ Bᶜ) : ∀ᶠ w in 𝓝[Bᶜ] z, Van univ {0} (a z-a w) := by
    obtain ⟨r,pr,sub⟩ := Metric.isOpen_iff.mp fin.isClosed.isOpen_compl z hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z pr)] with w hw
    refine straight_van (arc_cont L z).continuousOn (arc_cont L w).continuousOn
      rel.inside rel.bd ?_
    intro v _ nv t ht
    rw [arc_point]
    have p : z + t • (w-z) ∈ ball z r := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
      apply (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      rwa [← dist_eq_norm]
    intro e
    exact sub p ⟨v,nv,e⟩
  have act := conn.isPreconnected.induction₂ (fun z w => Van univ {0} (a z-a w)) step
    (fun _ _ _ _ _ _ h g => h.join g) (fun _ _ _ _ h => h.flip) last first
  have e : linearArc L 1 = L := by funext x; simp [linearArc]
  have f : linearArc L 0 = id := by funext x; simp [linearArc]
  unfold a at act
  rwa [e,f,send_identity] at act

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

/-- Local comparison of an immersion with its complex differential. -/
lemma punctured_estimate {f : D → D} {L : D →L[ℂ] D} {p : D}
    (df : HasFDerivAt f L p) (inj : Function.Injective L) :
    ∀ᶠ u in 𝓝 p, u ≠ p → ∀ r ∈ Icc (0:ℝ) 1,
      L (u-p) + r • (f u - f p - L (u-p)) ≠ 0 := by
  obtain ⟨A,hA,bound⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr inj)
  have pa : 0 < (A:ℝ) := by exact_mod_cast hA
  have pos : 0 < 1/(2*(A:ℝ)) := by positivity
  filter_upwards [df.isLittleO.def pos] with u hu
  intro ne r hr eq
  change ‖f u - f p - L (u-p)‖ ≤ 1/(2*(A:ℝ))*‖u-p‖ at hu
  have v := bound.le_mul_dist u p
  change dist u p ≤ (A:ℝ) * dist (L u) (L p) at v
  rw [dist_eq_norm,dist_eq_norm,← map_sub] at v
  have g : ‖L (u-p)‖ ≤ 1/(2*(A:ℝ))*‖u-p‖ := by
    rw [eq_neg_of_add_eq_zero_left eq,norm_neg,norm_smul,Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hu
  have h := v.trans (mul_le_mul_of_nonneg_left g pa.le)
  rw [← mul_assoc,show (A:ℝ)*(1/(2*(A:ℝ))) = 1/2 by field_simp] at h
  linarith [norm_pos_iff.mpr (sub_ne_zero.mpr ne)]

variable {E : Type} [TopologicalSpace E] {X : Set E} {x : E} {w v : Plate X D} {j : ℕ}

def CompatibleAt (x : E) (w v : Plate X D) : Prop :=
  ∃ L : D →L[ℂ] D, HasFDerivAt (v.up ∘ w.down) L (w.up x) ∧ Function.Injective L

lemma comparison_in_chart (hx : x ∈ w.dom) (hy : x ∈ v.dom)
    (compat : CompatibleAt x w v) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ X ∩ O ⊆ w.dom ∩ v.dom ∧
      ∀ c : Chain (j+1) E, On (X ∩ O) c → On {x}ᶜ (boundary j c) →
        Van univ {0} (send (w.coords x) (j+1) c - send (v.coords x) (j+1) c) := by
  obtain ⟨L,dL,inj⟩ := compat
  have est := punctured_estimate dL inj
  obtain ⟨A,hA,oA,mem⟩ := _root_.mem_nhds_iff.mp est
  obtain ⟨B,bx,sb⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((w.df _ hx).preimage_mem_nhdsWithin (oA.mem_nhds mem))
  obtain ⟨O,sub,op,xo⟩ := _root_.mem_nhds_iff.mp
    (inter_mem bx (inter_mem (w.ov.mem_nhds hx.2) (v.ov.mem_nhds hy.2)))
  have l : X ∩ O ⊆ w.dom := fun _ h => ⟨h.1,(sub h.2).2.1⟩
  have r : X ∩ O ⊆ v.dom := fun _ h => ⟨h.1,(sub h.2).2.2⟩
  refine ⟨O,op,xo,subset_inter l r,?_⟩
  intro c hc bd
  have rel : Rel univ {0} (send (w.coords x) (j+1) c) :=
    (show Rel w.dom {x} c from ⟨hc.mono l,bd⟩).send_to (w.cu x)
      (fun _ _ => trivial) (w.inject x hx)
  have h := linear_orientation L inj rel
  rw [send_then (w.cu x) L.continuous (hc.mono l)] at h
  refine h.flip.join (straight_van (L.continuous.comp_continuousOn ((w.cu x).mono l))
    ((v.cu x).mono r) hc bd ?_)
  intro y hy' ny t ht
  have p : w.up y ∈ A := sb ⟨(sub hy'.2).1,l hy'⟩
  have ne : w.up y ≠ w.up x := fun e => w.inject x hx y (l hy') ny (sub_eq_zero.mpr e)
  have result := hA p ne t ht
  simp only [Function.comp_apply,w.left _ (l hy'),w.left _ hx] at result
  exact result

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E D : Type} [TopologicalSpace E] [NormedAddCommGroup D]
    {X : Set E} {j : ℕ}

structure Stamp (w : Plate X D) (x : E) (q : Chain (j+1) D) (a : Chain (j+1) E) : Prop where
  center : x ∈ w.dom
  inside : On w.dom a
  cycle : Rel X {x} a
  value : Van univ {0} (send (w.coords x) (j+1) a - q)

variable {w : Plate X D} {x : E} {q : Chain (j+1) D} {a b : Chain (j+1) E}

lemma Plate.choose_stamp [Zero E] (hx : x ∈ w.dom) (hq : Rel univ {0} q) :
    ∃ a, Stamp w x q a := by
  obtain ⟨u,hu,e⟩ := hq.localize (w.os x) isClosed_singleton (singleton_subset_iff.mpr (w.oin hx))
  rw [univ_inter] at hu
  have v := hu.send_to (w.cd x) (w.lower x) (w.away x)
  refine ⟨_,hx,v.inside,⟨v.inside.mono inter_subset_left,v.bd⟩,?_⟩
  rw [send_back (w.cd x) (w.cu x) (w.lower x) (w.cu_cd x) hu.inside]
  exact e.flip

lemma Stamp.nonzero [Zero E] [T2Space E] (s : Stamp w x q a) (nq : ¬ Van univ {0} q) :
    ¬ Van X {x} a :=
  fun z => nq (s.value.flip.plus ((w.transfer s.center s.inside).mp z))

lemma Stamp.refine [Zero E] [T2Space E] (s : Stamp w x q a)
    (hb : On w.dom b) (g : Rel X {x} b) (e : Van X {x} (a-b)) :
    Stamp w x q b := by
  have d := (w.transfer s.center (s.inside.sub hb)).mp e
  rw [map_sub] at d
  exact ⟨s.center,hb,g,d.flip.join s.value⟩

lemma Stamp.same [Zero E] [T2Space E] (s : Stamp w x q a) (t : Stamp w x q b) :
    Van X {x} (a-b) := by
  apply (w.transfer s.center (s.inside.sub t.inside)).mpr
  rw [map_sub]
  exact s.value.join t.value.flip

lemma Stamp.near [NormedSpace ℝ D] [T2Space E] (s : Stamp w x q a) :
    ∀ᶠ y in 𝓝[X] x, Stamp w y q a := by
  let K := carrier (boundary j a)
  have sub : K ⊆ w.dom := s.inside.bd.carrier_sub
  have closed : IsClosed (w.up '' K) :=
    ((compact_carrier _).image_of_continuousOn (w.df.mono sub)).isClosed
  have outside : w.up x ∉ w.up '' K := by
    rintro ⟨z,hz,eq⟩
    have e : z = x := by
      calc
        _ = w.down (w.up z) := (w.left _ (sub hz)).symm
        _ = w.down (w.up x) := by rw [eq]
        _ = x := w.left _ s.center
    exact misses.mp s.cycle.bd (e ▸ hz)
  obtain ⟨r,pr,small⟩ := Metric.isOpen_iff.mp closed.isOpen_compl _ outside
  have dom : w.dom ∈ 𝓝[X] x := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (w.ov.mem_nhds s.center.2))
  have nu : ∀ᶠ y in 𝓝[X] x, w.up y ∈ ball (w.up x) r := by
    have step := (w.df _ s.center).preimage_mem_nhdsWithin (ball_mem_nhds _ pr)
    exact (nhdsWithin_le_of_mem dom) step
  filter_upwards [dom,nu,s.cycle.bd.near.filter_mono nhdsWithin_le_nhds] with y hy dy bd
  refine ⟨hy,s.inside,⟨s.cycle.inside,bd⟩,Van.join ?_ s.value⟩
  refine straight_van (w.cu y) (w.cu x) s.inside (on_carrier _) ?_
  intro z _ hz t ht e
  have eq : (w.up z - w.up y) + t • ((w.up z - w.up x) - (w.up z - w.up y)) = 0 := e
  rw [sub_sub_sub_cancel_left] at eq
  have g : w.up z-w.up x = (1-t) • (w.up y-w.up x) := by
    have e' := eq_neg_of_add_eq_zero_right eq
    rw [sub_smul,one_smul,e']
    abel
  refine small ?_ ⟨z,hz,rfl⟩
  rw [mem_ball,dist_eq_norm,g,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans_lt
  rwa [← dist_eq_norm]

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E D : Type} [TopologicalSpace E] [Zero E] [T2Space E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    {X : Set E} {j : ℕ} {w v : Plate X D} {x : E} {q : Chain (j+1) D}
    {a b : Chain (j+1) E}

/-- Normalize a single representative inside both charts by excision.
The coordinate transition acts trivially on its local class. -/
lemma Stamp.compare (s : Stamp w x q a) (t : Stamp v x q b) (h : CompatibleAt x w v) :
    Van X {x} (a-b) := by
  obtain ⟨O,op,xo,sub,g⟩ := comparison_in_chart (j:=j) s.center t.center h
  obtain ⟨c,hc,e⟩ := s.cycle.localize op isClosed_singleton (singleton_subset_iff.mpr xo)
  have m := s.refine (hc.inside.mono (sub.trans inter_subset_left))
    ⟨hc.inside.mono inter_subset_left,hc.bd⟩ e
  have n : Stamp v x q c :=
    ⟨t.center,hc.inside.mono (sub.trans inter_subset_right),m.cycle,
      (g c hc.inside hc.bd).flip.join m.value⟩
  exact e.join (n.same t)

theorem glue_orientation (atlas : Atlas X (j+2)) (ck : IsCompact X) (ne : X.Nonempty)
    (S : Set (Plate X D)) (cov : ∀ x ∈ X, ∃ w ∈ S, x ∈ w.dom)
    (compat : ∀ w ∈ S, ∀ v ∈ S, ∀ x ∈ w.dom ∩ v.dom, CompatibleAt x w v)
    (z : Chain (j+2) D) (rel : Rel univ {0} z) (nz : ¬ Van univ {0} z) :
    ∃ c : Chain (j+2) E, On X c ∧ IsCycle c ∧ ¬ Fills X c := by
  classical
  obtain ⟨p,hp⟩ := ne
  have : Nonempty (Plate X D) := ⟨(cov p hp).choose⟩
  choose! W good hW using cov
  choose! A hA using fun x hx => Plate.choose_stamp (hW x hx) rel
  have fam : Family X X (0 : Chain (j+1) E) A := by
    intro x hx
    refine ⟨⟨(hA x hx).cycle.inside,?_⟩,?_⟩
    · rw [zero_sub]
      exact (hA x hx).cycle.bd.neg
    filter_upwards [(hA x hx).near,self_mem_nhdsWithin] with y hy gy
    exact hy.compare (hA y gy) (compat _ (good x hx) _ (good y gy) _ ⟨hy.center,hW y gy⟩)
  obtain ⟨c,hc,bd,eq⟩ := Family.compact atlas fam (On.zero X) ck Subset.rfl Subset.rfl
  rw [zero_sub] at bd
  have e' := bd.neg
  rw [neg_neg] at e'
  have e := hc.bd.both e'
  rw [inter_compl_self] at e
  refine ⟨c,hc,e.empty,?_⟩
  rintro ⟨d,hd,ed⟩
  exact (hA p hp).nonzero nz ((eq p hp).flip.plus ⟨d,hd,by rw [ed,sub_self]; exact On.zero _⟩)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

open CycleSources

variable {n d : ℕ} {i : Fin (n+1)} {z w : Fin (n+1) → ℂ}

def normalized (i : Fin (n+1)) (v : Fin (n+1) → ℂ) := (v i)⁻¹ • v

lemma normalize_nonzero (hi : z i ≠ 0) : normalized i z ≠ 0 :=
  smul_ne_zero (inv_ne_zero hi) (fun e => hi (congrFun e i))

lemma normalized_proj (hi : z i ≠ 0) : projPt (normalized i z) = projPt z :=
  projPt_smul z (inv_ne_zero hi)

lemma diagonal_ne (hi : z i ≠ 0) : projPt z (i,i) ≠ 0 :=
  div_ne_zero (mul_ne_zero hi (star_ne_zero.mpr hi))
    (normSum_ne_zero' (fun e => hi (congrFun e i)))

lemma same_coord (hi : z i ≠ 0) (e : projPt z = projPt w) : w i ≠ 0 := by
  intro h
  have u := diagonal_ne hi
  rw [e] at u
  exact u (by simp [projPt,h])

lemma normalized_val (hi : z i ≠ 0) (j : Fin (n+1)) :
    normalized i z j = projPt z (j,i) / projPt z (i,i) := by
  have n := normSum_ne_zero' (show z ≠ 0 from fun e => hi (congrFun e i))
  have h := star_ne_zero.mpr hi
  simp only [normalized,Pi.smul_apply,smul_eq_mul,projPt]
  field_simp

lemma normalized_eq (hi : z i ≠ 0) (e : projPt z = projPt w) :
    normalized i z = normalized i w := by
  funext j
  rw [normalized_val hi, normalized_val (same_coord hi e),e]

lemma proj_diff (nz : z ≠ 0) : DifferentiableAt ℝ projPt z := by
  have coord (i : Fin (n+1)) : DifferentiableAt ℝ (fun y : Fin (n+1) → ℂ => y i) z :=
    differentiableAt_pi.mp (differentiableAt_id (𝕜:=ℝ) (x:=z)) i
  have bar (i : Fin (n+1)) : DifferentiableAt ℝ (fun y : Fin (n+1) → ℂ => star (y i)) z :=
    Complex.conjCLE.differentiableAt.comp z (coord i)
  apply differentiableAt_pi.mpr
  intro ij
  simp only [projPt,div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((DifferentiableAt.fun_sum (𝕜:=ℝ)
    (u:=Finset.univ) (A:=fun i (y : Fin (n+1) → ℂ) => y i * star (y i))
    (fun i _ => (coord i).mul (bar i))).inv (normSum_ne_zero' nz))

variable {g : HChartSpace d → Fin (n+1) → ℂ} {p : HChartSpace d}

lemma norm_diff (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0) :
    DifferentiableAt ℂ (normalized i ∘ g) p :=
  ((differentiableAt_pi.mp dg i).inv hi).smul dg

lemma norm_immersion (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) p)) :
    Function.Injective (fderiv ℂ (normalized i ∘ g) p) := by
  have df := norm_diff dg hi
  have near : projPt ∘ g =ᶠ[𝓝 p] projPt ∘ (normalized i ∘ g) := by
    filter_upwards [(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi] with y hy
    exact (normalized_proj hy).symm
  have eq := (((proj_diff (normalize_nonzero hi)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq near).fderiv
  rw [eq] at inj
  intro x y h
  exact inj (congrArg (fderiv ℝ projPt (normalized i (g p))) h)

lemma diff_lift {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {A : HChartSpace d → Fin (n+1) → ℂ} {B : D → Fin (n+1) → ℂ}
    {f : D → HChartSpace d} {x : D} (cf : ContinuousAt f x)
    (da : DifferentiableAt ℂ A (f x)) (db : DifferentiableAt ℂ B x)
    (inj : Function.Injective (fderiv ℂ A (f x))) (eq : A ∘ f =ᶠ[𝓝 x] B) :
    DifferentiableAt ℂ f x := by
  let L := fderiv ℂ A (f x)
  obtain ⟨s,e⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have l : Function.LeftInverse s.toContinuousLinearMap L := fun u =>
    congrArg (fun T : HChartSpace d →ₗ[ℂ] HChartSpace d => T u) e
  exact (HasFDerivAt.of_comp_of_leftInverse cf da.hasFDerivAt db.hasFDerivAt eq l).differentiableAt

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {n d : ℕ} {X : Set (HSpace n)} {w v : Plate X (HChartSpace d)} {x : HSpace n}

/-- The only data beyond the homeomorphism are a holomorphic lift and
the real rank condition from SmoothProj. -/
def Regular (w : Plate X (HChartSpace d)) :=
  ∃ g, HolLiftInto X w.T g ∧ w.down = projPt ∘ g ∧
    ∀ u ∈ w.T, Function.Injective (fderiv ℝ w.down u)

lemma regular_cover (hX : SmoothProj n d X) (x : HSpace n) (hx : x ∈ X) :
    ∃ w : Plate X (HChartSpace d), Regular w ∧ x ∈ w.dom := by
  obtain ⟨T,V,g,h,hg,ov,hv,im,ch,r,inj⟩ := hX.2.2 x hx
  have pair (y : HSpace n) (hy : y ∈ X ∩ V) : h y ∈ T ∧ projPt (g (h y)) = y := by
    rw [← im] at hy
    obtain ⟨u,hu,rfl⟩ := hy
    rw [r _ hu]
    exact ⟨hu,rfl⟩
  let w : Plate X (HChartSpace d) := {
    V := V
    T := T
    up := h
    down := projPt ∘ g
    ov := ov
    ot := hg.1
    df := ch
    dg := projective_cont hg
    ft := fun y hy => (pair y hy).1
    gt := fun y hy => im ▸ mem_image_of_mem _ hy
    left := fun y hy => (pair y hy).2
    right := r }
  exact ⟨w,⟨g,hg,rfl,inj⟩,hx,hv⟩

lemma overlap (hx : x ∈ w.dom) (hy : x ∈ v.dom) :
    ∀ᶠ u in 𝓝 (w.up x), u ∈ w.T ∧ w.down u ∈ v.dom := by
  have z := w.ft hx
  have d := (w.dg _ z).continuousAt (w.ot.mem_nhds z)
  have e : w.down (w.up x) ∈ v.V := by rw [w.left _ hx]; exact hy.2
  filter_upwards [w.ot.mem_nhds z,d.preimage_mem_nhds (v.ov.mem_nhds e)] with y h k
  exact ⟨h,(w.gt h).1,k⟩

lemma diff_transition (a : Regular w) (b : Regular v)
    (hx : x ∈ w.dom) (hy : x ∈ v.dom) : DifferentiableAt ℂ (v.up ∘ w.down) (w.up x) := by
  let p := w.up x
  let f := v.up ∘ w.down
  have hp : p ∈ w.T := w.ft hx
  have eq : w.down p = x := w.left _ hx
  have hq : f p ∈ v.T := v.ft (by rw [eq]; exact hy)
  have cont : ContinuousAt f p := by
    have tend : Tendsto w.down (𝓝 p) (𝓝[v.dom] (w.down p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((w.dg _ hp).continuousAt (w.ot.mem_nhds hp)).tendsto,
        (overlap hx hy).mono fun _ h => h.2⟩
    exact Tendsto.comp (v.df _ (show w.down p ∈ v.dom from eq.symm ▸ hy)) tend
  obtain ⟨g,hg,eg,_⟩ := a
  obtain ⟨h,hh,eh,inj⟩ := b
  have proj (u) (hu : w.down u ∈ v.dom) : projPt (g u) = projPt (h (f u)) := by
    change (projPt ∘ g) u = (projPt ∘ h) (v.up (w.down u))
    rw [← eg,← eh,v.left _ hu]
  obtain ⟨i,hi⟩ : ∃ i, g p i ≠ 0 := by
    by_contra! he
    exact (hg.2.2 _ hp).1 (funext he)
  have hj := same_coord hi (proj p (by rw [eq]; exact hy))
  have dg := (hg.2.1 p hp).differentiableAt (hg.1.mem_nhds hp)
  have dh := (hh.2.1 _ hq).differentiableAt (hh.1.mem_nhds hq)
  have iv := inj _ hq
  rw [eh] at iv
  refine diff_lift cont (norm_diff dh hj) (norm_diff dg hi) (norm_immersion dh hj iv) ?_
  filter_upwards [overlap hx hy,(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi]
    with u hu gu
  exact (normalized_eq gu (proj u hu.2)).symm

lemma compatible (a : Regular w) (b : Regular v)
    (hx : x ∈ w.dom) (hy : x ∈ v.dom) : CompatibleAt x w v := by
  have d1 := (diff_transition a b hx hy).hasFDerivAt
  have e := (diff_transition b a hy hx).hasFDerivAt
  have z : (v.up ∘ w.down) (w.up x) = v.up x := congrArg v.up (w.left _ hx)
  have g : HasFDerivAt (w.up ∘ v.down) (fderiv ℂ (w.up ∘ v.down) (v.up x))
      ((v.up ∘ w.down) (w.up x)) := by rw [z]; exact e
  have id_eq : id =ᶠ[𝓝 (w.up x)] (w.up ∘ v.down) ∘ (v.up ∘ w.down) := by
    filter_upwards [overlap hx hy] with u hu
    simp only [Function.comp_apply,v.left _ hu.2,w.right _ hu.1,id]
  have inv := ((g.comp _ d1).congr_of_eventuallyEq id_eq).unique (hasFDerivAt_id _)
  refine ⟨_,d1,?_⟩
  apply Function.LeftInverse.injective (g:=fderiv ℂ (w.up ∘ v.down) (v.up x))
  intro u
  exact congrArg (fun Q : HChartSpace d →L[ℂ] HChartSpace d => Q u) inv

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

lemma complex_origin (k : ℕ) :
    ∃ c : Chain (2*k+2) (HChartSpace (k+1)), Rel univ {0} c ∧ ¬ Van univ {0} c := by
  have dim : Module.finrank ℝ (Fin (2*k+2) → ℝ) =
      Module.finrank ℝ (HChartSpace (k+1)) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    unfold HChartSpace
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    omega
  let e := Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr dim)
  obtain ⟨c,hc,nc⟩ := puncture_origin (2*k+1)
  have ne (z : Fin (2*k+2) → ℝ) (_ : z ∈ univ) (h : z ∉ ({0} : Set (Fin (2*k+2) → ℝ))) :
      e z ∉ ({0} : Set (HChartSpace (k+1))) := by
    intro f
    exact h (e.injective ((show e z = 0 from f).trans (map_zero e).symm))
  have ne' (z : HChartSpace (k+1)) (_ : z ∈ univ)
      (h : z ∉ ({0} : Set (HChartSpace (k+1)))) :
      e.symm z ∉ ({0} : Set (Fin (2*k+2) → ℝ)) := by
    intro f
    exact h (e.symm.injective ((show e.symm z = 0 from f).trans (map_zero e.symm).symm))
  have rel := hc.send_to e.continuous.continuousOn (fun _ _ => mem_univ _) ne
  refine ⟨_,rel,?_⟩
  intro v
  have g := v.send_to rel.inside e.symm.continuous.continuousOn (fun _ _ => mem_univ _) ne'
  rw [send_back e.continuous.continuousOn e.symm.continuous.continuousOn
    (fun _ _ => mem_univ _) (fun _ _ => e.symm_apply_apply _) hc.inside] at g
  exact nc g

theorem fundamental : ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∃ t : Chain (2*k+2) (HSpace n), ChainIn X t ∧ IsCycle t ∧
      ¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = t := by
  intro n k X hX
  obtain ⟨z,hz,nz⟩ := complex_origin k
  exact glue_orientation (complex_atlas hX) (projective_compact hX.1) hX.2.1.nonempty
    {w : Plate X (HChartSpace (k+1)) | Regular w} (regular_cover hX)
    (fun _ hw _ hv _ h => compatible hw hv h.1 h.2) z hz nz

end LocalCap
end

end

/-! ## BertiniSmooth -/

namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead

open BertiniGeometry (toEucl isCompact_of_projAlg)
open Real (smoothTransition)
variable {n d j m : ℕ} {X : Set (HSpace n)}

lemma smooth_tube (sm : SmoothProj n d X) :
    ∃ (R : C(HSpace n,HSpace n)) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ R ∧
      (∀ x ∈ X, R x = x) ∧ ∀ x ∈ X, MapsTo R (ball x δ) X := by
  have c := isCompact_of_projAlg sm.1
  obtain ⟨p,hp⟩ := minimizes.exists (toEucl n) c sm.2.1.nonempty
  let W := {x | localFactor X d p x}
  have ow : IsOpen W := localFactor.openness X d p
  obtain ⟨b,supp,hb,bd⟩ := ow.exists_contDiff_support_eq (n:=⊤)
  have pos (x) (hx : x ∈ X) : 0 < b x := by
    have nz : x ∈ Function.support b := supp.symm ▸ (show x ∈ W from hp.localFactor sm hx)
    exact lt_of_le_of_ne (bd (mem_range_self x)).1 (Ne.symm nz)
  obtain ⟨x,hx,lo⟩ := c.exists_isMinOn sm.2.1.nonempty hb.continuous.continuousOn
  let a := b x / 3
  have pa : 0 < a := div_pos (pos _ hx) (by norm_num)
  let χ := fun y => smoothTransition (b y / a - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((hb.div_const a).sub contDiff_const)
  let r := fun y => χ y • p y
  have hr : ContDiff ℝ ∞ r := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ W
    · exact hχ.contDiffAt.smul (localFactor.analytic hy).contDiffAt
    have by0 : b y = 0 := by
      by_contra nz
      exact hy (supp ▸ (show y ∈ Function.support b from nz))
    have dead : r =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hb.continuous.continuousAt.eventually
        (gt_mem_nhds (by rwa [by0] : b y < a))] with z hz
      have q : b z / a - 1 ≤ 0 := sub_nonpos.mpr (div_le_one_of_le₀ hz.le pa.le)
      simp [r,χ,Real.smoothTransition.zero_of_nonpos q]
    exact contDiffAt_const.congr_of_eventuallyEq dead
  have above (y) (hy : y ∈ X) : 2*a < b y := by
    have h : b x ≤ b y := lo hy
    unfold a
    linarith [pos x hx]
  have same (y) (hy : 2*a < b y) : r y = p y := by
    have q : 1 ≤ b y / a - 1 := by linarith [(le_div_iff₀ pa).mpr hy.le]
    simp only [r,χ,Real.smoothTransition.one_of_one_le q,one_smul]
  obtain ⟨δ,pδ,sub⟩ := c.exists_thickening_subset_open
    (isOpen_lt (continuous_const (y:=2*a)) hb.continuous) (fun y hy => above y hy)
  refine ⟨⟨r,hr.continuous⟩,δ,pδ,hr,fun y hy => (same y (above y hy)).trans (hp.fix hy),?_⟩
  intro y hy z hz
  change r z ∈ X
  rw [same z (sub (mem_thickening_iff.mpr ⟨y,hy,hz⟩))]
  exact (hp z).1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affine (z : Fin (j+1) → E) : Simplex j E :=
  ⟨fun a => ∑ i, a.val i • z i,continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩
lemma affine_face (z : Fin (j+2) → E) (i : Fin (j+2)) (a : BarySimplex j) :
    affine z (_root_.stdSimplex.map i.succAbove a) = affine (z ∘ i.succAbove) a := by
  change (∑ l, (Finsupp.mapDomain i.succAbove (Finsupp.equivFunOnFinite.symm a.val)) l • z l) =
    ∑ l, a.val l • z (i.succAbove l)
  rw [Fin.sum_univ_succAbove _ i,Finsupp.mapDomain_of_notMem_range _ _
    (show i ∉ Set.range i.succAbove from by rintro ⟨l,h⟩; exact Fin.succAbove_ne i l h),
    zero_smul,zero_add]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finsupp.mapDomain_apply Fin.succAbove_right_injective]
  rfl

lemma affine_ball (z : Fin (j+1) → E) {x : E} {d : ℝ}
    (small : ∀ i, dist (z i) x < d) (a : BarySimplex j) :
    affine z a ∈ Metric.ball x d := by
  obtain ⟨i,_,maximal⟩ := Finset.exists_max_image Finset.univ
    (fun i => dist (z i) x) Finset.univ_nonempty
  have centre : (∑ l, a.val l • x) = x := by rw [← Finset.sum_smul,a.property.2,one_smul]
  have diff : affine z a - x = ∑ l, a.val l • (z l - x) := by
    simp only [smul_sub,Finset.sum_sub_distrib,centre]
    rfl
  rw [Metric.mem_ball,dist_eq_norm,diff]
  apply lt_of_le_of_lt (norm_sum_le _ _)
  calc
    (∑ l, ‖a.val l • (z l - x)‖) ≤ ∑ l, a.val l * dist (z i) x := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [norm_smul,Real.norm_of_nonneg (a.property.1 l),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (maximal l hl) (a.property.1 l)
    _ = dist (z i) x := by rw [← Finset.sum_mul,a.property.2,one_mul]
    _ < d := small i
def vertices (s : Simplex m E) := fun i => s (_root_.stdSimplex.vertex i)
def flat (s : Simplex m E) := affine (vertices s)

lemma flat_face (s : Simplex (m+1) E) (i : Fin (m+2)) :
    simplexFace (flat s) i = flat (simplexFace s i) := by
  have eq : vertices (simplexFace s i) = vertices s ∘ i.succAbove := by
    funext a
    change s (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.vertex a)) = _
    rw [_root_.stdSimplex.map_vertex]
    rfl
  apply ContinuousMap.ext
  intro p
  change affine (vertices s) (_root_.stdSimplex.map i.succAbove p) = affine (vertices _) p
  rw [affine_face,eq]

def bary (z : Fin (m+1) → E) (t : Param m) : E :=
  (1 - ∑ i, t i) • z 0 + ∑ i, t i • z i.succ

lemma bary_smooth (z : Fin (m+1) → E) (r : ℕ) : ContDiff ℝ r (bary z) := by
  have h (i : Fin m) : ContDiff ℝ r (fun t : Param m => t i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff
  exact ((contDiff_const.sub (ContDiff.sum fun i _ => h i)).smul contDiff_const).add
    (ContDiff.sum fun i _ => (h i).smul contDiff_const)

lemma bary_apply (z : Fin (m+1) → E) (p : BarySimplex m) :
    bary z (fun i => p.val i.succ) = ∑ i, p.val i • z i := by
  have hx := p.property.2
  rw [Fin.sum_univ_succ] at hx
  rw [Fin.sum_univ_succ]
  simp only [bary,← hx,add_sub_cancel_right]

lemma flat_smooth (s : Simplex m E) : IsSmoothSimplex (flat s) :=
  ⟨bary (vertices s),bary_smooth _,fun p => bary_apply _ p⟩


def cylinder (R : C(E,E)) (m : ℕ) (s : Simplex m E) : WordPrism.Block m E :=
  ⟨fun u => R (u.2.val 0 • s u.1 + u.2.val 1 • flat s u.1),
    R.continuous.comp (((((continuous_apply (0 : Fin 2)).comp
      continuous_subtype_val).comp continuous_snd).smul (s.continuous.comp continuous_fst)).add
        ((((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).comp continuous_snd).smul
          ((flat s).continuous.comp continuous_fst)))⟩

lemma cylinder_face (R : C(E,E)) (s : Simplex (m+1) E) (i : Fin (m+2))
    (x : BarySimplex m) (r : BarySimplex 1) :
    cylinder R (m+1) s (_root_.stdSimplex.map i.succAbove x,r) =
      cylinder R m (simplexFace s i) (x,r) := by
  have v := DFunLike.congr_fun (flat_face s i) x
  change R (r.val 0 • simplexFace s i x + r.val 1 • simplexFace (flat s) i x) = _
  rw [v]
  rfl

end
end RouteEight.Bertini

/-! ## BertiniCycle -/

namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead

open CapChain (chainIn_add)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
variable {n d j k : ℕ} {X : Set (HSpace n)}
  {c : Chain j (HSpace n)} {δ : ℝ} {R : C(HSpace n,HSpace n)}

lemma cylinder_in (tube : ∀ x ∈ X, MapsTo R (ball x δ) X)
    {s : Simplex j (HSpace n)} (hs : ∀ t, s t ∈ X)
    (fine : ∀ x y, dist (s x) (s y) < δ) (z : BarySimplex j × BarySimplex 1) :
    cylinder R j s z ∈ X := by
  have small : flat s z.1 ∈ ball (s z.1) δ :=
    affine_ball _ (fun i => fine (_root_.stdSimplex.vertex i) z.1) z.1
  have p := fine z.1 z.1
  have one := z.2.property.2
  rw [Fin.sum_univ_two] at one
  exact tube _ (hs z.1) ((convex_ball (s z.1) δ)
    (show s z.1 ∈ ball (s z.1) δ from p) small (z.2.property.1 0) (z.2.property.1 1) one)

def straight (R : C(HSpace n,HSpace n)) (j : ℕ) (s : Simplex j (HSpace n)) :=
  R.comp (flat s)

lemma cylinder_start (fix : ∀ x ∈ X, R x = x)
    (s : Simplex j (HSpace n)) (hs : ∀ t, s t ∈ X) :
    WordPrism.slice (cylinder R j s) 0 = s := by
  apply ContinuousMap.ext
  intro t
  change R ((Pi.single (0:Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 • s t +
    (Pi.single (0:Fin 2) (1:ℝ) : Fin 2 → ℝ) 1 • flat s t) = s t
  simp [fix _ (hs t)]

lemma cylinder_end (R : C(HSpace n,HSpace n)) (s : Simplex j (HSpace n)) :
    WordPrism.slice (cylinder R j s) 1 = straight R j s := by
  apply ContinuousMap.ext
  intro t
  change R ((Pi.single (1:Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 • s t +
    (Pi.single (1:Fin 2) (1:ℝ) : Fin 2 → ℝ) 1 • flat s t) = R (flat s t)
  simp

lemma smooth_replace (sm : SmoothProj n d X) (hc : ChainIn X c) (zc : IsCycle c) :
    ∃ a : Chain j (HSpace n), ChainIn X a ∧ IsSmoothChain a ∧ IsCycle a ∧
      ∃ b, ChainIn X b ∧ boundary j b = c-a := by
  obtain ⟨R,δ,pδ,hr,fix,tube⟩ := smooth_tube sm
  obtain ⟨N,fine⟩ := eventually_diameter c pδ
  let u := (subdivision j)^[N] c
  obtain ⟨hu,zu,b,hb,eb⟩ := iterate_representative N c hc zc
  have inside (s) (hs : u s ≠ 0) :=
    cylinder_in tube (hu s hs) (fine N le_rfl s (Finsupp.mem_support_iff.mpr hs))
  let v := WordPrism.sweep (cylinder R) j u
  let a := WordPrism.push (straight R) j u
  have eq : boundary j v = u-a := WordPrism.sweep_bound
    (fun _ s => ∀ t, s t ∈ X) (cylinder R) (straight R)
    (fun _ s hs => cylinder_start fix s hs) (fun _ s _ => cylinder_end R s)
    (fun _ s _ i x r => cylinder_face R s i x r) u zu hu
  have pv : ChainIn X v := WordPrism.sweep_inside _ inside
  have rep (s) (hs : a s ≠ 0) : ∃ w, u w ≠ 0 ∧ straight R j w = s := by
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f:=straight R j) (s:=u) (Finsupp.mem_support_iff.mpr hs))
    exact ⟨w,Finsupp.mem_support_iff.mp hw,eq⟩
  refine ⟨a,?_,?_,WordPrism.moved_cycle zu eq,b+v,chainIn_add hb pv,?_⟩
  · intro s hs t
    obtain ⟨w,hw,rfl⟩ := rep s hs
    rw [← cylinder_end]
    exact inside w hw (t,_root_.stdSimplex.vertex 1)
  · intro s hs
    obtain ⟨w,_,rfl⟩ := rep s hs
    obtain ⟨g,hg,e⟩ := flat_smooth w
    refine ⟨R ∘ g,fun m => (contDiff_infty.mp hr m).comp (hg m),?_⟩
    intro t
    exact congrArg R (e t)
  rw [map_add,eb,eq]
  change c-u+(u-a) = c-a
  abel

theorem smooth_fundamental (sm : SmoothProj n d X) (pos : 0 < d) (deg : j = 2*d) :
    ∃ t : Chain j (HSpace n), ChainIn X t ∧ IsSmoothChain t ∧ IsCycle t ∧
      ¬ ∃ b, ChainIn X b ∧ boundary j b = t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have e : j = 2*k+2 := by omega
  clear deg
  subst j
  obtain ⟨c,hc,zc,no⟩ := LocalCap.fundamental n k X sm
  obtain ⟨a,ha,sa,za,b,hb,eb⟩ := smooth_replace sm hc zc
  refine ⟨a,ha,sa,za,?_⟩
  rintro ⟨w,hw,ew⟩
  exact no ⟨b+w,chainIn_add hb hw,by rw [map_add,eb,ew,sub_add_cancel]⟩

end
end RouteEight.Bertini

/-! ## DualCap -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

abbrev Cochain (p : ℕ) (E : Type) [TopologicalSpace E] := Chain p E →ₗ[ℚ] ℚ

def cob {E : Type} [TopologicalSpace E] {p : ℕ} (α : Cochain p E) : Cochain (p+1) E :=
  α.comp (boundary p)

def first {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V) : Simplex p V :=
  s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))), _root_.stdSimplex.continuous_map _⟩

def lastPart {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V) : Simplex t V :=
  s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))), _root_.stdSimplex.continuous_map _⟩

def hit {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Cochain p V) : Chain j V →ₗ[ℚ] Chain t V :=
  Finsupp.linearCombination ℚ fun s =>
    (α (Finsupp.single (first p t d s) 1)) • Finsupp.single (lastPart p t d s) (1 : ℚ)

lemma hit_one {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Cochain p V) (s : Simplex j V) :
    hit p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (first p t d s) 1)) • Finsupp.single (lastPart p t d s) (1 : ℚ) := by
  simp only [hit,Finsupp.linearCombination_single,one_smul]

def sign : ℕ → ℚ
  | 0 => 1
  | p+1 => -(-1:ℚ)^p * sign p

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

lemma sign_ne (p : ℕ) : sign p ≠ 0 := by
  induction p with
  | zero => simp [sign]
  | succ p ih => exact mul_ne_zero (by simp) ih

lemma cob_cob (α : Cochain p E) : cob (cob α) = 0 := by
  apply LinearMap.ext
  intro b
  change α (boundary p (boundary (p+1) b)) = 0
  rw [bd_bd,map_zero]

lemma cob_sub (α β : Cochain p E) : cob (α-β) = cob α - cob β := rfl

def cap (j : ℕ) (e : j+p=N) (α : Cochain p E) (z : Chain N E) :=
  sign p • hit p j e α z

lemma cap_in_set (e : j+p=N) (α : Cochain p E) {z : Chain N E} (hz : On X z) :
    On X (cap j e α z) :=
  On.scale (cap_in (by intros; rfl) hit_one e α hz) _

lemma cap_sub (e : j+p=N) (α β : Cochain p E) (z : Chain N E) :
    cap j e (α-β) z = cap j e α z - cap j e β z := by
  unfold cap
  rw [← smul_sub]
  congr 1
  apply WordPrism.agree (hit p j e (α-β)) (hit p j e α - hit p j e β) z
  intro t _
  rw [LinearMap.sub_apply,hit_one,hit_one,hit_one,LinearMap.sub_apply,sub_smul]


lemma cap_bd (e : j+1+p=N) (α : Cochain p E) (z : Chain N E) (hz : IsCycle z) :
    boundary j (cap (j+1) e α z) = cap j (by omega) (cob α) z := by
  cases N with
  | zero => omega
  | succ N =>
    have d : j+p=N := by omega
    have h := cap_boundary (by intros; rfl) (by intros; rfl) hit_one d α z
    rw [show boundary N z = 0 from hz,map_zero] at h
    have g := congrArg ((-1:ℚ)^p • ·) h
    simp only [smul_zero,smul_add,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] at g
    unfold cap cob
    rw [map_smul,sign,neg_mul,mul_comm,neg_smul,← smul_smul]
    rw [← smul_neg]
    exact congrArg (sign p • ·) (eq_neg_of_add_eq_zero_right g.symm)

lemma cap_move (e : j+p=N) (α : Cochain p E) (w : Chain (N+1) E) :
    cap j e α (boundary N w) = boundary j ((-1:ℚ)^p • cap (j+1) (by omega) α w) +
      (-1:ℚ)^(p+1) • cap j (by omega) (cob α) w := by
  unfold cap cob
  rw [cap_boundary (by intros; rfl) (by intros; rfl) hit_one e,smul_add,add_comm,
    map_smul,map_smul,smul_comm,sign,smul_smul,pow_succ]
  have h : (-1:ℚ)^p * -1 * (-(-1:ℚ)^p * sign p) = sign p := by
    calc
      _ = ((-1:ℚ)^p * (-1:ℚ)^p) * sign p := by ring
      _ = _ := by rw [← mul_pow]; simp
  rw [smul_smul,h]


structure Track (X : Set E) (N : ℕ) where
  T : ℕ → Chain N E
  t : ∀ n, On X (T n)
  z : ∀ n, IsCycle (T n)
  live : ∀ n x, x ∈ X → ¬ Van X {x} (T n)
  small : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ (T n).support, ∀ u v, dist (s u) (s v) < ε
  step : ∀ n, subdivision N (T n) = T (n+1)

namespace Track
variable (m : Track X N)

def W (n : ℕ) := correction N (m.T n)

lemma W_in (n : ℕ) : On X (m.W n) := correction_inside _ (m.t n)

lemma W_bd (n : ℕ) : boundary N (m.W n) = m.T n - m.T (n+1) :=
  (boundary_correction_cycle _ (m.z n)).trans (by rw [m.step])

lemma W_fine {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ (m.W n).support, ∀ u v, dist (s u) (s v) < ε := by
  filter_upwards [m.small ε pos] with n h
  intro t ht u v
  obtain ⟨s,hs,sub⟩ := correction_ranges (m.T n) t (Finsupp.mem_support_iff.mp ht)
  obtain ⟨x,hx⟩ := sub (mem_range_self u)
  obtain ⟨y,hy⟩ := sub (mem_range_self v)
  rw [← hx,← hy]
  exact h s hs x y

def A (j : ℕ) (e : j+p=N) (α : Cochain p E) (n : ℕ) := cap j e α (m.T n)

def B (j : ℕ) (e : j+p=N+1) (α : Cochain p E) (n : ℕ) :=
  (-1:ℚ)^p • cap j e α (m.W n)

lemma A_in (e : j+p=N) (α : Cochain p E) (n : ℕ) : On X (m.A j e α n) :=
  cap_in_set e α (m.t n)

lemma B_in (e : j+p=N+1) (α : Cochain p E) (n : ℕ) : On X (m.B j e α n) :=
  (cap_in_set e α (m.W_in n)).scale _

lemma A_sub (e : j+p=N) (α β : Cochain p E) (n : ℕ) :
    m.A j e (α-β) n = m.A j e α n - m.A j e β n :=
  cap_sub e α β _


lemma B_sub (e : j+p=N+1) (α β : Cochain p E) (n : ℕ) :
    m.B j e (α-β) n = m.B j e α n - m.B j e β n := by
  rw [B,B,B,cap_sub,smul_sub]

lemma A_bd (e : j+1+p=N) (α : Cochain p E) (n : ℕ) :
    boundary j (m.A (j+1) e α n) = m.A j (by omega) (cob α) n :=
  cap_bd e α _ (m.z n)

lemma A_move (e : j+p=N) (α : Cochain p E) (n : ℕ) :
    m.A j e α n - m.A j e α (n+1) = boundary j (m.B (j+1) (by omega) α n) +
      m.B j (by omega) (cob α) n := by
  have h := cap_move e α (m.W n)
  rw [m.W_bd] at h
  simpa only [A,B,cap,map_sub,smul_sub] using h

end Track

end
end RouteEight.Duality

/-! ## DualGerm -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

def Silent (X U : Set E) (α : Cochain p E) :=
  ∀ c, On (X ∩ U) c → α c = 0

def silence (X : Set E) (α : Cochain p E) := ⋃ U : Set E, ⋃ (_ : IsOpen U), ⋃ (_ : Silent X U α), U

def Gone (X K : Set E) (α : Cochain p E) := K ⊆ silence X α

variable {α β γ : Cochain p E} {x : E}

lemma open_silence (X : Set E) (α : Cochain p E) : IsOpen (silence X α) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun o => isOpen_iUnion fun _ => o

lemma Silent.near (h : Silent X D α) (o : IsOpen D) : Gone X D α :=
  fun _ hx => mem_iUnion.mpr ⟨D,mem_iUnion.mpr ⟨o,mem_iUnion.mpr ⟨h,hx⟩⟩⟩

lemma Silent.at_pt (h : Silent X D α) (o : IsOpen D) (hx : x ∈ D) : x ∈ silence X α :=
  h.near o hx

lemma silent_nbhd (h : x ∈ silence X α) : ∃ D, IsOpen D ∧ x ∈ D ∧ Silent X D α := by
  obtain ⟨U,h⟩ := mem_iUnion.mp h
  obtain ⟨o,h⟩ := mem_iUnion.mp h
  obtain ⟨e,h⟩ := mem_iUnion.mp h
  exact ⟨U,o,h,e⟩

lemma Gone.restrict (h : Gone X K α) (i : D ⊆ K) : Gone X D α := i.trans h

lemma Gone.union (h : Gone X K α) (g : Gone X L α) : Gone X (K ∪ L) α := union_subset h g

lemma Gone.sub (h : Gone X K α) (g : Gone X K β) : Gone X K (α-β) := by
  intro x hx
  obtain ⟨A,o,u,f⟩ := silent_nbhd (h hx)
  obtain ⟨B,d,v,k⟩ := silent_nbhd (g hx)
  refine Silent.at_pt (D:=A ∩ B) ?_ (o.inter d) ⟨u,v⟩
  intro c hc
  rw [LinearMap.sub_apply,f c (hc.mono (inter_subset_inter_right _ inter_subset_left)),
    k c (hc.mono (inter_subset_inter_right _ inter_subset_right)),sub_zero]

lemma Gone.coboundary (h : Gone X K α) : Gone X K (cob α) := by
  intro x hx
  obtain ⟨A,o,u,f⟩ := silent_nbhd (h hx)
  exact Silent.at_pt (fun _ hc => f _ hc.bd) o u

lemma gone_zero (X K : Set E) (p : ℕ) : Gone X K (0 : Cochain p E) :=
  (Silent.near (fun _ _ => rfl) isOpen_univ).restrict (subset_univ _)

lemma Gone.swap (h : Gone X K (α-β)) : Gone X K (β-α) := by
  simpa only [zero_sub,neg_sub] using (gone_zero X K p).sub h

lemma Gone.join (h : Gone X K (α-β)) (g : Gone X K (β-γ)) : Gone X K (α-γ) := by
  have e := h.sub g.swap
  rwa [show α-β-(γ-β) = α-γ by abel] at e

lemma Gone.patch (ck : IsClosed K) (cl : IsClosed L) (h : Gone X (K ∩ L) (α-β)) :
    ∃ γ, Gone X K (γ-α) ∧ Gone X L (γ-β) := by
  let O := silence X (α-β)
  have d : Disjoint (K ∩ Oᶜ) L := disjoint_left.mpr fun _ hk hl => hk.2 (h ⟨hk.1,hl⟩)
  obtain ⟨A,B,oa,ob,a,b,dis⟩ :=
    normal_separation (ck.inter (open_silence _ _).isClosed_compl) cl d
  let z := (_root_.stdSimplex.vertex 0 : BarySimplex p)
  let γ : Cochain p E := Finsupp.linearCombination ℚ fun t =>
    if t z ∈ A then α (Finsupp.single t 1) else β (Finsupp.single t 1)
  have val (s : Simplex p E) : γ (Finsupp.single s 1) =
      if s z ∈ A then α (Finsupp.single s 1) else β (Finsupp.single s 1) := by
    simp only [γ,Finsupp.linearCombination_single,one_smul]
  refine ⟨γ,?_,?_⟩
  · intro x hx
    by_cases ho : x ∈ O
    · obtain ⟨D,o,xd,e⟩ := silent_nbhd ho
      refine Silent.at_pt ?_ o xd
      intro c hc
      rw [LinearMap.sub_apply,sub_eq_zero]
      apply on_eq
      intro s hs
      have eq := e _ (On.atom 1 (hc _ hs))
      rw [LinearMap.sub_apply,sub_eq_zero] at eq
      rw [val,eq,ite_self]
    refine Silent.at_pt ?_ oa (a ⟨hx,ho⟩)
    intro c hc
    rw [LinearMap.sub_apply,sub_eq_zero]
    apply on_eq
    intro s hs
    rw [val,if_pos (hc _ hs z).2]
  intro x hx
  refine Silent.at_pt ?_ ob (b hx)
  intro c hc
  rw [LinearMap.sub_apply,sub_eq_zero]
  apply on_eq
  intro s hs
  rw [val,if_neg (fun e => disjoint_left.mp dis e (hc _ hs z).2)]


lemma Gone.ball (ck : IsCompact K) (h : Gone X K α) :
    ∃ ε > (0:ℝ), ∀ x ∈ K, Silent X (Metric.ball x ε) α := by
  let I := {D : Set E // IsOpen D ∧ Silent X D α}
  have cov : K ⊆ ⋃ D : I, D.val := by
    intro x hx
    obtain ⟨D,o,m,e⟩ := silent_nbhd (h hx)
    exact mem_iUnion.mpr ⟨⟨D,o,e⟩,m⟩
  obtain ⟨ε,pos,s⟩ := lebesgue_number_lemma_of_metric ck (fun i : I => i.property.1) cov
  refine ⟨ε,pos,?_⟩
  intro x hx c hc
  obtain ⟨D,e⟩ := s x hx
  exact D.property.2 c (hc.mono (inter_subset_inter_right _ e))

lemma Gone.cap_uniform (ck : IsCompact K) (h : Gone X K α) :
    ∃ D, IsOpen D ∧ K ⊆ D ∧ ∃ ε > (0:ℝ), ∀ {N j : ℕ} (e : j+p=N) (z : Chain N E),
      On X z → (∀ s ∈ z.support, ∀ u v, dist (s u) (s v) < ε) → On Dᶜ (cap j e α z) := by
  obtain ⟨r,pos,localize⟩ := h.ball ck
  let ε := r/2
  have pe : 0 < ε := half_pos pos
  refine ⟨thickening ε K,isOpen_thickening,self_subset_thickening pe _,ε,pe,?_⟩
  intro N j e z hz fine
  apply On.scale
  apply linear_in
  intro s hs
  rw [hit_one]
  by_cases u : ∀ t, s t ∉ thickening ε K
  · exact On.scale (On.atom 1 (fun t => u (_root_.stdSimplex.map
      (fun i : Fin (j+1) => (⟨p+i.val, by omega⟩ : Fin (N+1))) t))) _
  push Not at u
  obtain ⟨t,ht⟩ := u
  obtain ⟨x,hx,tx⟩ := mem_thickening_iff.mp ht
  have hit (v) : s v ∈ X ∩ Metric.ball x r := by
    refine ⟨hz s hs v,mem_ball.mpr ?_⟩
    have le := fine s (Finsupp.mem_support_iff.mpr hs) v t
    exact lt_of_le_of_lt (dist_triangle _ (s t) _)
      ((add_lt_add le tx).trans_eq (add_halves r))
  have f : On (X ∩ Metric.ball x r) (Finsupp.single (first p j e s) 1) :=
    On.atom _ (fun _ => hit _)
  rw [localize _ hx _ f,zero_smul]
  exact On.zero _

lemma Gone.A_off (h : Gone X K α) (ck : IsCompact K)
    (m : Track X N) (e : j+p=N) :
    ∀ᶠ n in atTop, On Kᶜ (m.A j e α n) := by
  obtain ⟨D,_,s,ε,hε,f⟩ := h.cap_uniform ck
  filter_upwards [m.small ε hε] with n u
  exact (f e _ (m.t n) u).mono (compl_subset_compl.mpr s)

lemma Gone.B_off_near (h : Gone X K α) (ck : IsCompact K)
    (m : Track X N) (e : j+p=N+1) :
    ∃ D, IsOpen D ∧ K ⊆ D ∧ ∀ᶠ n in atTop, On Dᶜ (m.B j e α n) := by
  obtain ⟨D,o,s,ε,hε,f⟩ := h.cap_uniform ck
  refine ⟨D,o,s,?_⟩
  filter_upwards [m.W_fine hε] with n u
  exact (f e _ (m.W_in n) u).scale _

lemma Gone.B_off (h : Gone X K α) (ck : IsCompact K)
    (m : Track X N) (e : j+p=N+1) :
    ∀ᶠ n in atTop, On Kᶜ (m.B j e α n) := by
  obtain ⟨D,_,s,h⟩ := h.B_off_near ck m e
  exact h.mono fun n hn => hn.mono (compl_subset_compl.mpr s)

end
end RouteEight.Duality

/-! ## DualSmall -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap
lemma factor_on {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (M : Submodule ℚ A) (F : A →ₗ[ℚ] B) (L : A →ₗ[ℚ] ℚ)
    (h : ∀ x ∈ M, F x = 0 → L x = 0) :
    ∃ H : B →ₗ[ℚ] ℚ, ∀ x ∈ M, L x = H (F x) := by
  let G := M.map (F.prod L)
  have miss : ((0:B),(1:ℚ)) ∉ G := by
    rintro ⟨x,hx,hg⟩
    exact zero_ne_one ((h x hx (congrArg Prod.fst hg)).symm.trans (congrArg Prod.snd hg))
  obtain ⟨g,hg,one⟩ := LinearMap.exists_extend_of_notMem (0 : G →ₗ[ℚ] ℚ) miss (-1)
  refine ⟨g.comp (LinearMap.inl ℚ B ℚ),?_⟩
  intro x hx
  have e : g (F x, L x) = 0 := LinearMap.ext_iff.mp hg ⟨(F x,L x),x,hx,rfl⟩
  have decomp : (F x,L x) = (F x,0) + L x • ((0:B),(1:ℚ)) := by
    ext <;> simp
  rw [decomp,map_add,map_smul,one,smul_eq_mul,mul_neg_one,← sub_eq_add_neg,sub_eq_zero] at e
  exact e.symm


variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

variable {I : Type} {O : I → Set E}

lemma small_from_ranges {a : Chain j E} {b : Chain s E} (h : a ∈ small j O)
    (r : ∀ t, b t ≠ 0 → ∃ z ∈ a.support, range t ⊆ range z) : b ∈ small s O := by
  apply (mem_small O _).mpr
  intro t ht
  obtain ⟨z,hz,sub⟩ := r t (Finsupp.mem_support_iff.mp ht)
  obtain ⟨i,hi⟩ := (mem_small O _).mp h z hz
  refine ⟨i,?_⟩
  intro x
  obtain ⟨y,eq⟩ := sub (mem_range_self x)
  exact eq ▸ hi y

lemma zero_small {α : Cochain p E} (f : ∀ i, Silent X (O i) α)
    {c : Chain p E} (hc : On X c) (h : c ∈ small p O) : α c = 0 := by
  apply on_eq α 0 c
  intro z hz
  obtain ⟨i,g⟩ := (mem_small O _).mp h z (Finsupp.mem_support_iff.mpr hz)
  exact f i _ (On.atom 1 fun y => ⟨hc _ hz y,g y⟩)

lemma small_boundary (α : Cochain p E) (f : ∀ i, Silent X (O i) (cob α))
    (n : ℕ) (b : Chain (p+1) E) (hb : On X b) (h : boundary p b ∈ small p O)
    (sm : (subdivision (p+1))^[n] b ∈ small (p+1) O) : α (boundary p b) = 0 := by
  induction n generalizing b with
  | zero => exact zero_small f hb sm
  | succ n ih =>
    rw [Function.iterate_succ_apply] at sm
    have g := small_from_ranges h (subdivision_ranges _)
    rw [← boundary_subdivision] at g
    have low := ih _ (iterate_inside 1 b hb) g sm
    have z : α (boundary p (correction p (boundary p b))) = 0 :=
      zero_small f (correction_inside _ hb.bd) (small_from_ranges h (correction_ranges _))
    change α (boundary p (subdivision (p+1) b)) = 0 at low
    have e := congrArg (α ∘ boundary p) (boundary_correction_succ p b)
    simp only [Function.comp_apply,bd_bd,map_sub,map_zero,low,z,sub_zero] at e
    exact e.symm

lemma small_fill_zero {α : Cochain p E} (s : K ⊆ X)
    (op : ∀ i, IsOpen (O i)) (cov : K ⊆ ⋃ i, O i)
    (f : ∀ i, Silent X (O i) (cob α)) {a : Chain p E} (ha : a ∈ small p O)
    (fill : Fills K a) : α a = 0 := by
  obtain ⟨b,hb,rfl⟩ := fill
  obtain ⟨n,g⟩ := eventually_subordinate b O op
    (fun _ hs y => mem_iUnion.mp (cov (hb.support hs y)))
  exact small_boundary α f n _ (hb.mono s) ha (g n le_rfl)

def neighborhoods (X : Set E) (α : Cochain p E) :=
  {D : Set E // IsOpen D ∧ Silent X D α}

lemma quiet_cover {β : Cochain p E} (h : Gone X K β) :
    K ⊆ ⋃ U : neighborhoods X β, U.val := by
  intro x hx
  obtain ⟨U,o,v,u⟩ := silent_nbhd (h hx)
  exact mem_iUnion.mpr ⟨⟨U,o,u⟩,v⟩

lemma primitive_of_fill {α : Cochain (p+1) E} (o : IsOpen D) (sub : K ⊆ D) (kx : K ⊆ X)
    (h : Gone X (X ∩ D) (cob α))
    (fill : ∀ a : Chain (p+1) E, On (X ∩ D) a → IsCycle a → Fills (X ∩ D) a) :
    ∃ β, Gone X K (cob β-α) := by
  let O := fun U : neighborhoods X (cob α) => U.val
  let M := small (p+1) O ⊓ SmallChainsProof.W863SupportClasses.supportedChains (p+1) (X ∩ D)
  have z (a) (ha : a ∈ M) (za : boundary p a = 0) : α a = 0 :=
    small_fill_zero (K:=X ∩ D) (O:=O) inter_subset_left (fun U => U.property.1) (quiet_cover h)
      (fun U => U.property.2) ha.1 (fill a ((On.mem _ _).mp ha.2) za)
  obtain ⟨β,e⟩ := factor_on M (boundary p) α z
  refine ⟨β,?_⟩
  intro x hx
  obtain ⟨U,ou,u,g⟩ := silent_nbhd (h ⟨kx hx,sub hx⟩)
  refine Silent.at_pt ?_ (o.inter ou) ⟨sub hx,u⟩
  intro a ha
  rw [LinearMap.sub_apply,sub_eq_zero]
  exact (e a ⟨(mem_small _ _).mpr fun _ hs =>
    ⟨⟨U,ou,g⟩,fun y => (ha.support hs y).2.2⟩,
    (On.mem _ _).mpr (ha.mono fun _ w => ⟨w.1,w.2.1⟩)⟩).symm


variable [Zero E] {q : ℕ} {l r : Fin q → ℝ}

lemma convex_window (w : Window X (Fin q → ℝ)) {U : Set (Fin q → ℝ)}
    (cv : Convex ℝ U) (ne : U.Nonempty) (c : Chain j E)
    (h : On (w.g '' U) c) (z : LocalCap.Closed c) : Fills (w.g '' U) c := by
  have sub := w.image_dom U
  have map : MapsTo w.f (w.g '' U) U := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [w.right]
  have con := w.df.mono sub
  have a := fill_convex cv ne (h.send_to con map) (send_closed z con h)
  have b := a.send_to w.dg.continuousOn (mapsTo_image w.g U)
  rwa [send_back con w.dg.continuousOn map (fun x hx => w.left x (sub hx)) h] at b

lemma window_nbhd (w : Window X (Fin q → ℝ)) (b : l ≤ r)
    {O : Set E} (o : IsOpen O) (s : w.box l r ⊆ O) :
    ∃ D : Set E, IsOpen D ∧ w.box l r ⊆ D ∧ X ∩ D ⊆ O ∧
      ∀ {j : ℕ} (c : Chain j E), On (X ∩ D) c → LocalCap.Closed c → Fills (X ∩ D) c := by
  obtain ⟨δ,pos,h⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_thickening_subset_open
    (o.preimage w.dg) (image_subset_iff.mp s)
  let U := thickening δ (Icc l r)
  obtain ⟨V,v,e⟩ := continuousOn_iff'.mp w.df U isOpen_thickening
  have eq : X ∩ (w.O ∩ V) = w.g '' U := by
    ext x
    constructor
    · rintro ⟨a,ox,vx⟩
      have t : x ∈ w.f ⁻¹' U ∩ (X ∩ w.O) := by rw [e]; exact ⟨vx,a,ox⟩
      exact ⟨_,t.1,w.left x t.2⟩
    rintro ⟨y,hy,rfl⟩
    have t : w.g y ∈ w.f ⁻¹' U ∩ (X ∩ w.O) :=
      ⟨show w.f (w.g y) ∈ U by rwa [w.right],w.hits _⟩
    rw [e] at t
    exact ⟨t.2.1,t.2.2,t.1⟩
  have sub : w.box l r ⊆ w.O ∩ V :=
    (show w.box l r ⊆ X ∩ (w.O ∩ V) by
      rw [eq]
      exact image_mono (self_subset_thickening pos _)).trans inter_subset_right
  refine ⟨w.O ∩ V,w.op.inter v,sub,?_,?_⟩
  · rw [eq]
    exact image_subset_iff.mpr h
  rw [eq]
  intro j
  exact convex_window w ((convex_Icc l r).thickening δ)
    ⟨l,self_subset_thickening pos _ (left_mem_Icc.mpr b)⟩

lemma box_primitive (w : Window X (Fin q → ℝ)) (b : l ≤ r) {α : Cochain (p+1) E}
    (h : Gone X (w.box l r) (cob α)) : ∃ β, Gone X (w.box l r) (cob β-α) := by
  obtain ⟨D,o,u,v,f⟩ := window_nbhd w b (open_silence _ _) h
  exact primitive_of_fill o u (w.image_x _) v (fun a ha za => f a ha (Closed.pos za))


lemma constant_germ (atlas : Atlas X N) {x : E} (hx : x ∈ X)
    {β : Cochain 0 E} (h : x ∈ silence X (cob β)) :
    ∃ t : ℚ, x ∈ silence X (β - t • wt 0) := by
  obtain ⟨U,o,xu,u⟩ := silent_nbhd h
  obtain ⟨w,hw⟩ := atlas x hx
  obtain ⟨a,b,ab,n,s⟩ := w.basis hw (o.mem_nhds xu)
  obtain ⟨D,op,d,k,f⟩ := window_nbhd w ab o s
  have xd := d (mem_of_mem_nhdsWithin hx n)
  refine ⟨β (point 0 x),Silent.at_pt ?_ op xd⟩
  intro c hc
  have z : LocalCap.Closed (c - wt 0 c • point 0 x) :=
    ⟨trivial,fun _ => by rw [map_sub,map_smul,point_wt,smul_eq_mul,mul_one,sub_self]⟩
  obtain ⟨v,hv,ev⟩ := f _ (hc.sub ((point_on (X:=X ∩ D) (p:=x) ⟨hx,xd⟩ 0).scale _)) z
  have g : β (boundary 0 v) = 0 := u _ (hv.mono (fun _ hy => ⟨hy.1,k hy⟩))
  rw [ev,map_sub,map_smul,smul_eq_mul,mul_comm] at g
  exact g

omit [Zero E] in
lemma cob_const (t : ℚ) : cob (t • (wt (E:=E) 0)) = 0 := by
  apply LinearMap.ext
  intro z
  change t • wt 0 (boundary 0 z) = 0
  rw [wt_bd,parity_zero,zero_mul,smul_zero]

omit [Zero E] in
lemma cap_const (t : ℚ) (z : Chain j E) : cap j rfl (t • wt 0) z = t • z := by
  rw [cap,sign,one_smul]
  refine WordPrism.agree (hit 0 j rfl (t • wt 0)) (t • (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E)) z ?_
  intro s _
  rw [hit_one,LinearMap.smul_apply,wt_one,smul_eq_mul,mul_one,
    LinearMap.smul_apply,LinearMap.id_apply]
  have eq : lastPart 0 j rfl s = s := by
    apply ContinuousMap.ext
    intro a
    have e : (fun i : Fin (j+1) => (⟨0+i.val,by omega⟩ : Fin (j+1))) = id := by
      ext
      simp
    change s (_root_.stdSimplex.map _ a) = s a
    rw [e,_root_.stdSimplex.map_id_apply]
  rw [eq]

lemma Track.detect_zero (m : Track X N) (atlas : Atlas X N)
    (sk : K ⊆ X) {β : Cochain 0 E} (h : Gone X K (cob β))
    (g : ∀ᶠ n in atTop, Van X K (m.A N rfl β n)) : Gone X K β := by
  intro x hx
  obtain ⟨t,p⟩ := constant_germ atlas (sk hx) (h hx)
  have q : Gone X {x} (β - t • wt 0) := singleton_subset_iff.mpr p
  obtain ⟨n,hv,ho⟩ := (g.and (q.A_off isCompact_singleton m (j:=N) rfl)).exists
  have u := (hv.at_point hx).sub (Van.off ho X)
  rw [m.A_sub,sub_sub_cancel,Track.A,cap_const] at u
  have z : t = 0 := by
    by_contra e
    exact m.live n x (sk hx) (u.cancel e)
  simpa only [z,zero_smul,sub_zero] using p

end
end RouteEight.Duality

/-! ## DualDatum -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

lemma Track.accumulate (m : Track X N) (e : j+p=N+1) (β : Cochain p E)
    {w : Chain j E} (hw : On X w) (i : ℕ) :
    ∃ b : ℕ → Chain j E, b i = w ∧ (∀ n, On X (b n)) ∧
      ∀ n, b n - b (n+1) = m.B j e β n := by
  let P := fun n => ∑ a ∈ Finset.range n, m.B j e β a
  have h (n) : On X (P n) := On.sum fun _ _ => m.B_in _ _ _
  refine ⟨fun n => w + P i - P n,add_sub_cancel_right _ _,fun n => (hw.add (h i)).sub (h n),?_⟩
  intro n
  have z : P (n+1) = P n + m.B j e β n := Finset.sum_range_succ _ _
  dsimp only
  rw [z]
  abel

lemma carry_off {r : ℕ → Chain j E} {i : ℕ} (hi : On Kᶜ (r i))
    (step : ∀ n ≥ i, On Kᶜ (r n-r (n+1))) : ∀ᶠ n in atTop, On Kᶜ (r n) := by
  apply eventually_atTop.mpr
  refine ⟨i,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact hi
  | succ n hn ih => simpa only [sub_sub_cancel] using ih.sub (step n hn)

/-- One cycle in the mapping cone of capping with an orientation, recorded along
the subdivision path.  The five terms use only chains, with no quotient choices. -/
structure Datum (m : Track X N) (K : Set E) (e : j+1+p=N) (α : Cochain (p+1) E)
    (c : ℕ → Chain (j+1) E) : Prop where
  closed : Gone X K (cob α)
  inside : ∀ n, On X (c n)
  walk : ∀ n, c n - c (n+1) = m.B (j+1) (by omega) α n
  rel : ∀ᶠ n in atTop, On Kᶜ (boundary j (c n) - m.A j (by omega) α n)

def Solves (m : Track X N) (K : Set E) (e : j+1+p=N) (α : Cochain (p+1) E)
    (c : ℕ → Chain (j+1) E) (β : Cochain p E) : Prop :=
  Gone X K (cob β - α) ∧ ∀ᶠ n in atTop, Van X K (m.A (j+1) e β n - c n)

def Dual (m : Track X N) (K : Set E) : Prop :=
  ∀ {j p : ℕ} (e : j+1+p=N) (α : Cochain (p+1) E) (c : ℕ → Chain (j+1) E),
    Datum m K e α c → ∃ β, Solves m K e α c β


variable {m : Track X N} {e : j+1+p=N}
    {α : Cochain (p+1) E} {β : Cochain p E} {c : ℕ → Chain (j+1) E}

lemma Datum.restrict (d : Datum m K e α c) (s : L ⊆ K) : Datum m L e α c :=
  ⟨d.closed.restrict s,d.inside,d.walk,d.rel.mono fun _ h => h.mono (compl_subset_compl.mpr s)⟩

lemma Solves.restrict (d : Solves m K e α c β) (s : L ⊆ K) : Solves m L e α c β :=
  ⟨d.1.restrict s,d.2.mono fun _ h => h.restrict s⟩

lemma Datum.thicken (d : Datum m K e α c) (ck : IsCompact K) :
    ∃ D, IsOpen D ∧ K ⊆ D ∧ Datum m D e α c := by
  obtain ⟨V,o,s,h⟩ := d.closed.B_off_near ck m (j:=j) (by omega)
  obtain ⟨i,q⟩ := eventually_atTop.mp (h.and d.rel)
  let r := fun n => boundary j (c n) - m.A j (by omega) α n
  let D := V ∩ (carrier (r i))ᶜ ∩ silence X (cob α)
  have op : IsOpen D := (o.inter (compact_carrier _).isClosed.isOpen_compl).inter (open_silence _ _)
  have sub : K ⊆ D := by
    intro x hx
    exact ⟨⟨s hx,fun u => (q i le_rfl).2.carrier_sub u hx⟩,d.closed hx⟩
  refine ⟨D,op,sub,⟨inter_subset_right,d.inside,d.walk,?_⟩⟩
  have ini : On Dᶜ (r i) := (on_carrier _).mono fun _ hy hd => hd.1.2 hy
  apply carry_off ini
  intro n hn
  have eq : r n - r (n+1) = -m.B j (by omega) (cob α) n := by
    unfold r
    rw [sub_sub_sub_comm,← map_sub,d.walk,m.A_move]
    abel
  rw [eq]
  exact (q n hn).1.neg.mono (compl_subset_compl.mpr fun _ hz => hz.1.1)

lemma Datum.compatible (d : Datum m K e α c) (ck : IsCompact K)
    (h : Solves m K e α c β) :
    ∃ b : ℕ → Chain (j+2) E, (∀ n, On X (b n)) ∧
      (∀ n, b n - b (n+1) = m.B (j+2) (by omega) β n) ∧
      ∀ᶠ n in atTop, On Kᶜ (m.A (j+1) e β n - c n - boundary (j+1) (b n)) := by
  obtain ⟨i,p⟩ := eventually_atTop.mp ((h.1.B_off ck m (j:=j+1) (by omega)).and h.2)
  obtain ⟨a,ha,q⟩ := (p i le_rfl).2
  obtain ⟨b,be,bi,bw⟩ := m.accumulate (by omega) β ha i
  refine ⟨b,bi,bw,?_⟩
  let r := fun n => m.A (j+1) e β n - c n - boundary (j+1) (b n)
  have ri : On Kᶜ (r i) := by unfold r; rwa [be]
  apply carry_off ri
  intro n hn
  have eq : r n - r (n+1) = m.B (j+1) (by omega) (cob β - α) n := by
    unfold r
    rw [sub_sub_sub_comm,← map_sub,bw,sub_sub_sub_comm (m.A _ _ _ n),d.walk,m.A_move,m.B_sub]
    abel
  rw [eq]
  exact (p n hn).1

end
end RouteEight.Duality

/-! ## DualPropagate -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

variable {m : Track X N} {e : j+1+p=N}
    {α : Cochain (p+1) E} {β : Cochain p E} {c : ℕ → Chain (j+1) E}

lemma Datum.step_solution (d : Datum m K e α c) (h : Gone X K (cob β - α))
    {i : ℕ} (v : Van X K (m.A (j+1) e β i - c i))
    (b : ∀ n ≥ i, On Kᶜ (m.B (j+1) (by omega) (cob β-α) n)) :
    Solves m K e α c β := by
  refine ⟨h,eventually_atTop.mpr ⟨i,?_⟩⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact v
  | succ n hn ih =>
    have q := (Van.bd (m.B_in (p:=p) (j:=j+2) (by omega) β n) K).add (Van.off (b n hn) X)
    rw [m.B_sub,← d.walk n,← add_sub_assoc,← m.A_move e] at q
    rw [sub_sub_sub_comm] at q
    exact q.flip.plus ih

lemma Datum.rel_residual (d : Datum m K e α c) (ck : IsCompact K)
    (h : Gone X K (cob β - α)) :
    ∀ᶠ n in atTop, Rel X K (m.A (j+1) e β n - c n) := by
  filter_upwards [d.rel,h.A_off ck m (j:=j) (by omega)] with n a z
  refine ⟨(m.A_in _ _ n).sub (d.inside n),?_⟩
  rw [map_sub,m.A_bd]
  rw [m.A_sub] at z
  convert z.sub a using 1
  abel

lemma dual_empty (m : Track X N) : Dual m ∅ :=
  fun {_ _} _ _ _ _ => ⟨0,empty_subset _,Eventually.of_forall fun _ => Van.empty _ _⟩

lemma dual_shrink (m : Track X N) (ck : IsCompact K)
    (f : ∀ D, IsOpen D → K ⊆ D → ∃ S, K ⊆ S ∧ S ⊆ D ∧ Dual m S) : Dual m K := by
  intro j p e α c d
  obtain ⟨D,o,t,hd⟩ := d.thicken ck
  obtain ⟨S,s,g,pd⟩ := f D o t
  obtain ⟨β,b⟩ := pd e α c (hd.restrict g)
  exact ⟨β,b.restrict s⟩

end
end RouteEight.Duality

/-! ## DualUnion -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

structure Piece (m : Track X N) (K : Set E) (e : j+1+p=N) (α : Cochain (p+1) E)
    (c : ℕ → Chain (j+1) E) (β : Cochain p E) (b : ℕ → Chain (j+2) E) : Prop where
  near : Gone X K (cob β-α)
  inside : ∀ n, On X (b n)
  rel : ∀ᶠ n in atTop, On Kᶜ (m.A (j+1) e β n - c n - boundary (j+1) (b n))


variable {m : Track X N} {e : j+1+p=N}
    {α : Cochain (p+1) E} {β : Cochain p E} {c : ℕ → Chain (j+1) E}

variable {γ : Cochain p E} {a b : ℕ → Chain (j+2) E}

lemma Datum.piece (d : Datum m K e α c) (ck : IsCompact K) (dual : Dual m K) :
    ∃ β b, Piece m K e α c β b ∧ ∀ n, b n - b (n+1) = m.B (j+2) (by omega) β n := by
  obtain ⟨β,h⟩ := dual _ _ _ d
  obtain ⟨b,hb,w,t⟩ := d.compatible ck h
  exact ⟨β,b,⟨h.1,hb,t⟩,w⟩

lemma Piece.replace (h : Piece m K e α c β a) (ck : IsCompact K) {θ : Cochain p E}
    (g : Gone X K (θ-β)) : Piece m K e α c θ a := by
  have f := g.coboundary
  rw [cob_sub] at f
  refine ⟨f.join h.near,h.inside,?_⟩
  filter_upwards [h.rel,g.A_off ck m (j:=j+1) e] with n r t
  rw [m.A_sub] at t
  convert t.add r using 1
  abel

lemma Piece.patch (ck : IsCompact K) (cl : IsCompact L) (d : Datum m (K ∪ L) e α c)
    (h : Piece m K e α c β a) (g : Piece m L e α c γ b)
    (f : Gone X (K ∩ L) (β-γ))
    (v : ∀ᶠ n in atTop, Van X (K ∩ L) (a n-b n)) : ∃ θ, Solves m (K ∪ L) e α c θ := by
  obtain ⟨θ,u,w⟩ := f.patch ck.isClosed cl.isClosed
  have ho := h.replace ck u
  have go := g.replace cl w
  refine ⟨θ,ho.near.union go.near,?_⟩
  filter_upwards [ho.rel,go.rel,v] with n x y z
  obtain ⟨q,hq,t⟩ := z
  obtain ⟨r,_,hr,_,e',_⟩ := merge_fillers ck.isClosed cl.isClosed
    ((m.A_in _ θ n).sub (d.inside n)) (ho.inside n) (go.inside n) hq x y t
  exact ⟨r,hr,e'⟩

lemma Piece.delta_closed (h : Piece m K e α c β a) (g : Piece m L e α c γ b) :
    Gone X (K ∩ L) (cob (β-γ)) := by
  rw [cob_sub]
  exact (h.near.restrict inter_subset_left).join (g.near.restrict inter_subset_right).swap

lemma Piece.delta_rel (h : Piece m K e α c β a) (g : Piece m L e α c γ b) :
    ∀ᶠ n in atTop, On (K ∩ L)ᶜ (boundary (j+1) (a n - b n) - m.A (j+1) e (β-γ) n) := by
  filter_upwards [h.rel,g.rel] with n u w
  rw [map_sub,m.A_sub]
  convert (w.mono (compl_subset_compl.mpr (inter_subset_right : K ∩ L ⊆ L))).sub
    (u.mono (compl_subset_compl.mpr inter_subset_left)) using 1
  abel


theorem Dual.union [Zero E] (atlas : Atlas X N) (ck : IsCompact K) (cl : IsCompact L)
    (s : K ⊆ X) (dk : Dual m K) (dl : Dual m L) (di : Dual m (K ∩ L)) :
    Dual m (K ∪ L) := by
  intro j p e α c d
  obtain ⟨β,a,h,aw⟩ := (d.restrict subset_union_left).piece ck dk
  obtain ⟨γ,b,g,bw⟩ := (d.restrict subset_union_right).piece cl dl
  have ci := ck.inter_right cl.isClosed
  have si : K ∩ L ⊆ X := inter_subset_left.trans s
  have hi := h.delta_closed g
  have hr := h.delta_rel g
  cases p with
  | zero =>
    change j+1=N at e
    subst N
    have ge : Gone X (K ∩ L) (β-γ) := by
      refine m.detect_zero atlas si hi ?_
      filter_upwards [hr] with n z
      exact (Van.off z X).flip.plus (Van.bd ((h.inside n).sub (g.inside n)) _)
    apply h.patch ck cl d g ge
    filter_upwards [hr,ge.A_off ci m (j:=j+1) rfl] with n z m0
    apply atlas.high ci si (j+1) (by omega)
    refine ⟨(h.inside n).sub (g.inside n),?_⟩
    simpa only [sub_add_cancel] using z.add m0
  | succ p =>
    have q : j+1+1+p=N := by omega
    have w : Datum m (K ∩ L) q (β-γ) (fun n => a n-b n) := by
      refine ⟨hi,fun n => (h.inside n).sub (g.inside n),?_,hr⟩
      intro n
      rw [sub_sub_sub_comm,aw,bw,m.B_sub]
    obtain ⟨δ,gd,v⟩ := di q _ _ w
    have h' : Piece m K e α c (β - cob δ) (fun n => a n - m.A (j+2) q δ n) := by
      refine ⟨?_,fun n => (h.inside n).sub (m.A_in _ _ _),?_⟩
      · rw [cob_sub,cob_cob,sub_zero]
        exact h.near
      filter_upwards [h.rel] with n hn
      rw [m.A_sub,map_sub,m.A_bd]
      convert hn using 1
      abel
    apply h'.patch ck cl d g
    · rw [sub_right_comm]
      exact gd.swap
    filter_upwards [v] with n vn
    rw [sub_right_comm]
    exact vn.flip

end
end RouteEight.Duality

/-! ## DualBox -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

lemma Track.local_dual (m : Track X N) (ck : IsCompact K) (t : (K ∩ X).Nonempty)
    (f : Facts N X K)
    (prim : ∀ {q : ℕ} {α : Cochain (q+1) E}, Gone X K (cob α) →
      ∃ β, Gone X K (cob β-α)) : Dual m K := by
  intro j p e α c d
  obtain ⟨β,h⟩ := prim d.closed
  cases p with
  | succ p =>
    refine ⟨β,h,?_⟩
    exact (d.rel_residual ck h).mono fun n r => f.off j (by omega) _ r
  | zero =>
    change j+1=N at e
    subst N
    obtain ⟨x,hx,sx⟩ := t
    obtain ⟨i,g⟩ := eventually_atTop.mp
      ((d.rel_residual ck h).and (h.B_off ck m (j:=j+1) (by omega)))
    have rel := Rel.cycle (m.t i) (show boundary j (m.T i) = 0 from m.z i) K
    have nz : ¬ Van X K (m.T i) := fun v => m.live i x sx (v.at_point hx)
    obtain ⟨r,hr⟩ := f.rank j (m.T i) rel nz _ (g i le_rfl).1
    refine ⟨β-r • wt 0, d.step_solution ?_ (i:=i) ?_ ?_⟩
    · rwa [cob_sub,cob_const,sub_zero]
    · rw [m.A_sub]
      have eq : m.A (j+1) rfl (r • wt 0) i = r • m.T i := cap_const r _
      rw [eq,sub_right_comm]
      exact hr
    intro n hn
    rw [cob_sub,cob_const,sub_zero]
    exact (g n hn).2

theorem Track.box [Zero E] (m : Track X N) (w : Window X (Fin N → ℝ))
    (l r : Fin N → ℝ) : Dual m (w.box l r) := by
  by_cases b : l ≤ r
  · have t : w.g l ∈ w.box l r := ⟨l,left_mem_Icc.mpr b,rfl⟩
    refine m.local_dual (w.box_compact _ _) ⟨_,t,(w.hits _).1⟩ ?_ (box_primitive w b)
    simpa only [Fintype.card_fin] using w.box_facts b
  rw [Window.box,Icc_eq_empty b,image_empty]
  exact dual_empty _

end
end RouteEight.Duality

/-! ## DualCompact -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

variable [Zero E]

lemma Track.grow (m : Track X N) (atlas : Atlas X N) (h : IsCompact K)
    (P : Set E → Prop) (emp : P ∅)
    (step : ∀ D : Set E, IsOpen D → K ⊆ D →
      ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, IsCompact B ∧ B ⊆ D ∧ B ⊆ X ∧ Dual m B ∧
        ∀ T, IsCompact T → T ⊆ X → P T → Dual m (T ∩ B) ∧ P (T ∪ B)) :
    Dual m K := by
  apply dual_shrink m h
  intro D op kd
  let Q := fun T : Set E => IsCompact T ∧ T ⊆ D ∧ T ⊆ X ∧ Dual m T ∧ P T
  have f (x) (hx : x ∈ K) : ∃ B ∈ 𝓝[K] x, ∀ T, Q T → Q (T ∪ B) := by
    obtain ⟨B,n,cB,sB,bx,hB,v⟩ := step D op kd x hx
    refine ⟨B,n,?_⟩
    rintro T ⟨cT,sT,tx,hT,pT⟩
    obtain ⟨i,p⟩ := v T cT tx pT
    exact ⟨cT.union cB,union_subset sT sB,union_subset tx bx,
      Dual.union atlas cT cB tx hT hB i,p⟩
  obtain ⟨B,s,_,d,_,v,_⟩ :=
    compact_fold h Q ⟨isCompact_empty,empty_subset _,empty_subset _,dual_empty _,emp⟩ f
  exact ⟨B,s,d,v⟩

lemma Track.window (m : Track X N) (atlas : Atlas X N) (w : Window X (Fin N → ℝ))
    (h : IsCompact K) (s : K ⊆ w.dom) : Dual m K := by
  let P := fun T : Set E => ∀ a b, Dual m (T ∩ w.box a b)
  have emp : P ∅ := fun _ _ => by rw [empty_inter]; exact dual_empty _
  intro j p e α u v
  refine m.grow atlas h P emp ?_ e α u v
  intro D op kd x hx
  obtain ⟨a,b,_,nb,sb⟩ := w.basis (s hx) (op.mem_nhds (kd hx))
  refine ⟨_,nhdsWithin_mono x (s.trans inter_subset_left) nb,w.box_compact a b,sb,
    w.image_x _,m.box w a b,?_⟩
  intro T cT tx pT
  refine ⟨pT a b,?_⟩
  intro c d
  rw [union_inter_distrib_right,w.box_inter]
  refine Dual.union atlas (cT.inter_right (w.box_compact c d).isClosed) (w.box_compact _ _)
    (inter_subset_left.trans tx) (pT c d) (m.box w _ _) ?_
  rw [inter_assoc,w.box_inter]
  exact pT _ _

theorem Track.dual (m : Track X N) (atlas : Atlas X N) (ck : IsCompact K) (s : K ⊆ X) :
    Dual m K := by
  intro j p e α u v
  refine m.grow atlas ck (fun _ => True) trivial ?_ e α u v
  intro D o kd x hx
  obtain ⟨w,hw⟩ := atlas x (s hx)
  obtain ⟨a,b,_,nb,sb⟩ := w.basis hw (o.mem_nhds (kd hx))
  refine ⟨_,nhdsWithin_mono x s nb,w.box_compact a b,sb,w.image_x _,m.box w a b,?_⟩
  intro T cT _ _
  exact ⟨m.window atlas w (cT.inter_right (w.box_compact a b).isClosed)
    (inter_subset_right.trans (w.box_dom _ _)),trivial⟩

end
end RouteEight.Duality

/-! ## DualClose -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

def Cocycle (X : Set E) (α : Cochain p E) := ∀ b, On X b → α (boundary p b) = 0

variable {α β : Cochain p E} {z : Chain N E}

lemma Cocycle.zero (X : Set E) (p : ℕ) : Cocycle X (0 : Cochain p E) := fun _ _ => rfl

lemma Cocycle.mono (h : Cocycle X α) (s : K ⊆ X) : Cocycle K α :=
  fun _ hb => h _ (hb.mono s)

lemma Cocycle.sub (h : Cocycle X α) (k : Cocycle X β) : Cocycle X (α-β) :=
  fun b hb => by rw [LinearMap.sub_apply,h _ hb,k _ hb,sub_zero]

lemma Cocycle.silent (h : Cocycle X α) (K : Set E) : Gone X K (cob α) :=
  (Silent.near (fun _ hb => h _ (hb.mono inter_subset_left)) isOpen_univ).restrict (subset_univ _)

lemma Cocycle.bounds (h : Cocycle X α) {c : Chain p E} (f : Fills X c) : α c = 0 := by
  obtain ⟨b,hb,rfl⟩ := f
  exact h b hb

lemma Cocycle.equal (h : Cocycle X α) {c a : Chain p E} (f : Fills X (c-a)) :
    α c = α a := sub_eq_zero.mp ((map_sub _ _ _).symm.trans (h.bounds f))

lemma cap_kill (e : j+p=N) (h : ∀ c, On X c → α c = 0) (t : On X z) :
    cap j e α z = 0 := by
  have a : hit p j e α z = (0 : Chain N E →ₗ[ℚ] Chain j E) z := by
    apply on_eq
    intro s hs
    rw [hit_one,h _ (On.atom _ (fun _ => t s hs _)),zero_smul]
    rfl
  rw [cap,a,LinearMap.zero_apply,smul_zero]

lemma Cocycle.caps (h : Cocycle X α) (e : j+p=N) (hz : Fills X z) :
    Fills X (cap j e α z) := by
  obtain ⟨w,hw,rfl⟩ := hz
  rw [cap_move,cap_kill _ (X:=X) (α:=cob α) h hw,smul_zero,add_zero]
  exact Fills.bd ((cap_in_set _ _ hw).scale _)

lemma Cocycle.caps_sub (h : Cocycle X α) (e : j+p=N) {w : Chain N E} (hz : Fills X (z-w)) :
    Fills X (cap j e α z - cap j e α w) := by
  simpa only [cap,map_sub,smul_sub] using h.caps e hz

lemma Cocycle.cycle (h : Cocycle X α) (e : j+p=N) (t : On X z) (u : IsCycle z) :
    IsCycle (cap j e α z) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j _ = 0
    rw [cap_bd e α z u]
    exact cap_kill _ h t

lemma van_global (h : Van X X z) (a : On X z) : Fills X z := by
  obtain ⟨w,hw,v⟩ := h
  have e := (a.sub hw.bd).both v
  rw [inter_compl_self] at e
  exact ⟨w,hw,(sub_eq_zero.mp e.empty).symm⟩

lemma fill_difference {c u v : Chain p E} (b : Fills X (c-u)) (a : Fills X (u-v)) :
    Fills X (c-v) := by simpa only [sub_add_sub_cancel] using b.add a

lemma fill_reverse {c u : Chain p E} (b : Fills X (c-u)) : Fills X (u-c) := by
  simpa only [zero_sub,neg_sub] using (Fills.zero X).sub b

open SmallChainsProof.W863SupportClasses

lemma extend_near (h : Gone X X (cob α)) : ∃ β, Cocycle X β ∧ Gone X X (β-α) := by
  let O := fun U : neighborhoods X (cob α) => U.val
  let S := small p O
  let B := supportedChains (p+1) X
  let M := S.prod B
  let F := (LinearMap.fst ℚ (Chain p E) (Chain (p+1) E)) +
    (boundary p).comp (LinearMap.snd ℚ _ _)
  let L := α.comp (LinearMap.fst ℚ (Chain p E) (Chain (p+1) E))
  have kernel (x) (hx : x ∈ M) (e : F x = 0) : L x = 0 := by
    change x.1 + boundary p x.2 = 0 at e
    have f : Fills X x.1 :=
      ⟨-x.2,((On.mem _ _).mp hx.2).neg,by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left e).symm⟩
    exact small_fill_zero (O:=O) (K:=X) Subset.rfl (fun U => U.property.1) (quiet_cover h)
      (fun U => U.property.2) hx.1 f
  obtain ⟨β,t⟩ := factor_on M F L kernel
  refine ⟨β,?_,?_⟩
  · intro b hb
    have e := t (0,b) ⟨S.zero_mem,(On.mem _ _).mpr hb⟩
    change α 0 = β (0 + boundary p b) at e
    rw [map_zero,zero_add] at e
    exact e.symm
  intro x hx
  obtain ⟨U,ou,ux,q⟩ := silent_nbhd (h hx)
  refine Silent.at_pt ?_ ou ux
  intro c hc
  have sc : c ∈ S := (mem_small _ _).mpr fun _ hs => ⟨⟨U,ou,q⟩,fun y => (hc.support hs y).2⟩
  have a := t (c,0) ⟨sc,B.zero_mem⟩
  change α c = β (c + boundary p 0) at a
  rw [map_zero,add_zero] at a
  rw [LinearMap.sub_apply,a,sub_self]

end
end RouteEight.Duality

/-! ## DualGlobal -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

lemma Track.equivalent (m : Track X N) (n : ℕ) : Fills X (m.T 0 - m.T n) := by
  induction n with
  | zero => rw [sub_self]; exact Fills.zero _
  | succ n ih => exact fill_difference ih ⟨_,m.W_in n,m.W_bd n⟩

lemma from_cycle [Zero E] (atlas : Atlas X (N+1)) (cx : IsCompact X) (pc : IsPreconnected X)
    {t : Chain (N+1) E} (h : On X t) (z : IsCycle t) (f : ¬ Fills X t) :
    ∃ m : Track X (N+1), m.T 0 = t := by
  let T := fun n => (subdivision (N+1))^[n] t
  have ht (n) : On X (T n) := iterate_inside n t h
  have zt (n) : IsCycle (T n) := iterate_cycle n t z
  have ft (n) : ¬ Fills X (T n) := fun y =>
    f (Fills.plus (iterate_filling n t h z) y)
  refine ⟨⟨T,ht,zt,?_,?_,?_⟩,rfl⟩
  · exact fun n => atlas.nonzero cx pc (ht n) (zt n) (ft n)
  · exact fun _ pos => eventually_atTop.mpr (eventually_diameter _ pos)
  intro n
  exact (Function.iterate_succ_apply' _ _ _).symm

lemma pointwise_zero {α : Cochain p E} {a : Chain p E}
    (h : Gone X X α) (oa : On X a) :
    ∀ᶠ n in atTop, α ((subdivision p)^[n] a) = 0 := by
  let O := fun U : neighborhoods X α => U.val
  obtain ⟨i,u⟩ := eventually_subordinate a O (fun U => U.property.1)
    (fun _ hs y => mem_iUnion.mp (quiet_cover h (oa.support hs y)))
  exact eventually_atTop.mpr ⟨i,fun n hn =>
    zero_small (O:=O) (fun U => U.property.2) (iterate_inside n a oa) (u n hn)⟩

lemma Track.surject [Zero E] (m : Track X N) (atlas : Atlas X N) (cx : IsCompact X)
    (e : j+1+p=N) {c : Chain (j+1) E} (hc : On X c) (zc : IsCycle c) :
    ∃ α : Cochain p E, Cocycle X α ∧ Fills X (cap (j+1) e α (m.T 0) - c) := by
  have z (i : ℕ) : m.B (j+1) (p:=p+1) (by omega) 0 i = 0 := by
    rw [Track.B,cap_kill _ (X:=X) (fun _ _ => rfl) (m.W_in i),smul_zero]
  have d : Datum m X e 0 (fun _ => c) := by
    refine ⟨(Cocycle.zero _ _).silent _,fun _ => hc,?_,?_⟩
    · intro n
      rw [sub_self,z]
    apply Eventually.of_forall
    intro n
    rw [show boundary j c = 0 from zc,Track.A,
      cap_kill _ (X:=X) (fun _ _ => rfl) (m.t n),sub_zero]
    exact On.zero _
  obtain ⟨β,s,v⟩ := m.dual atlas cx Subset.rfl e _ _ d
  rw [sub_zero] at s
  obtain ⟨α,cl,g⟩ := extend_near s
  obtain ⟨n,vn,w⟩ := (v.and (g.A_off cx m e)).exists
  rw [m.A_sub] at w
  have u := (Van.off w X).join vn
  exact ⟨α,cl,fill_difference (cl.caps_sub e (m.equivalent n))
    (van_global u ((m.A_in e α n).sub hc))⟩

lemma Track.inject_positive [Zero E] (m : Track X N) (atlas : Atlas X N)
    (cx : IsCompact X) (e : j+(p+1)=N)
    {α : Cochain (p+1) E} (h : Cocycle X α)
    (f : Fills X (cap j e α (m.T 0))) {a : Chain (p+1) E} (ha : On X a) (za : IsCycle a) :
    α a = 0 := by
  obtain ⟨w,hw,u⟩ := f
  obtain ⟨c,v,ic,wc⟩ := m.accumulate (by omega) α hw 0
  have r (n : ℕ) : boundary j (c n) = m.A j e α n := by
    induction n with
    | zero => rw [v]; exact u
    | succ n ih =>
      have g := m.A_move e α n
      have t : m.B j (by omega) (cob α) n = 0 := by
        rw [Track.B,cap_kill _ (X:=X) (α:=cob α) h (m.W_in n),smul_zero]
      rw [t,add_zero,← wc n,map_sub,ih] at g
      exact (sub_right_inj.mp g).symm
  have d : Datum m X (show j+1+p=N by omega) α c := by
    refine ⟨h.silent _,ic,wc,Eventually.of_forall fun n => ?_⟩
    rw [r,sub_self]
    exact On.zero _
  obtain ⟨β,u,_⟩ := m.dual atlas cx Subset.rfl _ _ _ d
  obtain ⟨n,hn⟩ := (pointwise_zero u ha).exists
  obtain ⟨_,s,v⟩ := iterate_representative n a ha za
  rw [h.equal v]
  rw [LinearMap.sub_apply,cob,LinearMap.comp_apply,show boundary p _ = 0 from s,map_zero,
    zero_sub,neg_eq_zero] at hn
  exact hn

end
end RouteEight.Duality

/-! ## DualBase -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

lemma Track.inject_zero [Zero E] (m : Track X N) (atlas : Atlas X N)
    {α : Cochain 0 E} (h : Cocycle X α)
    (f : Fills X (cap N rfl α (m.T 0))) {a : Chain 0 E} (ha : On X a) :
    α a = 0 := by
  have g : Gone X X α := by
    refine m.detect_zero atlas Subset.rfl (h.silent _) (Eventually.of_forall fun n => ?_)
    have v := (fill_reverse (h.caps_sub (j:=N) rfl (m.equivalent n))).plus f
    obtain ⟨w,hw,e⟩ := v
    exact ⟨w,hw,by rw [e,Track.A,sub_self]; exact On.zero _⟩
  obtain ⟨n,q⟩ := (pointwise_zero g ha).exists
  have t := iterate_filling n a ha (show IsCycle a from trivial)
  exact (h.equal t).trans q

lemma Track.inject [Zero E] (m : Track X N) (atlas : Atlas X N) (cx : IsCompact X)
    (e : j+p=N) {α : Cochain p E} (h : Cocycle X α)
    (f : Fills X (cap j e α (m.T 0))) {a : Chain p E} (ha : On X a) (za : IsCycle a) :
    α a = 0 := by
  cases p with
  | zero =>
    change j=N at e
    subst j
    exact m.inject_zero atlas h f ha
  | succ p => exact m.inject_positive atlas cx e h f ha za

lemma track_for {n d : ℕ} {S : Set (HSpace n)} (sm : SmoothProj n d S) (pos : 0 < d)
    {t : Chain N (HSpace n)} (e : N=2*d) (h : On S t) (z : IsCycle t) (f : ¬ Fills S t) :
    Atlas S N ∧ ∃ m : Track S N, m.T 0 = t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [show 2*(k+1)=2*k+2 by omega] at e
  subst N
  have a := complex_atlas sm
  exact ⟨a,from_cycle a (projective_compact sm.1) sm.2.1.isPreconnected h z f⟩

theorem cap_duality {n d : ℕ} {S : Set (HSpace n)} (sm : SmoothProj n d S) (pos : 0 < d)
    {t : Chain N (HSpace n)} (e : N=2*d) (h : On S t) (z : IsCycle t) (f : ¬ Fills S t)
    (q : j+1+p=N) :
    (∀ c, On S c → IsCycle c →
       ∃ α : Cochain p (HSpace n), Cocycle S α ∧ Fills S (cap (j+1) q α t-c)) ∧
    (∀ α : Cochain p (HSpace n), Cocycle S α → Fills S (cap (j+1) q α t) →
      ∀ a, On S a → IsCycle a → α a = 0) := by
  obtain ⟨a,m,rfl⟩ := track_for sm pos e h z f
  exact ⟨fun _ hc zc => m.surject a (projective_compact sm.1) q hc zc,
    fun _ h f _ hb zb => m.inject a (projective_compact sm.1) q h f hb zb⟩

end
end RouteEight.Duality

/-! ## DualSupport -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

open SmallChainsProof.W863SupportClasses

lemma exact_from_cycles (α : Cochain (p+1) E)
    (h : ∀ a, On X a → IsCycle a → α a = 0) :
    ∃ β : Cochain p E, ∀ a, On X a → α a = cob β a := by
  obtain ⟨β,u⟩ := factor_on (supportedChains (p+1) X) (boundary p) α
    (fun a ha za => h a ((On.mem _ _).mp ha) za)
  exact ⟨β,fun a ha => u a ((On.mem _ _).mpr ha)⟩

lemma cob_closed (α : Cochain p E) (X : Set E) : Cocycle X (cob α) := by
  intro b _
  rw [cob,LinearMap.comp_apply,bd_bd,map_zero]

lemma Track.local_support (m : Track X N) (cx : IsCompact X)
    (e : j+(p+1)=N) (hK : IsClosed K) (hD : IsOpen D) (kd : K ⊆ D)
    {α : Cochain (p+1) E} (cl : Cocycle X α)
    (h : ∀ a, On (X \ K) a → IsCycle a → α a = 0) :
    ∃ a, On (X ∩ D) a ∧ IsCycle a ∧ Fills X (m.A j e α 0 - a) := by
  obtain ⟨β,u⟩ := exact_from_cycles α h
  let γ := α - cob β
  have clg : Cocycle X γ := cl.sub (cob_closed β X)
  have s : Silent X Kᶜ γ := by
    intro a ha
    exact sub_eq_zero.mpr (u a ha)
  have y : X ∩ Dᶜ ⊆ Kᶜ := fun _ h hk => h.2 (kd hk)
  have g := (s.near hK.isOpen_compl).restrict y
  obtain ⟨n,b⟩ := (g.A_off (cx.inter_right hD.isClosed_compl) m e).exists
  have on := m.A_in e γ n
  refine ⟨_,on.both ((on.both b).mono fun _ hx => by
    by_contra h'
    exact hx.2 ⟨hx.1,h'⟩),clg.cycle e (m.t n) (m.z n),
    fill_difference ?_ (clg.caps_sub e (m.equivalent n))⟩
  unfold γ
  rw [Track.A,cap_sub,sub_sub_cancel]
  exact ⟨_,m.A_in (j:=j+1) (by omega) β 0,m.A_bd _ _ _⟩

open RouteEight.Bertini


end
end RouteEight.Duality

/-! ## DualTop -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

open SmallChainsProof.W863SupportClasses
lemma separate {c : Chain j E} (h : ∀ α : Cochain j E, Cocycle X α → α c = 0) :
    Fills X c := by
  let B := (supportedChains (j+1) X).map (boundary j)
  have m : c ∈ B := by
    by_contra hc
    obtain ⟨α,q,u⟩ := Submodule.exists_le_ker_of_notMem hc
    exact q (h α fun b hb => u ⟨b,(On.mem _ _).mpr hb,rfl⟩)
  obtain ⟨b,hb,e⟩ := m
  exact ⟨b,(On.mem _ _).mp hb,e⟩


open RouteEight.Bertini

structure Fundamental {n N : ℕ} (S : Set (HSpace n)) (w : Chain N (HSpace n))
    (d : ℕ) : Prop where
  sm : SmoothProj n d S
  pos : 0 < d
  deg : N = 2*d
  on : On S w
  cyc : IsCycle w
  live : ¬ Fills S w

variable {n d k : ℕ} {S Z : Set (HSpace n)} {w : Chain N (HSpace n)}

lemma has_top (sm : SmoothProj n d S) (pos : 0 < d) (deg : N=2*d) :
    ∃ w : Chain N (HSpace n), Fundamental S w d := by
  obtain ⟨w,h,_,z,f⟩ := smooth_fundamental sm pos deg
  exact ⟨w,sm,pos,deg,h,z,f⟩


lemma Fundamental.dual (hw : Fundamental S w d) (e : j+p=N) (pos : 0 < j)
    {c : Chain j (HSpace n)} (hc : On S c) (zc : IsCycle c) :
    ∃ α : Cochain p (HSpace n), Cocycle S α ∧ Fills S (cap j e α w-c) := by
  cases j with
  | zero => omega
  | succ j => exact (cap_duality hw.sm hw.pos hw.deg hw.on hw.cyc hw.live e).1 c hc zc


end
end RouteEight.Duality


section
noncomputable section
namespace HodgeMove
open OMA.S_wp_hodge_conjecture Set WordPrism
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
def act (j : ℕ) (f : C(E,F)) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => f.comp s)

lemma act_one {j : ℕ} (f : C(E,F)) (s : Simplex j E) :
    act j f (Finsupp.single s 1) = Finsupp.single (f.comp s) 1 := Finsupp.mapDomain_single

lemma act_in {j : ℕ} {X : Set E} {Y : Set F} (f : C(E,F)) (hf : MapsTo f X Y)
    (c : Chain j E) (hc : ChainIn X c) : ChainIn Y (act j f c) := by
  refine carry (act j f) c (fun s : Simplex j F => ∀ x, s x ∈ Y) ?_
  intro s hs b hb
  rw [act_one] at hb
  have e : f.comp s = b := by
    by_contra h
    exact hb (Finsupp.single_eq_of_ne (Ne.symm h))
  subst b
  exact fun x => hf (hc s hs x)

lemma act_boundary (f : C(E,F)) (j : ℕ) (b : Chain (j+1) E) :
    act j f (edge j b) = edge j (act (j+1) f b) := by
  refine agree ((act j f).comp (edge j)) ((edge j).comp (act (j+1) f)) b ?_
  intro s _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, act_one, edge_unit, edge_unit, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, act_one]
  rfl

lemma act_cycle {j : ℕ} (f : C(E,F)) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (act j f c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change edge j c = 0 at hc
    change edge j _ = 0
    rw [← act_boundary, hc, map_zero]

def time (r : BarySimplex 1) : unitInterval :=
  ⟨r.val 1,r.property.1 _,_root_.stdSimplex.le_one _ _⟩

def path (H : C(unitInterval × E,F)) (n : ℕ) (s : Simplex n E) : Block n F :=
  H.comp ⟨fun p => (time p.2, s p.1), ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _ |>.prodMk (s.continuous.comp continuous_fst)⟩

lemma first (H : C(unitInterval × E,F)) (n : ℕ) (s : Simplex n E) :
    slice (path H n s) 0 = (H.curry 0).comp s := by
  have e : time (_root_.stdSimplex.vertex 0) = 0 := by ext; simp [time]
  ext x
  change H (time (_root_.stdSimplex.vertex 0),s x) = H (0,s x)
  rw [e]
lemma last (H : C(unitInterval × E,F)) (n : ℕ) (s : Simplex n E) :
    slice (path H n s) 1 = (H.curry 1).comp s := by
  have e : time (_root_.stdSimplex.vertex 1) = 1 := by ext; simp [time]
  ext x
  change H (time (_root_.stdSimplex.vertex 1),s x) = H (1,s x)
  rw [e]

def drag (H : C(unitInterval × E,F)) (n : ℕ) : Chain n E →ₗ[ℚ] Chain (n+1) F :=
  Finsupp.linearCombination ℚ (fun s => prism (path H n s))
lemma drag_one (H : C(unitInterval × E,F)) {n : ℕ} (s : Simplex n E) :
    drag H n (Finsupp.single s 1) = prism (path H n s) := by
  rw [drag,Finsupp.linearCombination_single,one_smul]

lemma drag_edge (H : C(unitInterval × E,F)) {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    edge j (drag H j c) = act j (H.curry 0) c - act j (H.curry 1) c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (drag H 0)) (act 0 (H.curry 0) - act 0 (H.curry 1)) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,drag_one,act_one,act_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      first,last]
  | succ j =>
    have h : edge (j+1) (drag H (j+1) c) =
        (act (j+1) (H.curry 0) c - act (j+1) (H.curry 1) c) - drag H j (edge j c) := by
      refine agree ((edge (j+1)).comp (drag H (j+1)))
        ((act (j+1) (H.curry 0) - act (j+1) (H.curry 1)) - (drag H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        LinearMap.comp_apply,drag_one,act_one,act_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,first,
        last,boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,drag_one]
      exact congrArg (fun z : Chain (j+1) F => (-1:ℤ)^i.val • z)
        (prism_face (path H (j+1) s) (path H j (simplexFace s i)) i (fun _ _ => rfl))
    change edge j c = 0 at hc
    rw [h,hc,map_zero (drag H j),sub_zero]

theorem transport {j : ℕ} {X : Set E} {Y : Set F} (H : C(unitInterval × E,F))
    (hH : ∀ t, MapsTo (fun x => H (t,x)) X Y) (q : Module.Dual ℚ (Chain j F))
    (hq : ∀ b, ChainIn Y b → q (edge j b) = 0) (c : Chain j E) (hc : ChainIn X c)
    (zc : IsCycle c) : q (act j (H.curry 0) c) = q (act j (H.curry 1) c) := by
  have hd : ChainIn Y (drag H j c) := by
    refine carry (drag H j) c (fun s : Simplex (j+1) F => ∀ x, s x ∈ Y) ?_
    intro s hs
    rw [drag_one]
    exact prism_inside (fun p => hH (time p.2) (hc s hs p.1))
  rw [← sub_eq_zero, ← map_sub, ← drag_edge H c zc]
  exact hq _ hd
end HodgeMove
end

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363294
open OMA.S_wp_hodge_conjecture Set Filter Topology
noncomputable section
-- Projector lemmas adapted from @longvvy, OMA #363294.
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
end
noncomputable section
open OMA.S_wp_hodge_conjecture Set Matrix Module
namespace PosForm
abbrev V (n q : ℕ) := HChartSpace (n+1) →L[ℂ] HChartSpace q
abbrev Param (n t q : ℕ) := HChartSpace (n+1) →L[ℂ] HChartSpace t →L[ℂ] HChartSpace q
abbrev Pol (n p q : ℕ) := Fin p → Fin q → MvPolynomial (Fin (n+1)) ℂ
variable {n p q t r l : ℕ}
def space (n q r : ℕ) : Set (V n q → ℝ) :=
  {Q | ∃ (p : ℕ) (B : V n q →ₗ[ℂ] HChartSpace p) (a : ℝ),
    0 < a ∧ finrank ℂ B.range = r ∧ ∀ v, Q v = a * ∑ i, ‖B v i‖ ^ 2}

def regular (S : Param n t q) : Set (V n q → ℝ) :=
  {Q | ∀ w, w ≠ 0 → Q (S.flip w) ≠ 0}

def A (M : Pol n p q) (z : HChartSpace (n+1)) := Matrix.of fun i j => MvPolynomial.eval z (M i j)
def col (x : HSpace n) (j : Fin (n+1)) : HChartSpace (n+1) := fun i => x (i,j)

def form (M : Pol n p q) (x : HSpace n) (v : V n q) : ℝ :=
  ∑ j, ∑ i, ‖(A M (col x j) *ᵥ v (col x j)) i‖ ^ 2

lemma jointly (M : Pol n p q) :
    Continuous (fun a : HSpace n × V n q => form M a.1 a.2) := by
  have ca : Continuous (A M) := continuous_matrix fun i j => MvPolynomial.continuous_eval _
  have cc (j) : Continuous (fun a : HSpace n × V n q => col a.1 j) := by unfold col; fun_prop
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    ((continuous_apply i |>.comp ((ca.comp (cc j)).matrix_mulVec
      (continuous_snd.clm_apply (cc j)))).norm).pow 2

def classify (M : Pol n p q) : C(HSpace n,V n q → ℝ) :=
  ⟨form M, continuous_pi fun v => (jointly M).comp (f := fun x : HSpace n => (x,v)) (continuous_id.prodMk continuous_const)⟩

lemma form_lift (M : Pol n p q) (hm : ∀ i j, (M i j).IsHomogeneous (l+1))
    {z : HChartSpace (n+1)} (hz : z ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : V n q,
      form M (projPt z) v = a * ∑ i, ‖(A M z *ᵥ v z) i‖ ^ 2 := by
  let b := fun j => star (z j) / (∑ i, z i * star (z i))
  have e (j) : col (projPt z) j = b j • z := by
    ext i
    simp only [col,projPt,b,Pi.smul_apply,smul_eq_mul]
    ring
  have h (j) : A M (b j • z) = b j ^ (l+1) • A M z := by
    ext a c
    exact eval_smul (hm a c) _ _
  refine ⟨∑ j, ‖b j ^ (l+1) * b j‖ ^ 2,?_,?_⟩
  · obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp hz
    have hb : b j ≠ 0 := div_ne_zero (star_ne_zero.mpr hj) (projPt_denom_ne_zero hz)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ j,
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ hb) hb))⟩
  intro v
  unfold form
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,e,h,map_smul,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,norm_smul,mul_pow]

lemma classify_space (M : Pol n p q) (hm : ∀ i j, (M i j).IsHomogeneous (l+1))
    {z : HChartSpace (n+1)} (hz : z ≠ 0) (hr : (A M z).rank = r) :
    classify M (projPt z) ∈ space n q r := by
  let L : V n q →ₗ[ℂ] HChartSpace q :=
    { toFun := fun v => v z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Surjective L := by
    obtain ⟨f,_,hf⟩ := exists_dual_vector ℂ z (norm_ne_zero_iff.mpr hz)
    intro v
    refine ⟨f.smulRight (((‖z‖ : ℝ) : ℂ)⁻¹ • v),?_⟩
    change f z • _ = v
    rw [hf]; exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)) v
  obtain ⟨a,ha,he⟩ := form_lift M hm hz
  refine ⟨p,(A M z).mulVecLin.comp L,a,ha,?_,he⟩
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hL)]
  exact hr

lemma precomp {Q : V n q → ℝ} (h : Q ∈ space n q r) {g : V n q →L[ℂ] V n q}
    (hg : Function.Surjective g) : Q ∘ g ∈ space n q r := by
  obtain ⟨p,B,a,ha,hB,he⟩ := h
  refine ⟨p,B.comp g.toLinearMap,a,ha,?_,fun v => he (g v)⟩
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hg)]
  exact hB
end PosForm
end
-- CapFaces
section
/-!
Alexander–Whitney face bookkeeping with exact order-preserving vertex
maps. The only structure required of the simplices is functoriality of
restriction. This will be instantiated with the official barycentric maps.
-/
namespace SmallCap
variable {S : ℕ → Type}
structure Faces (S : ℕ → Type) where
  cut : ∀ {a b}, (Fin (a+1) → Fin (b+1)) → S b → S a
  comp : ∀ {a b c} (f : Fin (a+1) → Fin (b+1)) (g : Fin (b+1) → Fin (c+1)) (s : S c),
    cut f (cut g s) = cut (g ∘ f) s

variable {p n m : ℕ}

theorem leftStep (h : m = p+n) : m+1 = p+1+n := by omega
theorem rightStep (h : m = p+n) : m+1 = p+(n+1) := by omega

def firstMap (h : m = p+n) (i : Fin (p+1)) : Fin (m+1) := ⟨i.val,by omega⟩
def lastMap (h : m = p+n) (j : Fin (n+1)) : Fin (m+1) := ⟨p+j.val,by omega⟩
def leftIndex (h : m = p+n) (i : Fin (p+1)) : Fin (m+2) := ⟨i.val,by omega⟩
def rightIndex (h : m = p+n) (j : Fin (n+1)) : Fin (m+2) := ⟨p+1+j.val,by omega⟩

lemma split_sum {B : Type} [AddCommMonoid B] (h : m = p+n) (f : Fin (m+2) → B) :
    ∑ j, f j = (∑ i : Fin (p+1), f (leftIndex h i)) +
      ∑ j : Fin (n+1), f (rightIndex h j) := by
  let e := finCongr (show m+2 = p+1+(n+1) by omega)
  have he : (∑ j, f j) = ∑ j, f (e.symm j) :=
    Fintype.sum_equiv e f (fun j => f (e.symm j)) (fun j => by simp)
  rw [he,Fin.sum_univ_add]
  rfl

namespace Faces
variable (D : Faces S)

def face (s : S (m+1)) (i : Fin (m+2)) : S m := D.cut i.succAbove s
def front (h : m = p+n) (s : S m) : S p := D.cut (firstMap h) s
def back (h : m = p+n) (s : S m) : S n := D.cut (lastMap h) s

lemma left_front (h : m = p+n) (s : S (m+1)) (i : Fin (p+1)) :
    D.front h (D.face s (leftIndex h i)) = D.face (D.front (leftStep h) s) i.castSucc := by
  simp only [front,face,D.comp]
  apply congrArg (fun f => D.cut f s)
  funext j
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,firstMap,leftIndex]
  split <;> rfl

lemma left_back (h : m = p+n) (s : S (m+1)) (i : Fin (p+1)) :
    D.back h (D.face s (leftIndex h i)) = D.back (leftStep h) s := by
  simp only [back,face,D.comp]
  apply congrArg (fun f => D.cut f s)
  funext j
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,lastMap,leftIndex]
  split
  · omega
  · simp only [Fin.val_succ]
    omega

lemma right_front (h : m = p+n) (s : S (m+1)) (j : Fin (n+1)) :
    D.front h (D.face s (rightIndex h j)) = D.front (rightStep h) s := by
  simp only [front,face,D.comp]
  apply congrArg (fun f => D.cut f s)
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,firstMap,rightIndex]
  split
  · rfl
  · omega

lemma right_back (h : m = p+n) (s : S (m+1)) (j : Fin (n+1)) :
    D.back h (D.face s (rightIndex h j)) = D.face (D.back (rightStep h) s) j.succ := by
  simp only [back,face,D.comp]
  apply congrArg (fun f => D.cut f s)
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_succ,
    lastMap,rightIndex]
  split <;> split <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

lemma final_front (h : m = p+n) (s : S (m+1)) :
    D.face (D.front (leftStep h) s) (Fin.last (p+1)) = D.front (rightStep h) s := by
  simp only [front,face,D.comp,Fin.succAbove_last]
  rfl

lemma initial_back (h : m = p+n) (s : S (m+1)) :
    D.face (D.back (rightStep h) s) 0 = D.back (leftStep h) s := by
  simp only [back,face,D.comp,Fin.succAbove_zero]
  apply congrArg (fun f => D.cut f s)
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,lastMap,Fin.val_succ]
  omega

end Faces
end SmallCap
end

-- CapBoundary
section
/-!
The chain-level Alexander–Whitney formula, for arbitrary cochain and
output degrees. The boundary uses exactly the unnormalized face sum.
-/
noncomputable section
namespace SmallCap
variable {S : ℕ → Type}
abbrev Ch (S : ℕ → Type) (q : ℕ) := S q →₀ ℚ
def atom {A : Type} (s : A) : A →₀ ℚ := Finsupp.single s 1

namespace Faces
variable (D : Faces S) {m n p : ℕ}

def bd (m : ℕ) : Ch S (m+1) →ₗ[ℚ] Ch S m :=
  Finsupp.linearCombination ℚ (fun s => ∑ i, Finsupp.single (D.face s i) ((-1 : ℚ) ^ i.val))

def cob (φ : S p → ℚ) (s : S (p+1)) : ℚ :=
  ∑ i, (-1 : ℚ) ^ i.val * φ (D.face s i)

def cap (h : m = p+n) (φ : S p → ℚ) : Ch S m →ₗ[ℚ] Ch S n :=
  Finsupp.linearCombination ℚ (fun s => φ (D.front h s) • atom (D.back h s))

lemma bd_atom (s : S (m+1)) :
    D.bd m (atom s) = ∑ i, (-1 : ℚ)^i.val • atom (D.face s i) := by
  simp [bd,atom,Finsupp.smul_single]

lemma cap_atom (h : m = p+n) (φ : S p → ℚ) (s : S m) :
    D.cap h φ (atom s) = φ (D.front h s) • atom (D.back h s) := by
  simp [cap,atom]

lemma cap_left (h : m = p+n) (φ : S p → ℚ) (s : S (m+1)) :
    (∑ i, (-1 : ℚ)^(leftIndex h i).val • D.cap h φ (atom (D.face s (leftIndex h i)))) =
    (∑ i : Fin (p+1), (-1 : ℚ)^i.val * φ (D.face (D.front (leftStep h) s) i.castSucc)) •
      atom (D.back (leftStep h) s) := by
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.cap_atom,D.left_front,D.left_back,smul_smul]
  rfl

lemma cap_right (h : m = p+n) (φ : S p → ℚ) (s : S (m+1)) :
    (∑ j, (-1 : ℚ)^(rightIndex h j).val • D.cap h φ (atom (D.face s (rightIndex h j)))) =
    (-1 : ℚ)^p • φ (D.front (rightStep h) s) •
      (∑ j : Fin (n+1), (-1 : ℚ)^j.succ.val • atom (D.face (D.back (rightStep h) s) j.succ)) := by
  rw [Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [D.cap_atom,D.right_front,D.right_back,smul_smul,smul_smul,smul_smul]
  rw [show (rightIndex h j).val = p + j.succ.val from by simp only [rightIndex,Fin.val_succ]; omega,
    pow_add,mul_assoc,mul_comm ((-1 : ℚ)^j.succ.val),mul_assoc]

lemma cap_bd_atom (h : m = p+n) (φ : S p → ℚ) (s : S (m+1)) :
    D.cap h φ (D.bd m (atom s)) =
      D.cap (leftStep h) (D.cob φ) (atom s) +
      (-1 : ℚ)^p • D.bd n (D.cap (rightStep h) φ (atom s)) := by
  rw [D.bd_atom,map_sum]
  simp only [map_smul]
  rw [split_sum h,D.cap_left,D.cap_right,D.cap_atom,D.cap_atom,map_smul,D.bd_atom]
  unfold cob
  rw [Fin.sum_univ_castSucc (n := p+1),D.final_front h,Fin.sum_univ_succ (n := n+1),
    D.initial_back h]
  simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,pow_zero,one_smul,pow_succ,
    mul_neg_one,neg_mul,add_smul,smul_add,smul_smul,neg_smul]
  abel

theorem cap_bd (h : m = p+n) (φ : S p → ℚ) (c : Ch S (m+1)) :
    D.cap h φ (D.bd m c) =
      D.cap (leftStep h) (D.cob φ) c +
      (-1 : ℚ)^p • D.bd n (D.cap (rightStep h) φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,hx,hy,smul_add]
    abel
  | single s q =>
    have eq : Finsupp.single s q = q • atom s := by simp [atom,Finsupp.smul_single]
    rw [eq]
    simp only [map_smul,D.cap_bd_atom h φ s,smul_add]
    rw [smul_comm q ((-1 : ℚ)^p)]

end Faces
end SmallCap
end
end

-- CapCarried
section
/-! Only rear faces of simplices with nonzero front evaluation contribute. -/
noncomputable section
namespace SmallCap.Faces
variable {S : ℕ → Type} (D : Faces S) {m p n : ℕ}

lemma cap_supported (h : m = p+n) (φ : S p → ℚ) (a : Ch S m) (P : S n → Prop)
    (good : ∀ s, a s ≠ 0 → φ (D.front h s) ≠ 0 → P (D.back h s)) :
    ∀ t, D.cap h φ a t ≠ 0 → P t := by
  intro t ht
  by_contra bad
  apply ht
  rw [cap,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  by_cases ez : φ (D.front h s) = 0
  · simp [ez]
  have neq : t ≠ D.back h s := by
    intro e
    exact bad (e.symm ▸ good s (Finsupp.mem_support_iff.mp hs) ez)
  simp [atom,Finsupp.single_eq_of_ne neq]

lemma cap_zero (h : m = p+n) (φ : S p → ℚ) (a : Ch S m)
    (zero : ∀ s, a s ≠ 0 → φ (D.front h s) = 0) : D.cap h φ a = 0 := by
  ext t
  exact not_ne_iff.mp (D.cap_supported h φ a (fun _ => False)
    (fun s hs nz => nz (zero s hs)) t)

lemma cap_sub (h : m = p+n) (φ ψ : S p → ℚ) (a : Ch S m) :
    D.cap h (φ-ψ) a = D.cap h φ a - D.cap h ψ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add,ha,hb]
    abel
  | single s q =>
    have eq : Finsupp.single s q = q • atom s := by simp [atom,Finsupp.smul_single]
    simp only [eq,map_smul,D.cap_atom,Pi.sub_apply,sub_smul,smul_sub]

end SmallCap.Faces
end
end

-- CapOn
section
/-!
No change to the official simplex, chain, face or boundary. The vertex
restrictions act by the same map of the standard simplex.
-/
noncomputable section
namespace SmallCap
open OMA.S_wp_hodge_conjecture
variable {E : Type} [TopologicalSpace E] {p m n : ℕ}

def bary (E : Type) [TopologicalSpace E] : Faces (fun j => Simplex j E) where
  cut f s := s.comp ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩
  comp := by
    intro a b c f g s
    ext t
    exact congrArg s (_root_.stdSimplex.map_comp_apply f g t)

lemma bary_bd (c : Chain (n+1) E) : (bary E).bd n c = boundary n c := rfl
lemma carried {C : Set E} (h : m = p+n) (φ : Simplex p E → ℚ)
    (c : Chain m E) (hc : ChainIn C c) : ChainIn C ((bary E).cap h φ c) := by
  apply (bary E).cap_supported h φ c (fun s => ∀ t, s t ∈ C)
  intro s hs _ t
  exact hc s hs (_root_.stdSimplex.map (lastMap h) t)
end SmallCap
end
end
noncomputable section
open OMA.S_wp_hodge_conjecture SmallCap Module HodgeMove Submodule
namespace LinkCap
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {p j m : ℕ}

def frontCap (e : m = p+j) (L : Dual ℚ (Chain p E)) : Chain m E →ₗ[ℚ] Chain j E :=
  (bary E).cap e (fun s => L (atom s))

def backCap (e : m = p+j) (α : Dual ℚ (Chain j E)) : Chain m E →ₗ[ℚ] Chain p E :=
  Finsupp.linearCombination ℚ (fun s =>
    α (atom ((bary E).back e s)) • atom ((bary E).front e s))

theorem adjoint (e : m = p+j) (α : Dual ℚ (Chain j E)) (L : Dual ℚ (Chain p E))
    (w : Chain m E) : L (backCap e α w) = α (frontCap e L w) := by
  refine WordPrism.agree (L.comp (backCap e α)) (α.comp (frontCap e L)) w ?_
  intro s _
  simp only [LinearMap.comp_apply,backCap,frontCap,Faces.cap,Finsupp.linearCombination_single,
    one_smul,map_smul,smul_eq_mul, mul_comm]

lemma backIn {X : Set E} (e : m = p+j) (α : Dual ℚ (Chain j E))
    (w : Chain m E) (hw : ChainIn X w) : ChainIn X (backCap e α w) := by
  refine WordPrism.carry (backCap e α) w (fun s => ∀ t, s t ∈ X) ?_
  intro s hs
  rw [backCap,Finsupp.linearCombination_single,one_smul,atom,atom,Finsupp.smul_single]
  exact WordPrism.on_single _ _ (fun t => hw s hs (stdSimplex.map (firstMap e) t)) _

theorem backCycle {X : Set E} (e : m = p+j) (α : Dual ℚ (Chain j E))
    (ha : ∀ b, ChainIn X b → α (boundary j b) = 0)
    (w : Chain m E) (hw : ChainIn X w) (zw : IsCycle w) : IsCycle (backCap e α w) := by
  cases p with
  | zero => trivial
  | succ p =>
    cases m with
    | zero => omega
    | succ m =>
      have e' : m = p+j := by omega
      change boundary p _ = 0
      apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
      intro β
      let φ (s : Simplex p E) := β (atom s)
      have hb : (fun s => β (boundary p (atom s))) = (bary E).cob φ := by
        funext s
        rw [← bary_bd,(bary E).bd_atom,map_sum]
        simp only [Faces.cob,map_smul,smul_eq_mul,φ]
      have g := (bary E).cap_bd e' φ w
      change (bary E).bd m w = 0 at zw
      rw [zw, map_zero, eq_comm, add_eq_zero_iff_eq_neg] at g
      change (β.comp (boundary p)) (backCap e α w) = _
      rw [adjoint,frontCap]
      simp only [LinearMap.comp_apply]
      rw [hb,g,bary_bd,map_neg,map_smul,ha _ (carried _ _ w hw),smul_zero,neg_zero]

def bounds (p : ℕ) (X : Set E) : Submodule ℚ (Chain p E) :=
  span ℚ {c : Chain p E | ∃ b, ChainIn X b ∧ boundary p b = c}

def vanish (p : ℕ) (G R : Set F) : Submodule ℚ (Chain p F) :=
  bounds p G ⊔ span ℚ {b : Chain p F | ChainIn R b ∧ IsCycle b}

theorem separate {W : Type} [AddCommGroup W] [Module ℚ W] (N : Submodule ℚ W)
    {v : W} (hv : v ∉ N) : ∃ α : Dual ℚ W, (∀ w ∈ N, α w = 0) ∧ α v ≠ 0 := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hv
  push Not at hv
  obtain ⟨α,ha,hv⟩ := hv
  exact ⟨α,(N.mem_dualAnnihilator _).mp ha,hv⟩

end LinkCap
end
noncomputable section
open OMA.S_wp_hodge_conjecture SmallCap Module HodgeMove Submodule Set
namespace LinkCap
variable {U E F : Type} [TopologicalSpace U] [TopologicalSpace E] [TopologicalSpace F]
  {j : ℕ} {X : Set E} {G R : Set F} {ι : C(U,E)} {f g : C(E,F)} {H : C(unitInterval × U,F)}

lemma act_inj (h : Function.Injective ι) : Function.Injective (act j ι) := by
  apply Finsupp.mapDomain_injective
  intro s t he
  ext x
  exact h (DFunLike.congr_fun he x)

lemma comp_act (f : C(E,F)) (ι : C(U,E)) (v : Chain j U) :
    act j (f.comp ι) v = act j f (act j ι v) := by
  refine WordPrism.agree (act j (f.comp ι)) ((act j f).comp (act j ι)) v ?_
  intro s _
  rw [LinearMap.comp_apply, act_one, act_one, act_one]
  rfl

lemma drag_in (h : ∀ t u, H (t,u) ∈ G) (c : Chain j U) : ChainIn G (drag H j c) := by
  refine WordPrism.carry (drag H j) c (fun s : Simplex (j+1) F => ∀ x, s x ∈ G) ?_
  intro s _
  rw [drag_one]
  exact WordPrism.prism_inside (fun p => h (time p.2) (s p.1))

open WordPrism hiding boundary in
lemma prism_formula (H : C(unitInterval × U,F)) (c : Chain (j+1) U) :
    edge (j+1) (drag H (j+1) c) =
        (act (j+1) (H.curry 0) c - act (j+1) (H.curry 1) c) - drag H j (edge j c) := by
  refine agree ((edge (j+1)).comp (drag H (j+1)))
    ((act (j+1) (H.curry 0) - act (j+1) (H.curry 1)) - (drag H j).comp (edge j)) c ?_
  intro s hs
  rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
    LinearMap.comp_apply,drag_one,act_one,act_one,prism,
    read_edge _ (block_edge _),step_bridge,map_sub,read_ends,first,
    last,boundary_single,map_sum,map_sum,edge_unit,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,map_zsmul,drag_one]
  exact congrArg (fun z : Chain (j+1) F => (-1:ℤ)^i.val • z)
    (prism_face (path H (j+1) s) (path H j (simplexFace s i)) i (fun _ _ => rfl))

def clutch (f g : C(E,F)) (H : C(unitInterval × U,F))
    (z : Chain (j+1) E) (τ : Chain j U) : Chain (j+1) F :=
  act (j+1) f z - act (j+1) g z - drag H j τ

lemma clutch_cycle (hi : Function.Injective ι)
    (e₀ : H.curry 0 = f.comp ι) (e₁ : H.curry 1 = g.comp ι)
    {z : Chain (j+1) E} {τ : Chain j U} (hz : boundary j z = act j ι τ) :
    IsCycle (clutch f g H z τ) := by
  have zτ : IsCycle τ := by
    have h := WordPrism.edge_cycle j z
    rw [show WordPrism.edge j z = act j ι τ from hz] at h
    cases j with
    | zero => trivial
    | succ i =>
      change WordPrism.edge i τ = 0
      apply act_inj hi
      rw [act_boundary, map_zero]
      exact h
  change WordPrism.edge j _ = 0
  unfold clutch
  rw [map_sub,map_sub,← act_boundary,← act_boundary,drag_edge H τ zτ,
    e₀,e₁,comp_act,comp_act,hz,sub_self]

lemma in_vanish (R : Set F) (b : Chain (j+1) F) (hb : ChainIn G b) :
    boundary j b ∈ vanish j G R := by
  apply Submodule.mem_sup_left
  exact subset_span (show _ ∈ {c : Chain j F |
    ∃ a, ChainIn G a ∧ boundary j a = c} from ⟨b,hb,rfl⟩)

theorem clutch_compare (hi : Function.Injective ι)
    (hf : MapsTo f X G) (hg : MapsTo g X G)
    (e₀ : H.curry 0 = f.comp ι) (e₁ : H.curry 1 = g.comp ι) (hH : ∀ t u, H (t,u) ∈ G)
    {z : Chain (j+1) E} {τ : Chain j U} (hz : boundary j z = act j ι τ)
    {v : Chain (j+1) E} (zv : IsCycle v)
    {a : ℚ} {b : Chain (j+2) E} {u : Chain (j+1) U} (hb : ChainIn X b)
    (rel : v = a • z + boundary (j+1) b + act (j+1) ι u) (R : Set F) :
    act (j+1) f v - act (j+1) g v - a • clutch f g H z τ ∈ vanish (j+1) G R := by
  have zu : boundary j u = -(a • τ) := by
    apply act_inj hi
    change boundary j v = 0 at zv
    have z2 : boundary j (boundary (j+1) b) = 0 := WordPrism.edge_cycle _ b
    rw [rel,map_add,map_add,map_smul,z2,add_zero,hz,← act_boundary] at zv
    rw [map_neg, map_smul]
    exact eq_neg_of_add_eq_zero_right zv
  have e := prism_formula H u
  rw [e₀,e₁,comp_act,comp_act,show WordPrism.edge j u = _ from zu,
    map_neg,map_smul] at e
  have h := (vanish (j+1) G R).add_mem
    ((vanish (j+1) G R).sub_mem (in_vanish R _ (act_in _ hf b hb)) (in_vanish R _ (act_in _ hg b hb)))
    (in_vanish R _ (drag_in hH u))
  convert h using 1
  rw [rel,clutch,map_add,map_add,map_add,map_add,map_smul,map_smul,
    ← act_boundary,← act_boundary,e,smul_sub,smul_sub]
  abel

end LinkCap
end
noncomputable section
open OMA.S_wp_hodge_conjecture SmallCap Module HodgeMove Submodule Set PosForm
namespace LinkCap
variable {E U : Type} [TopologicalSpace E] [TopologicalSpace U]
  {n j h N d k p q r t : ℕ} {X : Set (HSpace n)}

def constantRank (X : Set (HSpace n)) (r : ℕ) (M : Pol n p q) : Prop :=
  (∃ l : ℕ, ∀ i b, (M i b).IsHomogeneous (l+1)) ∧
  ∀ z, z ≠ 0 → projPt z ∈ X → (A M z).rank = r

lemma constantRank.maps {M : Pol n p q} (h : constantRank X r M) (hx : ProjAlg n X) :
    MapsTo (classify M) X (space n q r) := by
  intro x hX
  obtain ⟨_,_,he⟩ := hx
  obtain ⟨z,hz,rfl,_⟩ := (he x).mp hX
  obtain ⟨_,hm⟩ := h.1
  exact classify_space M hm hz (h.2 _ hz hX)

def hit (d k : ℕ) (X : Set (HSpace n)) (v : Chain h (HSpace n)) : Prop :=
  ∃ p q t r : ℕ, 0 < t ∧ r+k=d+t ∧ ∃ M : Pol n p q, constantRank X r M ∧
  ∃ S : Param n t q, Function.Injective S.flip ∧
  act h (classify M) v ∉ vanish h (space n q r) (space n q r ∩ regular S)

lemma hit_of_clutch {p' : ℕ} {M : Pol n p q} {B : Pol n p' q}
    (hx : ProjAlg n X) (hm : constantRank X r M) (hb : constantRank X r B)
    (ht : 0 < t) (hr : r+k = d+t)
    {S : Param n t q} (hs : Function.Injective S.flip)
    {ι : C(U,HSpace n)} (hi : Function.Injective ι)
    {H : C(unitInterval × U,V n q → ℝ)}
    (e₀ : H.curry 0 = (classify M).comp ι) (e₁ : H.curry 1 = (classify B).comp ι)
    (hH : ∀ t u, H (t,u) ∈ space n q r)
    {z : Chain (j+1) (HSpace n)} {τ : Chain j U} (hz : boundary j z = act j ι τ)
    {v : Chain (j+1) (HSpace n)} (zv : IsCycle v)
    {a : ℚ} (ha : a ≠ 0) {b : Chain (j+2) (HSpace n)} {u : Chain (j+1) U} (hbi : ChainIn X b)
    (rel : v = a • z + boundary (j+1) b + act (j+1) ι u)
    (hn : clutch (classify M) (classify B) H z τ ∉
      vanish (j+1) (space n q r) (space n q r ∩ regular S)) : hit d k X v := by
  let W := vanish (j+1) (space n q r) (space n q r ∩ regular S)
  by_cases h₁ : act (j+1) (classify M) v ∈ W
  · refine ⟨p',q,t,r,ht,hr,B,hb,S,hs,?_⟩
    intro h₂
    have g := clutch_compare hi (hm.maps hx) (hb.maps hx) e₀ e₁ hH hz zv hbi rel
      (space n q r ∩ regular S)
    have e := W.sub_mem (W.sub_mem h₁ h₂) g
    rw [sub_sub_cancel] at e
    exact hn ((W.smul_mem_iff ha).mp e)
  · exact ⟨p,q,t,r,ht,hr,M,hm,S,hs,h₁⟩

def Detect (d k : ℕ) (X : Set (HSpace n)) (x : Chain j (HSpace n)) {h N : ℕ}
    (e : N = h+j) : Prop :=
  ∀ α : Dual ℚ (Chain j (HSpace n)), (∀ b, ChainIn X b → α (boundary j b) = 0) → α x ≠ 0 →
  ∃ w : Chain N (HSpace n), ChainIn X w ∧ IsCycle w ∧ hit d k X (backCap e α w)
def Input : Prop :=
  ∀ n d X, SmoothProj n (d+2) X → ∀ (k : ℕ) (_low : 2*(k+1) ≤ d),
  ∀ m e Z, e ≤ k+1 → SmoothProj m e Z →
  ∀ F : C(HSpace m,HSpace n), MapsTo F Z X →
  (∃ S : Set (Fin (n+1) → Fin (m+1)),
    ∀ z : HChartSpace (m+1), z ≠ 0 → projPt z ∈ Z →
      (∃ l ∈ S, z ∘ l ≠ 0) ∧ ∀ l ∈ S, z ∘ l ≠ 0 → projPt (z ∘ l) = F (projPt z)) →
  let j := 2*(k+1)
  let h := 2*(d+1-k)
  let N := 2*(d+2)
  let E := HSpace n
  let D := HChartSpace (n+1)
  ∀ u : Chain j (HSpace m), ChainIn Z u → IsSmoothChain u → IsCycle u →
  Detect d k X (act j F u) (show N = h+j by dsimp [N,h,j]; omega)

set_option maxHeartbeats 1000000 in
theorem suffices_hit (h : Input) : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n d X hx k low m e Z he hz F hF coord j h' N E D u hu su zu
  by_contra miss
  obtain ⟨α,hα,nα⟩ := separate _ miss
  have cl : ∀ b, ChainIn X b → α (boundary j b) = 0 := by
    intro b hb
    apply hα
    apply Submodule.mem_sup_left
    exact subset_span ⟨b,hb,rfl⟩
  obtain ⟨w,hw,zw,p,q,t,r,ht,hr,M,⟨⟨l,hm⟩,rank⟩,S,hs,hit⟩ :=
    h n d X hx k low m e Z he hz F hF coord u hu su zu α cl nα
  have hr' : r = d+t-k := by omega
  subst r
  obtain ⟨L,hL,nL⟩ := separate _ hit
  rw [show ∀ (v : Chain h' E), L (act h' (classify M) v) =
        (L.comp (act h' (classify M))) v from fun _ => rfl, adjoint] at nL
  apply nL
  apply hα
  apply Submodule.mem_sup_right
  apply subset_span
  refine ⟨p,q,t,l,M,ht,hm,fun z z0 zX => ?_,S,L,w,hs,?_,?_,hw,zw,
    classify M,fun _ _ => rfl,?_⟩
  · change (A M z).rank + k = d+t
    rw [rank z z0 zX]; omega
  · intro b hb
    exact hL _ (in_vanish _ b hb)
  · intro b hb zb
    apply hL
    apply Submodule.mem_sup_right
    exact subset_span ⟨hb,zb⟩
  · simp only [frontCap,Faces.cap,LinearMap.comp_apply,atom,act_one]
    rfl

end LinkCap
end
end

section
open OMA.S_wp_hodge_conjecture LocalCap Set
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
noncomputable section
namespace Incidence

variable {E : Type} [TopologicalSpace E] {X K U V A B : Set E} {j : ℕ}

/- Keep just those singular simplices meeting K. -/
open scoped Classical in
lemma overlap {u v : Chain j E} (hu : On U u) (hv : On V v) (h : On Kᶜ (u+v)) :
    ∃ w, On (U ∩ V) w ∧ On Kᶜ (u-w) ∧ On Kᶜ (v+w) := by
  classical
  let f : Simplex j E → Prop := fun s => ∃ t, s t ∈ K
  let w := u.filter f
  have eq (s : Simplex j E) (h₁ : f s) : u s + v s = 0 := by
    obtain ⟨t,ht⟩ := h₁
    by_contra ne
    exact h s ne t ht
  refine ⟨w,?_,?_,?_⟩
  · intro s hs t
    simp only [w,Finsupp.filter_apply] at hs
    by_cases h₁ : f s
    · rw [if_pos h₁] at hs
      have n : v s ≠ 0 := by intro z; exact hs (by simpa [z] using eq s h₁)
      exact ⟨hu s hs t,hv s n t⟩
    · exact (hs (if_neg h₁)).elim
  · intro s hs t ht
    exact hs (by simp [w,Finsupp.filter_apply,show f s from ⟨t,ht⟩])
  · intro s hs t ht
    have h₁ : f s := ⟨t,ht⟩
    exact hs (by simp [w,Finsupp.filter_apply,h₁,add_comm,eq s h₁])

def Cycle (X K : Set E) (z : Chain j E) : Prop :=
  On X z ∧ (match j,z with | 0,_ => True | i+1,c => On Kᶜ (boundary i c))

lemma succ_iff {z : Chain (j+1) E} : Cycle X K z ↔ Rel X K z :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.inside,h.bd⟩⟩

lemma Cycle.mono {z : Chain j E} (h : Cycle U K z) (s : U ⊆ X) : Cycle X K z :=
  ⟨h.1.mono s,h.2⟩

lemma Cycle.subdiv {z : Chain j E} (h : Cycle X K z) :
    Cycle X K (subdivision j z) ∧ Van X K (z-subdivision j z) := by
  have a : On X (subdivision j z) := iterate_inside 1 _ h.1
  have b : On X (correction j z) := correction_inside _ h.1
  cases j with
  | zero => exact ⟨⟨a,trivial⟩,_,b,by rw [boundary_correction_zero,sub_self];exact On.zero _⟩
  | succ j =>
    refine ⟨succ_iff.mpr ⟨a,?_⟩,_,b,?_⟩
    · rw [boundary_subdivision]
      exact iterate_inside 1 _ (succ_iff.mp h).bd
    · rw [boundary_correction_succ,sub_sub_cancel]
      exact correction_inside _ (succ_iff.mp h).bd

lemma Cycle.iterate {z : Chain j E} (h : Cycle X K z) (N : ℕ) :
    Cycle X K ((subdivision j)^[N] z) ∧ Van X K (z-(subdivision j)^[N] z) := by
  induction N with
  | zero => exact ⟨h,by rw [Function.iterate_zero_apply,sub_self];exact Van.zero _ _⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.subdiv.1,by simpa using ih.2.add ih.1.subdiv.2⟩

lemma split_after {c : Chain j E} (hc : On X c) (op : IsOpen A) (oq : IsOpen B)
    (cov : X ⊆ A ∪ B) (s : X ∩ A ⊆ U) (t : X ∩ B ⊆ V) :
    ∃ N, Cut U V ((subdivision j)^[N] c) := by
  let O : Bool → Set E := fun u => if u then B else A
  have os (u : Bool) : IsOpen (O u) := by cases u <;> simp [O,op,oq]
  have cv (v : Simplex j E) (h : v ∈ c.support) (y) : ∃ i, v y ∈ O i := by
    rcases cov (hc.support h y) with hy|hy
    · exact ⟨false,hy⟩
    · exact ⟨true,hy⟩
  obtain ⟨N,hN⟩ := eventually_subordinate c O os cv
  refine ⟨N,?_⟩
  have hy : On X (((subdivision j)^[N]) c) := iterate_inside _ _ hc
  apply Cut.of_small
  intro v h
  obtain ⟨i,hi⟩ := (mem_small O _).mp (hN N le_rfl) v h
  cases i
  · exact Or.inl fun y => s ⟨hy.support h y,hi y⟩
  · exact Or.inr fun y => t ⟨hy.support h y,hi y⟩

def Low (X K : Set E) (m : ℕ) : Prop :=
  ∀ j, j < m → ∀ z : Chain j E, Cycle X K z → Van X K z

lemma split_cycles {c : Chain j E} (hc : Cycle X K c) (op : IsOpen A) (oq : IsOpen B)
    (cov : X ⊆ A ∪ B) (s : X ∩ A ⊆ U) (t : X ∩ B ⊆ V)
    (h : Low (U ∩ V) K j) :
    ∃ u v, Cycle U K u ∧ Cycle V K v ∧ Van X K (c-(u+v)) := by
  obtain ⟨N,u,v,hu,hv,e⟩ := split_after hc.1 op oq cov s t
  obtain ⟨g,f⟩ := hc.iterate N
  rw [e] at g f
  cases j with
  | zero => exact ⟨u,v,⟨hu,trivial⟩,⟨hv,trivial⟩,f⟩
  | succ j =>
    have a := (succ_iff.mp g).bd
    rw [map_add] at a
    obtain ⟨w,hw,b,d⟩ := overlap hu.bd hv.bd a
    have z : Cycle (U ∩ V) K w := by
      cases j with
      | zero => exact ⟨hw,trivial⟩
      | succ j =>
        apply succ_iff.mpr
        refine ⟨hw,?_⟩
        have bd := b.bd.neg
        rw [map_sub,bd_bd,zero_sub,neg_neg] at bd
        exact bd
    obtain ⟨y,hy,r⟩ := h j (by omega) w z
    refine ⟨u-y,v+y,succ_iff.mpr ⟨hu.sub (hy.mono inter_subset_left),?_⟩,
      succ_iff.mpr ⟨hv.add (hy.mono inter_subset_right),?_⟩,?_⟩
    · rw [map_sub]
      simpa using b.add r
    · rw [map_add]
      convert d.sub r using 1; abel
    · convert f using 1
      abel

end Incidence
end
end

section
open OMA.S_wp_hodge_conjecture LocalCap Set Filter
open scoped Topology
noncomputable section
namespace Incidence

variable {E : Type} [TopologicalSpace E] {X K U V A B : Set E} {j m : ℕ}

def OpenLow (X K : Set E) (m : ℕ) : Prop :=
  ∀ A, IsOpen A → Low (X ∩ A) K m

lemma OpenLow.mono (h : OpenLow X K m) (o : IsOpen A) : OpenLow (X ∩ A) K m := by
  intro V op
  rw [inter_assoc]
  exact h _ (o.inter op)

lemma local_test (h : OpenLow X K j) (P : Chain j E → Prop)
    (van : ∀ c, Van X K c → P c)
    (add : ∀ c d, P c → P d → P (c+d))
    (localP : ∀ x ∈ X, ∃ A, IsOpen A ∧ x ∈ A ∧ ∀ c, Cycle (X ∩ A) K c → P c)
    (c : Chain j E) (hc : Cycle X K c) : P c := by
  let R := fun A => IsOpen A ∧ ∀ z, Cycle (X ∩ A) K z → P z
  have join {U V} (u : R U) (v : R V) : R (U ∪ V) := by
    refine ⟨u.1.union v.1,?_⟩
    intro z hz
    have low : Low ((X ∩ U) ∩ (X ∩ V)) K j := by
      rw [inter_inter_inter_comm,inter_self]
      exact h _ (u.1.inter v.1)
    obtain ⟨a,b,ha,hb,f⟩ :=
      split_cycles hz u.1 v.1 inter_subset_right (inter_subset_inter inter_subset_left Subset.rfl)
        (inter_subset_inter inter_subset_left Subset.rfl) low
    simpa using add _ _ (van _ (f.mono inter_subset_left)) (add _ _ (u.2 _ ha) (v.2 _ hb))
  have init : R ∅ := by
    refine ⟨isOpen_empty,?_⟩
    intro z hz
    rw [inter_empty] at hz
    rw [hz.1.empty]
    exact van _ (Van.zero _ _)
  have grow : ∀ x ∈ carrier c, ∃ B ∈ 𝓝[carrier c] x, ∀ T, R T → R (T ∪ B) := by
    intro x hx
    obtain ⟨A,a,g,f⟩ := localP x (hc.1.carrier_sub hx)
    exact ⟨A,mem_nhdsWithin_of_mem_nhds (a.mem_nhds g),fun _ u => join u ⟨a,f⟩⟩
  obtain ⟨T,s,_,f⟩ := compact_fold (compact_carrier c) R init grow
  exact f c ⟨hc.1.both ((on_carrier c).mono s),hc.2⟩

lemma openLow_of_local
    (ol : ∀ x ∈ X, ∀ U, IsOpen U → x ∈ U → ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ j, j < m → ∀ c : Chain j E, Cycle (X ∩ V) K c → Van (X ∩ U) K c) :
    OpenLow X K m := by
  have g : ∀ j, j < m → ∀ U, IsOpen U → ∀ c : Chain j E,
      Cycle (X ∩ U) K c → Van (X ∩ U) K c := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj U op c hc
      have low : OpenLow X K j := fun A o i hi => ih i hi (hi.trans hj) _ o
      refine local_test (low.mono op) (Van (X ∩ U) K) (fun _ h => h)
        (fun _ _ a b => a.add b) ?_ c hc
      intro x hx
      obtain ⟨V,v,g,f⟩ := ol x hx.1 _ op hx.2
      exact ⟨V,v,g,fun z hz => f j hj z (hz.mono (inter_subset_inter inter_subset_left Subset.rfl))⟩
  exact fun U o j hj => g j hj U o

end Incidence
end
end

section
open OMA.S_wp_hodge_conjecture LocalCap Set Module
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
noncomputable section
namespace Incidence

variable {E : Type} [TopologicalSpace E] {X K U V A B : Set E} {j : ℕ}

def form (X K : Set E) (f : Dual ℚ (Chain (j+1) E)) : Prop :=
  ∀ z, Van X K z → f z = 0

lemma form.eq {f : Dual ℚ (Chain (j+1) E)} (h : form X K f)
    {u v} (e : Van X K (u-v)) : f u = f v := by
  simpa [sub_eq_zero] using h _ e

lemma form.mono {f : Dual ℚ (Chain (j+1) E)} (h : form X K f)
    (s : U ⊆ X) : form U K f := fun _ v => h _ (v.mono s)

lemma agreement {f g : Dual ℚ (Chain (j+1) E)} (hf : form X K f) (hg : form X K g)
    (low : OpenLow X K (j+1)) (loc : ∀ x ∈ X, ∃ A, IsOpen A ∧ x ∈ A ∧
      ∀ z, Rel (X ∩ A) K z → f z = g z) :
    ∀ z, Rel X K z → f z = g z := by
  intro z hz
  refine local_test low (fun c => f c = g c)
    (fun _ h => (hf _ h).trans (hg _ h).symm) ?_ ?_ z (succ_iff.mpr hz)
  · intro a b ha hb
    rw [map_add,map_add,ha,hb]
  intro x hx
  obtain ⟨A,o,a,h⟩ := loc x hx
  exact ⟨A,o,a,fun _ hc => h _ (succ_iff.mp hc)⟩

lemma it_boundary (w : Chain (j+1) E) (N : ℕ) :
    (subdivision j)^[N] (boundary j w) = boundary j ((subdivision (j+1))^[N] w) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,boundary_subdivision]

lemma matching {f g : Dual ℚ (Chain (j+1) E)} (hf : form U K f) (hg : form V K g)
    (compat : ∀ z, Rel (U ∩ V) K z → f z = g z)
    (op : IsOpen A) (oq : IsOpen B) (cov : X ⊆ A ∪ B)
    (s : X ∩ A ⊆ U) (t : X ∩ B ⊆ V)
    {u v} (hu : Rel U K u) (hv : Rel V K v) (h : Van X K (u+v)) :
    f u + g v = 0 := by
  obtain ⟨w,hw,e⟩ := h
  obtain ⟨N,l,r,hl,hr,a⟩ := split_after hw op oq cov s t
  have cut : On Kᶜ ((subdivision (j+1))^[N] (u+v-boundary (j+1) w)) := iterate_inside _ _ e
  rw [iterate_map_sub,iterate_map_add,it_boundary,a,map_add,
    add_sub_add_comm] at cut
  obtain ⟨pl,ql⟩ := (succ_iff.mpr hu).iterate N
  obtain ⟨pr,qr⟩ := (succ_iff.mpr hv).iterate N
  obtain ⟨z,hz,x,y⟩ := overlap (pl.1.sub hl.bd) (pr.1.sub hr.bd) cut
  have zr : Rel (U ∩ V) K z := by
    refine ⟨hz,?_⟩
    have h := x.bd
    rw [map_sub,map_sub,bd_bd,sub_zero] at h
    simpa using (succ_iff.mp pl).bd.sub h
  have h₁ := hf _ (Van.off x U)
  have h₂ := hg _ (Van.off y V)
  rw [map_sub,map_sub,hf _ (Van.bd hl K),sub_zero,compat z zr] at h₁
  rw [map_add,map_sub,hg _ (Van.bd hr K),sub_zero] at h₂
  rw [hf.eq ql,hg.eq qr]
  linarith

def nullspace (X K : Set E) (j : ℕ) : Submodule ℚ (Chain j E) where
  carrier := {z | Van X K z}
  zero_mem' := Van.zero X K
  add_mem' := fun h k => Van.add h k
  smul_mem' := fun a _ h => Van.scale h a

def relspace (X K : Set E) (j : ℕ) : Submodule ℚ (Chain (j+1) E) where
  carrier := {z | Rel X K z}
  zero_mem' := Rel.cycle (On.zero _) (map_zero _) _
  add_mem' := fun h k => Rel.add h k
  smul_mem' := fun a _ h => Rel.scale h a

lemma combine {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q N : Submodule ℚ W) (f g : Dual ℚ W)
    (eq : ∀ u ∈ P, ∀ v ∈ Q, u+v ∈ N → f u + g v = 0) :
    ∃ h : Dual ℚ W, (∀ z ∈ N, h z = 0) ∧ (∀ u ∈ P, h u = f u) ∧ (∀ v ∈ Q, h v = g v) := by
  let R := (P.subtype.coprod Q.subtype).coprod N.subtype
  let F := ((f.comp P.subtype).coprod (g.comp Q.subtype)).coprod (0 : Dual ℚ N)
  have ker : ∀ w, R w = 0 → F w = 0 := by
    rintro ⟨⟨u,v⟩,z⟩ hw
    change (u.val + v.val) + z.val = 0 at hw
    change (f u.val + g v.val) + 0 = 0
    rw [add_zero]
    exact eq _ u.property _ v.property (by rw [eq_neg_of_add_eq_zero_left hw];exact N.neg_mem z.property)
  have onto : Function.Surjective R.rangeRestrict :=
    fun ⟨_,w,e⟩ => ⟨w,Subtype.ext e⟩
  obtain ⟨s,hs⟩ := R.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)
  obtain ⟨h,hh⟩ := (F.comp s).exists_extend
  have e (x) : h (R x) = F x := by
    have id := DFunLike.congr_fun hs (R.rangeRestrict x)
    have e : R (s (R.rangeRestrict x)) = R x := congrArg Subtype.val id
    have z := ker (s (R.rangeRestrict x) - x) (by rw [map_sub,e,sub_self])
    rw [map_sub,sub_eq_zero] at z
    exact (DFunLike.congr_fun hh (R.rangeRestrict x)).trans z
  refine ⟨h,?_,?_,?_⟩
  · intro z hz
    simpa [R,F] using e ((0,0),⟨z,hz⟩)
  · intro u hu
    simpa [R,F] using e ((⟨u,hu⟩,0),0)
  · intro v hv
    simpa [R,F] using e ((0,⟨v,hv⟩),0)

lemma glue {f g : Dual ℚ (Chain (j+1) E)} (hf : form U K f) (hg : form V K g)
    (compat : ∀ z, Rel (U ∩ V) K z → f z = g z)
    (op : IsOpen A) (oq : IsOpen B) (cov : X ⊆ A ∪ B)
    (s : X ∩ A ⊆ U) (t : X ∩ B ⊆ V) :
    ∃ h : Dual ℚ (Chain (j+1) E), form X K h ∧
      (∀ u, Rel U K u → h u = f u) ∧ (∀ v, Rel V K v → h v = g v) :=
  combine (relspace U K j) (relspace V K j) (nullspace X K _) f g
    (fun _ hu _ hv h => matching hf hg compat op oq cov s t hu hv h)

end Incidence
end
end

section
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter
open scoped Topology
noncomputable section
namespace Incidence

variable {E : Type} [TopologicalSpace E] {X K U V A B : Set E} {j : ℕ}

abbrev Charts (E : Type) [TopologicalSpace E] (j : ℕ) :=
  Set (Set E × Dual ℚ (Chain (j+1) E))

structure Oriented (X K : Set E) (S : Charts E j) : Prop where
  low : OpenLow X K (j+1)
  charts : ∀ a ∈ S, IsOpen a.1 ∧ form (X ∩ a.1) K a.2
  cover : ∀ x ∈ X, ∃ a ∈ S, x ∈ a.1
  trans : ∀ a ∈ S, ∀ b ∈ S, ∀ z, Rel ((X ∩ a.1) ∩ b.1) K z → a.2 z = b.2 z

structure Section (X K : Set E) (S : Charts E j) (A : Set E)
    (f : Dual ℚ (Chain (j+1) E)) : Prop where
  op : IsOpen A
  hf : form (X ∩ A) K f
  compat : ∀ a ∈ S, ∀ z, Rel ((X ∩ A) ∩ a.1) K z → f z = a.2 z

namespace Oriented
variable {S : Charts E j} (o : Oriented X K S)
  {f g : Dual ℚ (Chain (j+1) E)}

include o
lemma agree (s : Section X K S A f) (t : Section X K S B g) :
    ∀ z, Rel ((X ∩ A) ∩ (X ∩ B)) K z → f z = g z := by
  have low : OpenLow ((X ∩ A) ∩ (X ∩ B)) K (j+1) := by
    rw [inter_inter_inter_comm,inter_self]
    exact o.low.mono (s.op.inter t.op)
  apply agreement (s.hf.mono inter_subset_left) (t.hf.mono inter_subset_right) low
  intro x hx
  obtain ⟨a,ha,hx⟩ := o.cover x hx.1.1
  exact ⟨a.1,(o.charts a ha).1,hx,fun z hz =>
    (s.compat a ha z ⟨hz.inside.mono (inter_subset_inter inter_subset_left Subset.rfl),hz.bd⟩).trans
      (t.compat a ha z ⟨hz.inside.mono (inter_subset_inter inter_subset_right Subset.rfl),hz.bd⟩).symm⟩

lemma merge (s : Section X K S A f) (t : Section X K S B g) :
    ∃ h, Section X K S (A ∪ B) h := by
  obtain ⟨h,hh,l,r⟩ := glue s.hf t.hf (o.agree s t) s.op t.op
    (X:=X ∩ (A ∪ B)) inter_subset_right (inter_subset_inter inter_subset_left Subset.rfl)
    (inter_subset_inter inter_subset_left Subset.rfl)
  refine ⟨h,s.op.union t.op,hh,?_⟩
  intro a ha
  have low := (o.low.mono (s.op.union t.op)).mono (o.charts a ha).1
  apply agreement (hh.mono inter_subset_left)
    ((o.charts a ha).2.mono (inter_subset_inter inter_subset_left Subset.rfl)) low
  intro x hx
  rcases hx.1.2 with p | p
  · refine ⟨A,s.op,p,?_⟩
    intro z hz
    have b : Rel ((X ∩ A) ∩ a.1) K z :=
      ⟨hz.inside.mono fun y hy => ⟨⟨hy.1.1.1,hy.2⟩,hy.1.2⟩,hz.bd⟩
    exact (l z ⟨b.inside.mono inter_subset_left,b.bd⟩).trans (s.compat a ha z b)
  · refine ⟨B,t.op,p,?_⟩
    intro z hz
    have b : Rel ((X ∩ B) ∩ a.1) K z :=
      ⟨hz.inside.mono fun y hy => ⟨⟨hy.1.1.1,hy.2⟩,hy.1.2⟩,hz.bd⟩
    exact (r z ⟨b.inside.mono inter_subset_left,b.bd⟩).trans (t.compat a ha z b)

lemma compact {D : Set E} (c : IsCompact D) (s : D ⊆ X) :
    ∃ A, D ⊆ A ∧ ∃ h, Section X K S A h := by
  refine compact_fold c (fun A => ∃ h, Section X K S A h) ?_ ?_
  · refine ⟨0,isOpen_empty,fun _ _ => rfl,?_⟩
    intro a _ z hz
    have h := hz.inside
    rw [inter_empty,empty_inter] at h
    rw [h.empty,map_zero,map_zero]
  intro x hx
  obtain ⟨a,ha,hx⟩ := o.cover x (s hx)
  have p := o.charts a ha
  refine ⟨a.1,mem_nhdsWithin_of_mem_nhds (p.1.mem_nhds hx),?_⟩
  rintro T ⟨f,hf⟩
  exact o.merge hf ⟨p.1,p.2,o.trans a ha⟩

theorem global :
    ∃ h, form X K h ∧ ∀ a ∈ S, ∀ z, Rel (X ∩ a.1) K z → h z = a.2 z := by
  let W := relspace X K j
  have exists_value (z : W) :
      ∃ v : ℚ, ∀ A f, Section X K S A f → On A z.val → f z.val = v := by
    have rz : Rel X K z.val := z.property
    obtain ⟨A,sub,h,sh⟩ := o.compact (compact_carrier _) rz.inside.carrier_sub
    exact ⟨h z.val,fun B g sg b => o.agree sg sh _
      ⟨(rz.inside.both b).both (rz.inside.both ((on_carrier _).mono sub)),rz.bd⟩⟩
  choose v hv using exists_value
  have inside (z : W) : carrier z.val ⊆ X :=
    (show Rel X K z.val from z.property).inside.carrier_sub
  let F : Dual ℚ W :=
    { toFun := v
      map_add' := by
        intro x y
        obtain ⟨A,s,h,sh⟩ := o.compact ((compact_carrier x.val).union (compact_carrier y.val))
          (union_subset (inside x) (inside y))
        have a := (on_carrier x.val).mono (subset_union_left.trans s)
        have b := (on_carrier y.val).mono (subset_union_right.trans s)
        rw [← hv _ _ _ sh (a.add b),← hv _ _ _ sh a,← hv _ _ _ sh b]
        exact map_add _ _ _
      map_smul' := by
        intro a x
        obtain ⟨A,s,h,sh⟩ := o.compact (compact_carrier _) (inside x)
        have p := (on_carrier x.val).mono s
        rw [← hv _ _ _ sh (p.scale a),← hv _ _ _ sh p]
        exact map_smul _ _ _ }
  obtain ⟨f,hf⟩ := F.exists_extend
  have value (z : Chain (j+1) E) (hz : Rel X K z) (A h) (sh : Section X K S A h) (a : On A z) :
      f z = h z := (DFunLike.congr_fun hf (⟨z,hz⟩ : W)).trans (hv ⟨z,hz⟩ A h sh a).symm
  have kill : ∀ z ∈ W, ∀ w ∈ (⊥ : Submodule ℚ (Chain (j+1) E)),
      z+w ∈ nullspace X K (j+1) → f z + (0 : Dual ℚ _) w = 0 := by
    intro z hz w hw
    rw [Submodule.mem_bot] at hw
    subst w
    rw [add_zero,LinearMap.zero_apply,add_zero]
    rintro ⟨u,hu,b⟩
    obtain ⟨A,s,h,sh⟩ := o.compact ((compact_carrier z).union (compact_carrier u))
      (union_subset (inside ⟨z,hz⟩) hu.carrier_sub)
    rw [value z hz A h sh ((on_carrier _).mono (subset_union_left.trans s))]
    exact sh.hf _ ⟨u,hu.both ((on_carrier _).mono (subset_union_right.trans s)),b⟩
  obtain ⟨L,hL,m,_⟩ := combine W ⊥ (nullspace X K _) f 0 kill
  refine ⟨L,hL,?_⟩
  intro a ha z hz
  have r : Rel X K z := ⟨hz.inside.mono inter_subset_left,hz.bd⟩
  have p := o.charts a ha
  exact (m _ r).trans (value z r a.1 a.2 ⟨p.1,p.2,o.trans a ha⟩
    (hz.inside.mono inter_subset_right))
end Oriented
end Incidence
end
end

section
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter HodgeMove LinkCap
open scoped Topology
noncomputable section
namespace Incidence

variable {E F D : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace D]
  {X K U V : Set E} {Y L : Set F} {j : ℕ}

lemma send_twice [Zero F] [Zero D] {f : E → F} {g : F → D}
    (df : ContinuousOn f X) (dg : ContinuousOn g Y) (hf : MapsTo f X Y)
    {c : Chain j E} (h : On X c) :
    send g j (send f j c) = send (g ∘ f) j c := by
  apply WordPrism.agree ((send g j).comp (send f j)) _ c
  intro s hs
  rw [LinearMap.comp_apply,send_one,send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro x
  have ht (x) : sendSimplex f s x ∈ Y := by
    rw [send_eval df (h s hs)]
    exact hf (h s hs x)
  rw [send_eval dg ht,send_eval df (h s hs),send_eval (dg.comp df hf) (h s hs)]
  rfl

lemma act_send [Zero F] (f : C(E,F)) (z : Chain j E) : act j f z = send f j z := by
  apply WordPrism.agree _ _ z
  intro s _
  rw [act_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro x
  exact (send_eval f.continuous.continuousOn (X:=univ) (s:=s) (fun _ => trivial) x).symm

lemma drag_carry {H : C(unitInterval × E,F)} (h : ∀ t x, x ∈ X → H (t,x) ∈ Y)
    {c : Chain j E} (hc : On X c) : On Y (drag H j c) := by
  refine WordPrism.carry (drag H j) c (fun s : Simplex (j+1) F => ∀ x, s x ∈ Y) ?_
  intro s hs
  rw [drag_one]
  exact WordPrism.prism_inside (fun p => h (time p.2) (s p.1) (hc s hs p.1))

lemma prism_van {H : C(unitInterval × E,F)}
    (inside : ∀ t x, H (t,x) ∈ Y)
    (avoid : ∀ t x, x ∉ K → H (t,x) ∉ L)
    {c : Chain j E} (hc : Cycle univ K c) :
    Van Y L (act j (H.curry 0) c - act j (H.curry 1) c) := by
  refine ⟨_,drag_in inside c,?_⟩
  cases j with
  | zero =>
    rw [show boundary 0 (drag H 0 c) = _ from drag_edge H c (by trivial),sub_self]
    exact On.zero _
  | succ j =>
    rw [show boundary (j+1) (drag H (j+1) c) = _ from prism_formula H c,sub_sub_cancel]
    exact drag_carry avoid (succ_iff.mp hc).bd

lemma homotopy_van [Zero F] {f g : E → F} (df : ContinuousOn f X) (dg : ContinuousOn g X)
    {H : unitInterval × E → F} (h : ContinuousOn H (univ ×ˢ X))
    (start : ∀ x ∈ X, H (0,x) = f x) (finish : ∀ x ∈ X, H (1,x) = g x)
    (inside : ∀ t x, x ∈ X → H (t,x) ∈ Y)
    (avoid : ∀ t x, x ∈ X → x ∉ K → H (t,x) ∉ L)
    {c : Chain j E} (hc : Cycle X K c) :
    Van Y L (send f j c - send g j c) := by
  classical
  by_cases ne : X.Nonempty
  · let : Zero X := ⟨⟨ne.some,ne.some_mem⟩⟩
    let p : E → X := fun x => if h : x ∈ X then ⟨x,h⟩ else 0
    have r (x) (hx : x ∈ X) : (p x).val = x := by simp [p,hx]
    have cp : ContinuousOn p X := by
      rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
      exact continuousOn_id.congr r
    let A : C(unitInterval × X,F) := ⟨fun a => H (a.1,a.2.val),
      h.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        (fun _ => ⟨trivial,Subtype.property _⟩)⟩
    let D := {u : X | u.val ∈ K}
    have cyc : Cycle univ D (send p j c) := by
      cases j with
      | zero => exact ⟨On.univ _,trivial⟩
      | succ n =>
        exact succ_iff.mpr ((succ_iff.mp hc).send_to cp (fun _ _ => trivial)
          (fun x hx q h => q (by simpa [D,r x hx] using h)))
    have v := prism_van (H:=A) (fun t x => inside t x.val x.property)
      (fun t x => avoid t x.val x.property) cyc
    rw [act_send,act_send,send_twice cp (A.curry 0).continuous.continuousOn (Y:=univ)
      (fun _ _ => trivial) hc.1,send_twice cp (A.curry 1).continuous.continuousOn
      (Y:=univ) (fun _ _ => trivial) hc.1] at v
    have eq (t : unitInterval) (k : E → F) (dk : ContinuousOn k X)
        (h₁ : ∀ x ∈ X, H (t,x) = k x) :
        send ((A.curry t) ∘ p) j c = send k j c := by
      refine send_eq ((A.curry t).continuous.comp_continuousOn cp) dk ?_ hc.1
      intro x hx
      change H (t,(p x).val) = k x
      rw [r x hx,h₁ x hx]
    rwa [eq 0 f df start,eq 1 g dg finish] at v
  · have h := hc.1
    rw [not_nonempty_iff_eq_empty.mp ne] at h
    rw [h.empty,map_zero,map_zero,sub_zero]
    exact Van.zero _ _
end Incidence
end
end

section
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter
open scoped Topology
noncomputable section
namespace Incidence
variable {E D : Type} [TopologicalSpace E] [Zero E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {X K O U : Set E} {j m : ℕ} {x : E}

lemma low_origin (h : j < finrank ℝ D) (z : Chain j D) (c : Cycle univ {0} z) :
    Van univ {0} z := by
  cases j with
  | zero =>
    have : Nontrivial D := (Module.finrank_pos_iff (R:=ℝ)).mp h
    obtain ⟨x,nx⟩ := exists_ne (0:D)
    have r : Closed (z - wt 0 z • point 0 x) :=
      ⟨trivial,fun _ => by rw [map_sub,map_smul,point_wt,smul_eq_mul,mul_one,sub_self]⟩
    obtain ⟨v,hv,e⟩ := fill_all r
    refine ⟨v,hv,?_⟩
    rw [e,sub_sub_cancel]
    exact (point_on (show x ∈ ({0}:Set D)ᶜ from nx) _).scale _
  | succ j =>
    let t := finrank ℝ D
    let e : D ≃L[ℝ] (Fin t → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun])
    have ne (x : D) (_ : x ∈ univ) (hx : x ∉ ({0} : Set D)) :
        e x ∉ ({0} : Set (Fin t → ℝ)) := fun h =>
      hx (e.injective ((show e x = 0 from h).trans (map_zero e).symm))
    have ne' (x : Fin t → ℝ) (_ : x ∈ univ) (hx : x ∉ ({0} : Set (Fin t → ℝ))) :
        e.symm x ∉ ({0} : Set D) := fun h =>
      hx (e.symm.injective ((show e.symm x = 0 from h).trans (map_zero e.symm).symm))
    have pt : Facts t univ ({0} : Set (Fin t → ℝ)) := by
      simpa using coord_facts (le_refl (0 : Fin t → ℝ))
    have y := (succ_iff.mp c).send_to e.continuous.continuousOn (fun _ _ => mem_univ _) ne
    have u := (pt.off _ h.ne _ y).send_to y.inside e.symm.continuous.continuousOn
      (fun _ _ => mem_univ _) ne'
    rwa [send_back e.continuous.continuousOn e.symm.continuous.continuousOn
      (fun _ _ => mem_univ _) (fun _ _ => e.symm_apply_apply _) c.1] at u

structure Normal (X K : Set E) (x : E) (D : Type) [NormedAddCommGroup D] where
  O : Set E
  op : IsOpen O
  center : x ∈ X ∩ O
  f : E → D
  g : D → E
  H : unitInterval × E → E
  cf : ContinuousOn f (X ∩ O)
  cg : Continuous g
  ch : ContinuousOn H (univ ×ˢ (X ∩ O))
  zero : g 0 = x
  gx : ∀ y, g y ∈ X
  gn : ∀ y, y ≠ 0 → g y ∉ K
  nz : ∀ u ∈ X ∩ O, u ∉ K → f u ≠ 0
  start : ∀ u ∈ X ∩ O, H (0,u) = u
  finish : ∀ u ∈ X ∩ O, H (1,u) = g (f u)
  fixed : ∀ t, H (t,x) = x
  inside : ∀ t u, u ∈ X ∩ O → H (t,u) ∈ X
  avoid : ∀ t u, u ∈ X ∩ O → u ∉ K → H (t,u) ∉ K

namespace Normal
variable (a : Normal X K x D)
include a

lemma tube (o : IsOpen U) (u : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ a.O ∧ ∀ t y, y ∈ X ∩ V → a.H (t,y) ∈ U := by
  obtain ⟨W,ow,e⟩ := continuousOn_iff'.mp a.ch U o
  have sub : univ ×ˢ {x} ⊆ W := by
    rintro ⟨t,z⟩ ⟨_,rfl⟩
    exact ((Set.ext_iff.mp e (t,z)).mp ⟨by change a.H (t,z) ∈ U; rwa [a.fixed], trivial,a.center⟩).1
  obtain ⟨A,B,_,ob,p,q,f⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ow sub
  refine ⟨a.O ∩ B,a.op.inter ob,⟨a.center.2,q rfl⟩,inter_subset_left,?_⟩
  intro t y hy
  exact ((Set.ext_iff.mp e (t,y)).mpr ⟨f ⟨p trivial,hy.2.2⟩,trivial,hy.1,hy.2.1⟩).1

lemma low (o : IsOpen U) (u : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ j, j < finrank ℝ D → ∀ c : Chain j E, Cycle (X ∩ V) K c →
      Van (X ∩ U) K c := by
  obtain ⟨V,op,hv,s,g⟩ := a.tube o u
  refine ⟨V,op,hv,?_⟩
  intro j hj c hc
  have l : X ∩ V ⊆ X ∩ a.O := inter_subset_inter Subset.rfl s
  have cf := a.cf.mono l
  have cyc : Cycle univ {0} (send a.f j c) := by
    cases j with
    | zero => exact ⟨On.univ _,trivial⟩
    | succ j => exact succ_iff.mpr ((succ_iff.mp hc).send_to cf (fun _ _ => trivial)
        (fun y hy h => a.nz y (l hy) h))
  have on : On (univ ∩ a.g ⁻¹' U) (send a.f j c) := by
    apply hc.1.send_to cf
    intro y hy
    exact ⟨trivial,show a.g (a.f y) ∈ U by rw [← a.finish _ (l hy)];exact g 1 y hy⟩
  have v := (low_origin hj _ cyc).excise (o.preimage a.cg) isClosed_singleton
    (singleton_subset_iff.mpr (show a.g 0 ∈ U by rwa [a.zero])) on
  have w := v.send_to on a.cg.continuousOn
    (show MapsTo a.g (univ ∩ a.g ⁻¹' U) (X ∩ U) from fun y hy => ⟨a.gx _,hy.2⟩)
    (Q:=K) (fun y _ h => a.gn y h)
  rw [send_then cf a.cg hc.1] at w
  apply Van.plus _ w
  have hom := homotopy_van (f:=id) (g:=a.g ∘ a.f) (L:=K) continuousOn_id
    (a.cg.comp_continuousOn cf) (a.ch.mono (Set.prod_mono Subset.rfl l))
    (fun y hy => a.start y (l hy)) (fun y hy => a.finish y (l hy))
    (Y:=X ∩ U) (fun t y hy => ⟨a.inside _ _ (l hy),g _ _ hy⟩)
    (fun t y hy => a.avoid _ _ (l hy)) hc
  rwa [send_identity] at hom
end Normal
end Incidence
namespace Incidence
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter
variable {E D : Type} [TopologicalSpace E] [Zero E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {X K : Set E}

lemma low_of_normals (o : ∀ x ∈ X, x ∉ K → ∃ U, IsOpen U ∧ x ∈ U ∧ X ∩ U ⊆ Kᶜ)
    (m : ∀ x ∈ X, x ∈ K → Nonempty (Normal X K x D)) :
    OpenLow X K (finrank ℝ D) := by
  apply openLow_of_local
  intro x hx U u a
  by_cases h : x ∈ K
  · exact (m x hx h).some.low u a
  obtain ⟨V,v,b,s⟩ := o x hx h
  exact ⟨V,v,b,fun _ _ _ hc => Van.off (hc.1.mono s) _⟩
end Incidence
end
end

section
open Module OMA.S_wp_hodge_conjecture
noncomputable section
namespace FrameRank

abbrev Cn (k : ℕ) := HChartSpace k
abbrev Ar (k l : ℕ) := Cn k × Cn l

variable {V T W Y : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
  {k l s : ℕ}

abbrev rank (A : T →L[ℂ] V) := finrank ℂ A.toLinearMap.range

lemma left {A : T →L[ℂ] V} (h : Function.Injective A) :
    ∃ B : V →L[ℂ] T, ∀ x, B (A x) = x := by
  obtain ⟨B,e⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  exact ⟨B.toContinuousLinearMap, fun x => DFunLike.congr_fun e x⟩

lemma right {A : T →L[ℂ] V} (h : Function.Surjective A) :
    ∃ B : V →L[ℂ] T, ∀ x, A (B x) = x := by
  obtain ⟨B,e⟩ := A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  exact ⟨B.toContinuousLinearMap, fun x => DFunLike.congr_fun e x⟩

lemma complete_basis (A : T →L[ℂ] V) (h : Function.Injective A)
    (n : finrank ℂ V = finrank ℂ T + l) :
    ∃ B : Cn l →L[ℂ] V, Function.Bijective (A.coprod B) := by
  obtain ⟨L,hl⟩ := left h
  have sur : Function.Surjective L := fun x => ⟨A x,hl x⟩
  let K := L.toLinearMap.ker
  have dim : finrank ℂ (Cn l) = finrank ℂ K := by
    have k := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,n] at k
    rw [finrank_fin_fun]
    exact (Nat.add_left_cancel k).symm
  let e : Cn l ≃L[ℂ] K := ContinuousLinearEquiv.ofFinrankEq dim
  let B := K.subtypeL.comp e.toContinuousLinearMap
  have hb (x) : L (B x) = 0 := (e x).property
  have inj : Function.Injective (A.coprod B) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    change A a + B b = A c + B d at eq
    have f := congrArg L eq
    rw [map_add,map_add,hl,hl,hb,hb,add_zero,add_zero] at f
    subst c
    exact Prod.ext rfl (e.injective (Subtype.ext (add_left_cancel eq)))
  refine ⟨B,inj,?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A.coprod B).toLinearMap) (by rw [finrank_prod,finrank_fin_fun,n])).mp inj

structure Pivot (S : T →L[ℂ] V) (x : V →L[ℂ] V) (k l s : ℕ) where
  a : Cn k →L[ℂ] T
  b : Cn s →L[ℂ] T
  R : Ar k l →L[ℂ] V
  L : V →L[ℂ] Ar k l
  ρ : V →L[ℂ] Cn s
  span : ∀ t, ∃ u v, a u + b v = t
  left : ∀ w, L (x (R w)) = w
  lead : ∀ u, S (a u) = R (u,0)
  defect : ∀ v, x (S (b v)) = 0
  zero : ∀ w, ρ (R w) = 0
  id : ∀ v, ρ (S (b v)) = v

lemma frame (M : T →L[ℂ] V) (h : rank M = k) (dim : finrank ℂ T = k + s) :
    ∃ (a : Cn k →L[ℂ] T) (b : Cn s →L[ℂ] T),
    Function.Injective (M.comp a) ∧ Function.Injective b ∧
    (∀ v, M (b v) = 0) ∧ ∀ t, ∃ u v, a u + b v = t := by
  let K := M.toLinearMap.ker
  let D := M.toLinearMap.range
  have dk : finrank ℂ (Cn s) = finrank ℂ K := by
    have f := M.toLinearMap.finrank_range_add_finrank_ker
    rw [show finrank ℂ D = k from h, dim] at f
    rw [finrank_fin_fun]
    exact (Nat.add_left_cancel f).symm
  let e : Cn s ≃L[ℂ] K := ContinuousLinearEquiv.ofFinrankEq dk
  let f : Cn k ≃L[ℂ] D := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun]; exact h.symm)
  have onto : Function.Surjective M.rangeRestrict :=
    fun ⟨_,w,p⟩ => ⟨w,Subtype.ext p⟩
  obtain ⟨A,hA⟩ := right onto
  let a := A.comp f.toContinuousLinearMap
  let b := K.subtypeL.comp e.toContinuousLinearMap
  have qa (u) : M (a u) = (f u).val := congrArg Subtype.val (hA (f u))
  refine ⟨a,b,?_,fun _ _ g => e.injective (Subtype.ext g),fun v => (e v).property,?_⟩
  · intro u v g
    exact f.injective (Subtype.ext ((qa u).symm.trans (g.trans (qa v))))
  intro t
  let u := f.symm (M.rangeRestrict t)
  have eq : M (a u) = M t := (qa u).trans (congrArg Subtype.val (f.apply_symm_apply _))
  have hv : t - a u ∈ K := by
    change M (t-a u) = 0
    rw [map_sub,eq,sub_self]
  refine ⟨u,e.symm ⟨_,hv⟩,?_⟩
  change a u + (e (e.symm ⟨_,hv⟩)).val = t
  rw [e.apply_symm_apply]
  exact add_sub_cancel _ _


lemma pivot_exists {S : T →L[ℂ] V} {x : V →L[ℂ] V} (hi : Function.Injective S)
    (hx : rank x = k+l) (h : rank (x.comp S) = k) (dim : finrank ℂ T = k+s) :
    Nonempty (Pivot S x k l s) := by
  obtain ⟨a,b,inj,ib,hb,span⟩ := frame _ h dim
  let I := x.toLinearMap.range
  let A := x.rangeRestrict.comp (S.comp a)
  have ia : Function.Injective A := fun u v e => inj (congrArg Subtype.val e)
  obtain ⟨B,hB⟩ := complete_basis A ia
    (show finrank ℂ I = finrank ℂ (Cn k) + l by rw [finrank_fin_fun];exact hx)
  obtain ⟨D,hD⟩ := right (A:=x.rangeRestrict)
    (fun ⟨_,w,p⟩ => ⟨w,Subtype.ext p⟩)
  let R := (S.comp a).coprod (D.comp B)
  have e (w : Ar k l) : x.rangeRestrict (R w) = A.coprod B w := by
    change x.rangeRestrict (S (a w.1) + D (B w.2)) = _
    rw [map_add,hD]
    rfl
  have ir : Function.Injective (x.comp R) := by
    intro w z g
    exact hB.1 ((e w).symm.trans ((Subtype.ext g).trans (e z)))
  obtain ⟨L,hL⟩ := left ir
  have both : Function.Injective (R.coprod (S.comp b)) := by
    rintro ⟨u,v⟩ ⟨w,z⟩ g
    change R u + S (b v) = R w + S (b z) at g
    have eq := congrArg x g
    change ∀ v, x (S (b v)) = 0 at hb
    rw [map_add,map_add,hb,hb,add_zero,add_zero] at eq
    have same := ir eq
    subst w
    exact Prod.ext rfl (ib (hi (add_left_cancel g)))
  obtain ⟨J,hJ⟩ := left both
  refine ⟨⟨a,b,R,L,(ContinuousLinearMap.snd ℂ _ _).comp J,span,hL,?_,hb,?_,?_⟩⟩
  · intro u
    change S (a u) = S (a u) + D (B 0)
    rw [map_zero,map_zero,add_zero]
  · intro w
    have j := congrArg Prod.snd (hJ (w,0))
    change (J (R w + S (b 0))).2 = 0 at j
    rw [map_zero,map_zero,add_zero] at j
    exact j
  · intro v
    have j := congrArg Prod.snd (hJ (0,v))
    change (J (R 0 + S (b v))).2 = v at j
    rw [map_zero,zero_add] at j
    exact j
end FrameRank
end
end

section
/-! Degree of the split incidence sections on a point Koszul model.
Only the combinatorial calculation is formalized. -/

noncomputable section
namespace KoszulDegree
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

/-- Sum over choices of k distinct base rows. -/
def count (a : I → ℚ) (k : ℕ) : ℚ :=
  ∑ s ∈ powersetCard k (univ : Finset I), ∏ i ∈ s, a i

def moment (a : I → ℚ) (k : ℕ) : ℚ := ∑ i, (a i)^k

lemma newton (a : I → ℚ) (k : ℕ) (hk : 0 < k) :
    moment a k = (-1)^(k+1) * k * count a k -
    ∑ u ∈ antidiagonal k with u.1 ∈ Set.Ioo 0 k,
      (-1)^u.1 * count a u.1 * moment a u.2 := by
  simpa [moment, count, MvPolynomial.psum, MvPolynomial.esymm] using
    congrArg (MvPolynomial.eval a) (MvPolynomial.psum_eq_mul_esymm_sub_sum I ℚ k hk)

lemma diff (a : I → ℚ) (b : J → ℚ) (k : ℕ) (hk : 0 < k)
    (h : ∀ i, 0 < i → i < k → moment a i = moment b i) :
    moment a k - moment b k = (-1)^(k+1) * k * (count a k - count b k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [newton a k hk, newton b k hk]
    have hs : (∑ u ∈ antidiagonal k with u.1 ∈ Set.Ioo 0 k,
          (-1:ℚ)^u.1 * count a u.1 * moment a u.2) =
        ∑ u ∈ antidiagonal k with u.1 ∈ Set.Ioo 0 k,
          (-1:ℚ)^u.1 * count b u.1 * moment b u.2 := by
      apply sum_congr rfl
      rintro ⟨i,j⟩ hu
      simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at hu
      have e := ih i hu.2.2 hu.2.1 (fun t ht lt => h t ht (lt.trans hu.2.2))
      rw [h i hu.2.1 hu.2.2, sub_self, eq_comm] at e
      have z := (mul_eq_zero.mp e).resolve_left
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hu.2.1.ne'))
      dsimp
      rw [sub_eq_zero.mp z, h j (by omega) (by omega)]
    rw [hs]
    ring

/-- Index h of the Koszul complex is c-i. Its parity sign s is +1 or -1. -/
abbrev Rows (c : ℕ) (s : ℤ) := Σ i : Fin (c+1),
  Fin (if (-1 : ℤ)^(c-i.val) = s then c.choose i.val else 0)

def weight (a : ℚ) (c : ℕ) (s : ℤ) (i : Rows c s) : ℚ := a - c + i.1.val

lemma moments (a : ℚ) (c k : ℕ) :
    moment (weight a c 1) k - moment (weight a c (-1)) k =
    (fwdDiff (1:ℚ))^[c] (fun x => x^k) (a-c) := by
  rw [fwdDiff_iter_eq_sum_shift, ← Fin.sum_univ_eq_sum_range]
  unfold moment
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [weight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, zsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_one]
  rcases neg_one_pow_eq_or ℤ (c-i.val) with h | h <;> simp [h]

theorem koszul_degree (a : ℚ) (c : ℕ) (hc : 0 < c) :
    count (weight a c 1) c - count (weight a c (-1)) c =
      (-1:ℚ)^(c-1) * (c-1).factorial := by
  have h (i : ℕ) (_ : 0 < i) (hi : i < c) :
      moment (weight a c 1) i = moment (weight a c (-1)) i := by
    rw [← sub_eq_zero, moments, fwdDiff_iter_pow_eq_zero_of_lt hi]
    rfl
  have e := diff _ _ c hc h
  rw [moments, fwdDiff_iter_eq_factorial] at e
  apply mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero (c+1) (show (-1:ℚ) ≠ 0 by norm_num)) (Nat.cast_ne_zero.mpr hc.ne'))
  rw [← e]
  have ep : (-1:ℚ)^(c+1) * (-1:ℚ)^(c-1) = 1 := by
    rw [← pow_add, show c+1+(c-1) = c+c by omega, Even.neg_one_pow ⟨c,rfl⟩]
  change (c.factorial:ℚ) = _
  have ff := Nat.factorial_succ (c-1)
  rw [Nat.sub_add_cancel hc] at ff
  rw [ff, Nat.cast_mul]
  linear_combination - (c:ℚ) * (c-1).factorial * ep

theorem koszul_ne (a : ℚ) (c : ℕ) (hc : 0 < c) :
    count (weight a c 1) c ≠ count (weight a c (-1)) c := by
  rw [← sub_ne_zero, koszul_degree a c hc]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The same degree difference holds with any common list of additional
line summands, including the contractible pairs in a nonminimal resolution. -/
theorem koszul_padded (a : ℚ) (c : ℕ) (hc : 0 < c) (extra : I → ℚ) :
    count (Sum.elim (weight a c 1) extra) c -
      count (Sum.elim (weight a c (-1)) extra) c =
      (-1:ℚ)^(c-1) * (c-1).factorial := by
  have h (i : ℕ) (_ : 0 < i) (hi : i < c) :
      moment (weight a c 1) i = moment (weight a c (-1)) i := by
    rw [← sub_eq_zero, moments, fwdDiff_iter_pow_eq_zero_of_lt hi]
    rfl
  have add (s : ℤ) (i : ℕ) :
      moment (Sum.elim (weight a c s) extra) i =
        moment (weight a c s) i + moment extra i := by
    simp [moment, Fintype.sum_sum_type]
  have ee := diff (Sum.elim (weight a c 1) extra) (Sum.elim (weight a c (-1)) extra)
    c hc (fun i hi lt => by rw [add, add, h i hi lt])
  rw [add, add, add_sub_add_right_eq_sub, diff _ _ c hc h, koszul_degree a c hc] at ee
  exact mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero (c+1) (show (-1:ℚ) ≠ 0 by norm_num)) (Nat.cast_ne_zero.mpr hc.ne'))
    ee.symm

end KoszulDegree
end
end

section
open Module Matrix
noncomputable section
namespace FrameRank

variable {I : Type} [Fintype I] [DecidableEq I] {c : ℕ}

abbrev Pair (c : ℕ) := Cn c × Cn c

def pair (x : Pair c) := ∑ i, x.1 i * x.2 i
def scale (a : ℂ) (x : Pair c) : Pair c := (a • x.1,a⁻¹ • x.2)
def grade (m : I → ℕ) (a : ℂ) (v : I → ℂ) := fun i => a^(m i) * v i

structure Bott (I : Type) [Fintype I] (c : ℕ) where
  m : I → ℕ
  n : I → ℕ
  U : Pair c → Matrix I I ℂ
  W : Pair c → Matrix I I ℂ
  contU : Continuous U
  contW : Continuous W
  invU : ∀ x v, W x *ᵥ (U x *ᵥ v) = pair x • v
  invW : ∀ x v, U x *ᵥ (W x *ᵥ v) = pair x • v
  degU : ∀ a, a ≠ 0 → ∀ x v, U (scale a x) *ᵥ grade m a v = grade n a (U x *ᵥ v)
  degW : ∀ a, a ≠ 0 → ∀ x v, W (scale a x) *ᵥ grade n a v = grade m a (W x *ᵥ v)
  moments : ∀ (b : ℚ) (j : ℕ),
    (∑ i, (b+m i)^j) - (∑ i, (b+n i)^j) = (fwdDiff (1:ℚ))^[c] (fun t => t^j) b

namespace Bott
def first : Bott Unit 1 where
  m := fun _ => 1
  n := fun _ => 0
  U x := x.2 0 • 1
  W x := x.1 0 • 1
  contU := by fun_prop
  contW := by fun_prop
  invU x v := by simp [pair,smul_mulVec,smul_smul]
  invW x v := by simp [pair,smul_mulVec,smul_smul,mul_comm]
  degU a h x v := by
    simp only [scale,smul_mulVec,one_mulVec]
    funext i
    simp [grade]
    field_simp
  degW a h x v := by
    simp only [scale,smul_mulVec,one_mulVec]
    funext i
    simp [grade,mul_assoc]
  moments b j := by simp [fwdDiff]

def tail (x : Pair (c+1)) : Pair c :=
  (fun i => x.1 i.succ,fun i => x.2 i.succ)
lemma pair_tail (x : Pair (c+1)) : pair x = x.1 0 * x.2 0 + pair (tail x) := by
  rw [pair,Fin.sum_univ_succ]
  rfl
lemma ctail : Continuous (tail (c:=c)) := by unfold tail; fun_prop
lemma scale_tail (a : ℂ) (x : Pair (c+1)) : tail (scale a x) = scale a (tail x) := rfl

variable (P : Bott I c)

def plus (x : Pair (c+1)) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks (P.U (tail x)) ((-x.1 0) • 1) (x.2 0 • 1) (P.W (tail x))
def minus (x : Pair (c+1)) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks (P.W (tail x)) (x.1 0 • 1) ((-x.2 0) • 1) (P.U (tail x))

lemma cplus : Continuous P.plus := by
  have a := P.contU.comp ctail
  have b := P.contW.comp ctail
  apply continuous_matrix
  intro i j
  cases i <;> cases j <;> simp [plus] <;> fun_prop
lemma cminus : Continuous P.minus := by
  have a := P.contU.comp ctail
  have b := P.contW.comp ctail
  apply continuous_matrix
  intro i j
  cases i <;> cases j <;> simp [minus] <;> fun_prop

lemma plus_eval (x : Pair (c+1)) (v : I ⊕ I → ℂ) :
    P.plus x *ᵥ v = Sum.elim
      (P.U (tail x) *ᵥ (v ∘ Sum.inl) - x.1 0 • (v ∘ Sum.inr))
      (x.2 0 • (v ∘ Sum.inl) + P.W (tail x) *ᵥ (v ∘ Sum.inr)) := by
  simp [plus,Matrix.fromBlocks_mulVec,neg_mulVec,smul_mulVec,sub_eq_add_neg]
lemma minus_eval (x : Pair (c+1)) (v : I ⊕ I → ℂ) :
    P.minus x *ᵥ v = Sum.elim
      (P.W (tail x) *ᵥ (v ∘ Sum.inl) + x.1 0 • (v ∘ Sum.inr))
      (-(x.2 0 • (v ∘ Sum.inl)) + P.U (tail x) *ᵥ (v ∘ Sum.inr)) := by
  simp [minus,Matrix.fromBlocks_mulVec,neg_mulVec,smul_mulVec]

lemma invplus (x : Pair (c+1)) (v : I ⊕ I → ℂ) :
    P.minus x *ᵥ (P.plus x *ᵥ v) = pair x • v := by
  rw [P.minus_eval,P.plus_eval,pair_tail]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,mulVec_sub,mulVec_add,mulVec_smul,P.invU,P.invW,
    smul_add,smul_sub,smul_smul,mul_comm (x.2 0) (x.1 0)]
  funext i
  cases i <;> simp [Pi.smul_apply,add_mul] <;> ring

lemma invminus (x : Pair (c+1)) (v : I ⊕ I → ℂ) :
    P.plus x *ᵥ (P.minus x *ᵥ v) = pair x • v := by
  rw [P.plus_eval,P.minus_eval,pair_tail]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,mulVec_add,mulVec_neg,mulVec_smul,P.invU,P.invW,
    smul_add,smul_smul,mul_comm (x.2 0) (x.1 0)]
  funext i
  cases i <;> simp [Pi.smul_apply,add_mul] <;> ring
end Bott
end FrameRank
end
end

section
noncomputable section
namespace FrameSyz.Fock
open FrameRank Module Matrix Finset
variable {c : ℕ}

abbrev mult (c : ℕ) (s : ℤ) (j : ℕ) := if (-1:ℤ)^j = s then c.choose j else 0
abbrev Index (c : ℕ) (s : ℤ) := Σ i : Fin (c+1), Fin (mult c s i.val)
def wt {s : ℤ} (v : Index c s) := c - v.1.val

lemma moment (c : ℕ) (b : ℚ) (k : ℕ) :
    (∑ i : Index c 1, (b+wt i)^k) - (∑ i : Index c (-1), (b+wt i)^k) =
    (fwdDiff (1:ℚ))^[c] (fun t => t^k) b := by
  rw [fwdDiff_iter_eq_sum_shift]
  conv => rhs; rw [← sum_range_reflect]
  rw [← Fin.sum_univ_eq_sum_range,Fintype.sum_sigma,Fintype.sum_sigma,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h : i.val ≤ c := Nat.lt_succ_iff.mp i.isLt
  simp only [wt, sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,zsmul_eq_mul,
    Int.cast_mul,Int.cast_natCast,mul_one,Nat.add_sub_cancel]
  rw [Nat.sub_sub_self h,Nat.choose_symm h]
  rcases neg_one_pow_eq_or ℤ i.val with a|a <;> simp [mult,a]

lemma balanced (hc : 0 < c) : Nonempty (Index c 1 ≃ Index c (-1)) := by
  have a := moment c 0 0
  rw [fwdDiff_iter_pow_eq_zero_of_lt hc] at a
  simp only [pow_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Pi.zero_apply] at a
  exact ⟨Fintype.equivOfCardEq (by exact_mod_cast sub_eq_zero.mp a)⟩
end FrameSyz.Fock
end
end

section
noncomputable section
namespace FrameSyz
open Set Module
variable {c : ℕ} {H : ℕ → Type} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]

structure Fock (c : ℕ) (H : ℕ → Type) [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
    [∀ j, FiniteDimensional ℂ (H j)] where
  b : Fin c → ∀ j, H (j+1) →ₗ[ℂ] H j
  a : Fin c → ∀ j, H j →ₗ[ℂ] H (j+1)
  mix : ∀ i k j x, a i j (b k j x) + b k (j+1) (a i (j+1) x) = if i = k then x else 0
  low : ∀ x : H 0, x = 0
  high : ∀ j, c < j → ∀ x : H (j+1), x = 0

namespace Fock
variable (P : Fock c H) {j : ℕ}

lemma mixed (i k : Fin c) (j : ℕ) (x : H (j+1)) :
    P.b k (j+1) (P.a i (j+1) x) = (if i = k then x else 0) - P.a i j (P.b k j x) := by
  rw [← P.mix]; abel

lemma mixed' (i k : Fin c) (j : ℕ) (x : H (j+1)) :
    P.a i j (P.b k j x) = (if i = k then x else 0) - P.b k (j+1) (P.a i (j+1) x) := by
  rw [← P.mix]; abel

lemma bound_b (S : Finset (Fin c)) {x : H (j+1)} (hx : x ≠ 0)
    (h : ∀ i ∈ S, P.b i j x = 0) : j+S.card ≤ c := by
  induction S using Finset.induction_on generalizing j with
  | empty => by_contra! a; simp at a; exact hx (P.high j a x)
  | @insert i S hi ih =>
    have ne : P.a i (j+1) x ≠ 0 := by
      intro e
      have t := P.mix i i j x
      rw [h i (by simp),e,map_zero,map_zero,add_zero,if_pos rfl] at t
      exact hx t.symm
    have a := ih ne (by
      intro k hk
      rw [P.mixed,if_neg (show i ≠ k by rintro rfl; contradiction),h k (by simp [hk]),map_zero,sub_zero])
    rw [Finset.card_insert_of_notMem hi]
    omega

lemma no_b {x : H (j+1)} (hj : 0 < j) (h : ∀ i, P.b i j x = 0) : x = 0 := by
  by_contra ne
  have e := P.bound_b Finset.univ ne (fun i _ => h i)
  rw [Finset.card_univ,Fintype.card_fin] at e
  omega

lemma bound_a (S : Finset (Fin c)) {x : H j} (hx : x ≠ 0)
    (h : ∀ i ∈ S, P.a i j x = 0) : S.card < j := by
  induction S using Finset.induction_on generalizing j with
  | empty => cases j with
    | zero => exact (hx (P.low x)).elim
    | succ j => simp
  | @insert i S hi ih =>
    cases j with
    | zero => exact (hx (P.low x)).elim
    | succ j =>
      have ne : P.b i j x ≠ 0 := by
        intro e
        have t := P.mix i i j x
        rw [h i (by simp),e,map_zero,map_zero,add_zero,if_pos rfl] at t
        exact hx t.symm
      have a := ih ne (by
        intro k hk
        rw [P.mixed',if_neg (show k ≠ i by rintro rfl; contradiction),h k (by simp [hk]),map_zero,sub_zero])
      rw [Finset.card_insert_of_notMem hi]
      omega

lemma no_a {x : H j} (hj : j ≤ c) (h : ∀ i, P.a i j x = 0) : x = 0 := by
  by_contra ne
  have e := P.bound_a Finset.univ ne (fun i _ => h i)
  rw [Finset.card_univ,Fintype.card_fin] at e
  omega

lemma aa (i k : Fin c) (j : ℕ) (x : H j) :
    P.a i (j+1) (P.a k j x) + P.a k (j+1) (P.a i j x) = 0 := by
  induction j with
  | zero => rw [P.low x]; simp
  | succ j ih =>
    apply P.no_b (by omega)
    intro t
    rw [map_add,P.mixed,P.mixed,P.mixed,P.mixed]
    have h := ih (P.b t j x)
    simp only [map_sub,apply_ite, map_zero]
    split_ifs <;> abel_nf at * <;> simp_all only [add_comm]


lemma bb (i k : Fin c) (j : ℕ) (x : H (j+2)) :
    P.b i j (P.b k (j+1) x) + P.b k j (P.b i (j+1) x) = 0 := by
  by_cases h : c < j+1
  · rw [P.high _ h x]; simp
  apply P.no_a (by omega)
  intro t
  rw [map_add,P.mixed',P.mixed',P.mixed',P.mixed']
  have e := bb i k (j+1) (P.a t (j+2) x)
  split_ifs <;> simp only [map_sub,map_zero] <;> convert e using 1 <;> abel
termination_by c-j
decreasing_by omega

lemma b2 (i : Fin c) (j : ℕ) (x : H (j+2)) : P.b i j (P.b i (j+1) x) = 0 := by
  have e := P.bb i i j x
  rw [← two_smul ℂ] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

lemma a2 (i : Fin c) (j : ℕ) (x : H j) : P.a i (j+1) (P.a i j x) = 0 := by
  have e := P.aa i i j x
  rw [← two_smul ℂ] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)
end Fock
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz.Fock
open Set Module
variable {c : ℕ} {H : ℕ → Type} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)] (P : Fock c H)

def vac (S : Finset (Fin c)) (j : ℕ) : Submodule ℂ (H (j+1)) :=
  ⨅ i ∈ S, LinearMap.ker (P.b i j)

lemma mem_vac {S : Finset (Fin c)} {j : ℕ} {x : H (j+1)} :
    x ∈ P.vac S j ↔ ∀ i ∈ S, P.b i j x = 0 := by
  simp [vac,Submodule.mem_iInf]

lemma zero_vac (S : Finset (Fin c)) : P.vac S 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ => (P.mem_vac).mpr (fun _ _ => P.low _)

lemma vac_univ (j : ℕ) : P.vac Finset.univ (j+1) = ⊥ :=
  eq_bot_iff.mpr fun _ hx => 
    (P.no_b (by omega) (fun i => (P.mem_vac.mp hx) i (Finset.mem_univ _)))

lemma vac_insert {S : Finset (Fin c)} {i : Fin c} (hi : i ∉ S) (j : ℕ) :
    finrank ℂ (P.vac S (j+1)) = finrank ℂ (P.vac (insert i S) j) +
      finrank ℂ (P.vac (insert i S) (j+1)) := by
  let f := (P.b i (j+1)).domRestrict (P.vac S (j+1))
  have r : LinearMap.range f = P.vac (insert i S) j := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      apply P.mem_vac.mpr
      intro k hk
      change P.b k j (P.b i (j+1) x.val) = 0
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact P.b2 _ _ _
      have e := P.bb k i j x.val
      rwa [(P.mem_vac.mp x.property) k hk,map_zero,add_zero] at e
    · intro hv
      have h := P.mem_vac.mp hv
      have t : P.a i (j+1) v ∈ P.vac S (j+1) := by
        apply P.mem_vac.mpr
        intro k hk
        rw [P.mixed,if_neg (show i ≠ k by rintro rfl; contradiction),h k (by simp [hk]),map_zero,sub_zero]
      refine ⟨⟨_,t⟩,?_⟩
      change P.b i (j+1) (P.a i (j+1) v) = _
      rw [P.mixed,if_pos rfl,h i (by simp),map_zero,sub_zero]
  let s := (P.vac S (j+1)).subtype
  have k : (LinearMap.ker f).map s = P.vac (insert i S) (j+1) := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      apply P.mem_vac.mpr
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hx
      exact P.mem_vac.mp x.property k hk
    · intro hv
      have t := P.mem_vac.mp hv
      exact ⟨⟨v,P.mem_vac.mpr (fun k hk => t k (by simp [hk]))⟩,
        t i (by simp),rfl⟩
  rw [← k,Submodule.finrank_map_subtype_eq,
    ← r,LinearMap.finrank_range_add_finrank_ker]

lemma vac_card (S : Finset (Fin c)) (j : ℕ) :
    finrank ℂ (P.vac S j) = (c-S.card).choose j * finrank ℂ (H 1) := by
  cases j with
  | zero => rw [P.zero_vac]; simp
  | succ j =>
    by_cases h : S = Finset.univ
    · subst S; simp [P.vac_univ]
    obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by by_contra! a; exact h (Finset.eq_univ_of_forall a)
    have u : S.card < c := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h)
    have l := vac_card (insert i S) j
    have r := vac_card (insert i S) (j+1)
    rw [P.vac_insert hi,l,r,← add_mul,← Nat.choose_succ_succ,
      Finset.card_insert_of_notMem hi,show (c-(S.card+1)).succ=c-S.card by omega]
termination_by c-S.card
decreasing_by all_goals rw [Finset.card_insert_of_notMem hi]; omega

include P in
theorem dims (j : ℕ) : finrank ℂ (H (j+1)) = c.choose j * finrank ℂ (H 1) := by
  have t : P.vac ∅ j = ⊤ := eq_top_iff.mpr (fun _ _ => P.mem_vac.mpr (by simp))
  have a := P.vac_card ∅ j
  rw [t] at a
  simpa using a
end FrameSyz.Fock
end
end

section
noncomputable section
namespace FrameSyz.Fock
open FrameRank Module Matrix
variable {c : ℕ} {H : ℕ → Type} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]
variable (P : Fock c H) (r : finrank ℂ (H 1) = 1) (s : ℤ)

def Par (s : ℤ) (v : ∀ j, H j) : Prop := ∀ j : ℕ, (-1:ℤ)^j ≠ s → v (j+1) = 0

include P r in
lemma basis_at (i : Fin (c+1)) (h : (-1:ℤ)^i.val = s) :
    Nonempty ((Fin (mult c s i.val) → ℂ) ≃ₗ[ℂ] H (i.val+1)) := by
  apply FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq.mpr
  rw [finrank_pi,Fintype.card_fin,P.dims,r,mul_one,mult,if_pos h]

structure Coding (H : ℕ → Type) [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)] (c : ℕ) (s : ℤ) where
  eq : ∀ i : Fin (c+1), (-1:ℤ)^i.val = s → ((Fin (mult c s i.val) → ℂ) ≃ₗ[ℂ] H (i.val+1))

def code (P : Fock c H) (r : finrank ℂ (H 1) = 1) (s : ℤ) : Coding H c s :=
  ⟨fun i h => (basis_at P r s i h).some⟩

namespace Coding
variable {s : ℤ} (C : Coding H c s)
def enc : (Index c s → ℂ) →ₗ[ℂ] (∀ j, H j) :=
  LinearMap.pi fun
    | 0 => 0
    | j+1 => if h : j < c+1 ∧ (-1:ℤ)^j = s then
        (C.eq ⟨j,h.1⟩ h.2).toLinearMap.comp (LinearMap.pi fun k =>
          LinearMap.proj (⟨⟨j,h.1⟩,k⟩ : Index c s)) else 0

lemma enc_at (v : Index c s → ℂ) (i : Fin (c+1)) (h : (-1:ℤ)^i.val = s) :
    C.enc v (i.val+1) = C.eq i h (fun k => v ⟨i,k⟩) := by
  simp only [enc,LinearMap.pi_apply,dif_pos (And.intro i.isLt h)]
  rfl

lemma enc_zero (v : Index c s → ℂ) (j : ℕ) (h : ¬(j < c+1 ∧ (-1:ℤ)^j = s)) :
    C.enc v (j+1) = 0 := by simp only [enc,LinearMap.pi_apply,dif_neg h,LinearMap.zero_apply]

lemma par (v : Index c s → ℂ) : Par s (C.enc v) :=
  fun j h => C.enc_zero v j (fun t => h t.2)

def dec : (∀ j, H j) →ₗ[ℂ] (Index c s → ℂ) :=
  LinearMap.pi fun i => if h : (-1:ℤ)^i.1.val = s then
    (LinearMap.proj i.2).comp ((C.eq i.1 h).symm.toLinearMap.comp
      (LinearMap.proj (i.1.val+1))) else 0

lemma dec_at (v : ∀ j, H j) (i : Fin (c+1)) (h : (-1:ℤ)^i.val = s) (k : Fin (mult c s i.val)) :
    C.dec v ⟨i,k⟩ = (C.eq i h).symm (v (i.val+1)) k := by
  simp only [dec,LinearMap.pi_apply,dif_pos h]
  rfl

lemma retraction (v : Index c s → ℂ) : C.dec (C.enc v) = v := by
  funext ⟨i,k⟩
  have h : (-1:ℤ)^i.val = s := by
    by_contra a
    have t : mult c s i.val = 0 := if_neg a
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)) t
  rw [C.dec_at _ i h,C.enc_at _ i h,LinearEquiv.symm_apply_apply]

include P in
lemma section_eq (v : ∀ j, H j) (hv : Par s v) : C.enc (C.dec v) = v := by
  funext j
  cases j with
  | zero => exact (P.low _).trans (P.low _).symm
  | succ j =>
    by_cases h : j < c+1 ∧ (-1:ℤ)^j = s
    · let i : Fin (c+1) := ⟨j,h.1⟩
      have eq : (fun k => C.dec v ⟨i,k⟩) = (C.eq i h.2).symm (v (i.val+1)) :=
        funext (C.dec_at v i h.2)
      exact (C.enc_at _ i h.2).trans ((congrArg (C.eq i h.2) eq).trans (LinearEquiv.apply_symm_apply _ _))
    rw [C.enc_zero _ _ h]
    by_cases n : j < c+1
    · exact (hv j (fun a => h ⟨n,a⟩)).symm
    exact (P.high j (by omega) _).symm

lemma graded (v : Index c s → ℂ) (a : ℂ) (j : ℕ) :
    C.enc (grade wt a v) (j+1) = a^(c-j) • C.enc v (j+1) := by
  by_cases h : j < c+1 ∧ (-1:ℤ)^j = s
  · let i : Fin (c+1) := ⟨j,h.1⟩
    have t := C.enc_at (grade wt a v) i h.2
    rw [show (fun k => grade wt a v ⟨i,k⟩) = a^(c-j) • (fun k => v ⟨i,k⟩) from rfl,
       map_smul,← C.enc_at _ i h.2] at t
    exact t
  rw [C.enc_zero _ _ h,C.enc_zero _ _ h,smul_zero]
end Coding
end FrameSyz.Fock
end
end

section
noncomputable section
namespace FrameSyz.Fock
open FrameRank Module Matrix
variable {c : ℕ} {H : ℕ → Type} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]
variable (P : Fock c H)

def up (x : Cn c) (j : ℕ) : H j →ₗ[ℂ] H (j+1) := ∑ i, x i • P.a i j
def dn (x : Cn c) (j : ℕ) : H (j+1) →ₗ[ℂ] H j := ∑ i, x i • P.b i j

lemma cancel {M : Type} [AddCommGroup M] [Module ℂ M] (x : Cn c)
    (f : Fin c → Fin c → M) (a : ∀ i k, f i k + f k i = 0) :
    ∑ i, ∑ k, x i • x k • f i k = 0 := by
  have h : (∑ i, ∑ k, x i • x k • f i k) + (∑ i, ∑ k, x i • x k • f i k) = 0 := by
    conv => lhs; rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k _
    rw [smul_comm (x k),← smul_add,← smul_add,a,smul_zero,smul_zero]
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

lemma up2 (x : Cn c) (j : ℕ) (v : H j) : P.up x (j+1) (P.up x j v) = 0 := by
  simp only [up,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.smul_sum]
  exact cancel x (fun i k => P.a k (j+1) (P.a i j v)) (fun i k => P.aa k i j v)

lemma dn2 (x : Cn c) (j : ℕ) (v : H (j+2)) : P.dn x j (P.dn x (j+1) v) = 0 := by
  simp only [dn,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.smul_sum]
  exact cancel x (fun i k => P.b k j (P.b i (j+1) v)) (fun i k => P.bb k i j v)

lemma cross (x : Pair c) (j : ℕ) (v : H (j+1)) :
    P.up x.2 j (P.dn x.1 j v) + P.dn x.1 (j+1) (P.up x.2 (j+1) v) = pair x • v := by
  simp only [up,dn,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.smul_sum]
  conv => lhs; rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib,pair,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  trans ∑ k : Fin c, x.1 i • x.2 k • (if k = i then v else 0)
  · apply Finset.sum_congr rfl
    intro k _
    rw [smul_comm (x.2 k),← smul_add,← smul_add,P.mix]
  simp [smul_ite,smul_smul]

def act (x : Pair c) : (∀ j, H j) →ₗ[ℂ] (∀ j, H j) :=
  LinearMap.pi fun
    | 0 => 0
    | j+1 => (P.dn x.1 (j+1)).comp (LinearMap.proj (j+2)) +
      (P.up x.2 j).comp (LinearMap.proj j)

lemma act_succ (x : Pair c) (v : ∀ j, H j) (j : ℕ) :
    P.act x v (j+1) = P.dn x.1 (j+1) (v (j+2)) + P.up x.2 j (v j) := rfl

lemma square (x : Pair c) (v : ∀ j, H j) : P.act x (P.act x v) = pair x • v := by
  funext j
  cases j with
  | zero => exact (P.low _).trans (P.low _).symm
  | succ j =>
    have e : P.up x.2 j (P.act x v j) = P.up x.2 j (P.dn x.1 j (v (j+1))) := by
      cases j with
      | zero => rw [P.low (P.act x v 0),P.low (P.dn x.1 0 _)]
      | succ j => rw [act_succ,map_add,up2,add_zero]
    rw [act_succ,e,act_succ,map_add,dn2,zero_add,add_comm (P.dn _ _ _),cross]
    rfl
end FrameSyz.Fock
end
end

section
noncomputable section
namespace FrameSyz.Fock
open FrameRank Module Matrix
variable {c : ℕ} {H : ℕ → Type} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]
variable (P : Fock c H)

lemma act_grade (a : ℂ) (ha : a ≠ 0) (x : Pair c) (v w : ∀ j, H j)
    (g : ∀ j, w (j+1) = a^(c-j) • v (j+1)) (j : ℕ) :
    P.act (scale a x) w (j+1) = a^(c-j) • P.act x v (j+1) := by
  by_cases hi : c < j
  · exact (P.high j hi _).trans (P.high j hi _).symm
  rw [act_succ,act_succ,smul_add]
  congr 1
  · by_cases lt : c < j+1
    · rw [P.high _ lt (w (j+2)),P.high _ lt (v (j+2)),map_zero,map_zero,smul_zero]
    have h : P.dn (scale a x).1 (j+1) = a • P.dn x.1 (j+1) := by
      simp [dn,scale,Finset.smul_sum,smul_smul]
    rw [h,LinearMap.smul_apply,g (j+1),map_smul,smul_smul,← pow_succ',show c-(j+1)+1=c-j by omega]
  · cases j with
    | zero => rw [P.low (w 0),P.low (v 0),map_zero,map_zero,smul_zero]
    | succ j =>
      have h : P.up (scale a x).2 (j+1) = a⁻¹ • P.up x.2 (j+1) := by
        simp [up,scale,Finset.smul_sum,smul_smul]
      rw [h,LinearMap.smul_apply,g j,map_smul,show c-j = c-(j+1)+1 by omega,pow_succ',
        mul_smul,inv_smul_smul₀ ha]

def in_pair (v : ∀ j, H j) : Pair c →ₗ[ℂ] (∀ j, H j) where
  toFun x := P.act x v
  map_add' x y := by
    funext j
    cases j with
    | zero => exact (P.low _).trans (P.low _).symm
    | succ j =>
      simp only [Pi.add_apply,act_succ,dn,up,Prod.fst_add,Prod.snd_add,add_smul,
        Finset.sum_add_distrib,LinearMap.add_apply]
      abel
  map_smul' a x := by
    funext j
    cases j with
    | zero => exact (P.low _).trans (P.low _).symm
    | succ j =>
      simp [act_succ,dn,up,smul_add,Finset.smul_sum,smul_smul]

end FrameSyz.Fock
end
end

section
noncomputable section
namespace FrameSyz.Fock
open FrameRank Module Matrix
variable {c : ℕ} {H : ℕ → Type} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]
variable (P : Fock c H)
variable {s : ℤ}
lemma flip_par (x : Pair c) {v : ∀ j, H j} (h : Par s v) : Par (-s) (P.act x v) := by
  intro j n
  have z := h (j+1) (by rw [pow_succ]; intro e; apply n; rw [← e]; ring)
  rw [act_succ,z,map_zero,zero_add]
  cases j with
  | zero => rw [P.low (v 0),map_zero]
  | succ j => rw [h j (by intro e; apply n; rw [pow_succ,e]; ring),map_zero]

variable {I : Type} [Fintype I] [DecidableEq I]
structure Side (H : ℕ → Type) [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)] (c : ℕ) (s : ℤ)
    (I : Type) where
  enc : (I → ℂ) →ₗ[ℂ] (∀ j, H j)
  dec : (∀ j, H j) →ₗ[ℂ] (I → ℂ)
  weight : I → ℕ
  left : Function.LeftInverse dec enc
  par : ∀ v, Par s (enc v)
  right : ∀ v, Par s v → enc (dec v) = v
  graded : ∀ v a (j : ℕ), enc (grade weight a v) (j+1) = a^(c-j) • enc v (j+1)

def side (e : I ≃ Index c s) (C : Coding H c s) (P : Fock c H) : Side H c s I where
  enc := C.enc.comp (LinearMap.pi fun i => LinearMap.proj (e.symm i))
  dec := (LinearMap.pi fun i => LinearMap.proj (e i)).comp C.dec
  weight i := wt (e i)
  left v := by
    change (fun i => C.dec (C.enc (v ∘ e.symm)) (e i)) = v
    simp [C.retraction]
  par _ := C.par _
  right v hv := by
    change C.enc ((C.dec v ∘ e) ∘ e.symm) = v
    simpa [Function.comp_def] using C.section_eq P v hv
  graded v a j := by
    change C.enc (grade (fun i => wt (e i)) a v ∘ e.symm) (j+1) = a^(c-j) • C.enc (v ∘ e.symm) (j+1)
    rw [show grade (fun i => wt (e i)) a v ∘ e.symm = grade wt a (v ∘ e.symm)
      by ext i; simp [FrameRank.grade],C.graded]

variable {t : ℤ} (A : Side H c s I) (B : Side H c t I)
def arr (x : Pair c) : Matrix I I ℂ :=
  LinearMap.toMatrix' (B.dec.comp ((P.act x).comp A.enc))

lemma arr_apply (x : Pair c) (v : I → ℂ) :
    arr P A B x *ᵥ v = B.dec (P.act x (A.enc v)) := by
  rw [arr,LinearMap.toMatrix'_mulVec]
  rfl

lemma arr_cont : Continuous (arr P A B) := by
  apply continuous_matrix
  intro i j
  let L := B.dec.comp (P.in_pair (A.enc (Pi.single j 1)))
  exact (continuous_apply i).comp (LinearMap.continuous_of_finiteDimensional L)

lemma transported (h : -s = t) (x : Pair c) (v : I → ℂ) :
    B.enc (arr P A B x *ᵥ v) = P.act x (A.enc v) := by
  rw [arr_apply,B.right]
  rw [← h]
  exact P.flip_par _ (A.par v)

lemma invol (h : -s = t) (x : Pair c) (v : I → ℂ) :
    arr P B A x *ᵥ (arr P A B x *ᵥ v) = pair x • v := by
  rw [arr_apply,transported P A B h,square,map_smul,A.left v]

lemma graded_arr (h : -s = t) (a : ℂ) (ha : a ≠ 0) (x : Pair c) (v : I → ℂ) :
    arr P A B (scale a x) *ᵥ grade A.weight a v = grade B.weight a (arr P A B x *ᵥ v) := by
  apply B.left.injective
  funext j
  cases j with
  | zero => exact (P.low _).trans (P.low _).symm
  | succ j =>
    rw [B.graded,transported P A B h,transported P A B h]
    exact P.act_grade a ha x _ _ (A.graded v a) j
end FrameSyz.Fock
end
end

section
noncomputable section
namespace FrameSyz.Fock
open Set Module
variable {I : Type} {c m : ℕ} {s : ℤ}
  {H : ℕ → Type} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]

def sample (A : Side H c s I) (f : Fin m → ℕ) :
    (I → ℂ) →ₗ[ℂ] (∀ i, H (f i+1)) :=
  LinearMap.pi fun i => (LinearMap.proj (f i+1)).comp A.enc

theorem onto (A : Side H c s I) (f : Fin m → ℕ) (u : Function.Injective f)
    (p : ∀ i, (-1:ℤ)^(f i) = s) : Function.Surjective (sample A f) := by
  intro x
  have a (j : ℕ) : ∃ y : H (j+1), (∀ i (e : f i = j), e ▸ x i = y) ∧ (j ∉ range f → y = 0) := by
    by_cases q : j ∈ range f
    · obtain ⟨i,rfl⟩ := q
      refine ⟨x i,?_,fun h => (h ⟨i,rfl⟩).elim⟩
      intro k e
      cases u e
      rfl
    exact ⟨0,fun i e => (q ⟨i,e⟩).elim,fun _ => rfl⟩
  choose y hy using a
  let v : ∀ j, H j := fun j => Nat.casesOn (motive:=H) j 0 y
  have d : Par s v := by
    intro j t
    exact (hy j).2 (by rintro ⟨i,rfl⟩; exact t (p i))
  refine ⟨A.dec v,?_⟩
  funext i
  change A.enc (A.dec v) (f i+1) = x i
  rw [A.right v d]
  exact ((hy (f i)).1 i rfl).symm

theorem one_one (P : Fock c H) (A : Side H c s I) (f : Fin m → ℕ)
    (p : ∀ j ≤ c, (-1:ℤ)^j = s → j ∈ range f) : Function.Injective (sample A f) := by
  intro v w h
  apply A.left.injective
  funext j
  cases j with
  | zero => exact (P.low _).trans (P.low _).symm
  | succ j =>
    by_cases t : (-1:ℤ)^j = s
    · by_cases i : j ≤ c
      · obtain ⟨k,rfl⟩ := p j i t
        exact congrFun h k
      exact (P.high j (by omega) _).trans (P.high j (by omega) _).symm
    rw [A.par v j t,A.par w j t]

def evenEquiv (P : Fock c H) (A : Side H c 1 I) (h : c ≤ 2*m) :
    (I → ℂ) ≃ₗ[ℂ] (∀ i : Fin (m+1), H (2*i.val+1)) :=
  LinearEquiv.ofBijective (sample A (fun i => 2*i.val)) ⟨one_one P A _ (by
    intro j hj t
    rcases Nat.even_or_odd j with ⟨a,e⟩|⟨a,e⟩
    · exact ⟨⟨a,by omega⟩,by simp; omega⟩
    rw [e,pow_succ,pow_mul] at t
    norm_num at t),onto A _ (fun _ _ e => Fin.ext (by omega)) (by intro i; simp [pow_mul])⟩

def oddEquiv (P : Fock c H) (A : Side H c (-1) I) (h : c ≤ 2*m) :
    (I → ℂ) ≃ₗ[ℂ] (∀ i : Fin m, H (2*i.val+2)) :=
  LinearEquiv.ofBijective (sample A (fun i => 2*i.val+1)) ⟨one_one P A _ (by
    intro j hj t
    rcases Nat.even_or_odd j with ⟨a,e⟩|⟨a,e⟩
    · rw [e,← two_mul,pow_mul] at t
      norm_num at t
    exact ⟨⟨a,by omega⟩,e.symm⟩),onto A _ (fun _ _ e => Fin.ext (by omega))
      (by intro i; simp [pow_succ,pow_mul])⟩

end FrameSyz.Fock
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial
local instance degreePieces1 (σ : Type) : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ ℂ) := MvPolynomial.gradedAlgebra

abbrev R (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
abbrev Pts (n : ℕ) := Fin (n+1) → ℂ

variable {n : ℕ} {J : Ideal (R n)}
abbrev Hom (a b : ℕ) (f : R n) := f = 0 ∨ ∃ d, a+d=b ∧ f.IsHomogeneous d

def part (a t : ℕ) (f : R n) : R n :=
  if a ≤ t then homogeneousComponent (t-a) f else 0

lemma part_hom (a t : ℕ) (f : R n) : Hom a t (part a t f) := by
  unfold part
  split
  · exact Or.inr ⟨_,Nat.add_sub_of_le ‹_›,homogeneousComponent_isHomogeneous _ _⟩
  exact Or.inl rfl

lemma part_of_hom {f : R n} {d : ℕ} (h : f.IsHomogeneous d) (a t : ℕ) :
    part a t f = if a+d=t then f else 0 := by
  unfold part
  split
  · rw [homogeneousComponent_of_mem h]
    split_ifs <;> first | rfl | omega
  split <;> first | rfl | omega

lemma part_mem (h : J.IsHomogeneous (homogeneousSubmodule _ _)) {f : R n}
    (hf : f ∈ J) (a t : ℕ) : part a t f ∈ J := by
  unfold part
  split
  · exact homogeneousComponent_mem_of_mem h hf _
  exact J.zero_mem

lemma part_sum {I : Type} (s : Finset I) (f : I → R n) (a t : ℕ) :
    part a t (∑ i ∈ s, f i) = ∑ i ∈ s, part a t (f i) := by
  by_cases e : a ≤ t <;> simp [part,e,map_sum]

lemma part_mul {a b : ℕ} {f : R n} (h : Hom a b f) (g : R n) (t : ℕ) :
    part a t (f*g) = f*part b t g := by
  rcases h with rfl|⟨d,rfl,h⟩
  · simp [part]
  conv => lhs; arg 3; arg 2; rw [← sum_homogeneousComponent g]
  conv => rhs; arg 2; arg 3; rw [← sum_homogeneousComponent g]
  rw [Finset.mul_sum,part_sum,part_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e := homogeneousComponent_isHomogeneous i g
  rw [part_of_hom (h.mul e),part_of_hom e,add_assoc]
  split <;> simp

lemma part_total (f : R n) (a : ℕ) {S : Finset ℕ}
    (h : ∀ i ≤ f.totalDegree, a+i ∈ S) : ∑ t ∈ S, part a t f = f := by
  conv => lhs; arg 2; ext; arg 3; rw [← sum_homogeneousComponent f]
  simp_rw [part_sum]
  rw [Finset.sum_comm]
  conv => rhs; rw [← sum_homogeneousComponent f]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [part_of_hom (homogeneousComponent_isHomogeneous i f)]
  simp [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

structure Rows where
  I : Type
  fin : Fintype I
  w : I → ℕ
instance rowFinite (a : Rows) : Fintype a.I := a.fin

abbrev Grid (n : ℕ) (a b : Rows) := Matrix a.I b.I (R n)
abbrev Vec (n : ℕ) (a : Rows) := a.I → R n

def Graded {a b : Rows} (D : Grid n a b) := ∀ i j, Hom (a.w i) (b.w j) (D i j)

def In {I : Type} (J : Ideal (R n)) (v : I → R n) := ∀ i, v i ∈ J

def syz {a b : Rows} (J : Ideal (R n)) (D : Grid n a b) : Submodule (R n) (Vec n b) where
  carrier := {v | In J (D *ᵥ v)}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro u v hu hv i
    rw [Matrix.mulVec_add,Pi.add_apply]
    exact J.add_mem (hu i) (hv i)
  smul_mem' := by
    intro r v hv i
    rw [Matrix.mulVec_smul,Pi.smul_apply]
    exact J.smul_mem _ (hv i)

def slice {b : Rows} (v : Vec n b) (t : ℕ) : Vec n b :=
  fun j => part (b.w j) t (v j)

lemma syz_slice (h : J.IsHomogeneous (homogeneousSubmodule _ _)) {a b : Rows}
    {D : Grid n a b} (d : Graded D) {v} (hv : v ∈ syz J D) (t : ℕ) :
    slice (b:=b) v t ∈ syz J D := by
  intro i
  have m := part_mem h (hv i) (a.w i) t
  change part _ _ (∑ j, D i j * v j) ∈ J at m
  rw [part_sum] at m
  change (∑ j, D i j * part (b.w j) t (v j)) ∈ J
  convert m using 1
  exact Finset.sum_congr rfl (fun j _ => (part_mul (d i j) (v j) t).symm)
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial
variable {n : ℕ} {J : Ideal (R n)} {z : Pts n} {I : Type} {x y : I → R n} {r : R n}

lemma In.sub (hx : In J x) (hy : In J y) : In J (x-y) := fun _ => J.sub_mem (hx _) (hy _)
lemma In.add (hx : In J x) (hy : In J y) : In J (x+y) := fun _ => J.add_mem (hx _) (hy _)
lemma In.scale (hx : In J x) (a : R n) : In J (a • x) := fun _ => J.smul_mem a (hx _)
lemma In.inc {K : Ideal (R n)} (hx : In J x) (s : J ≤ K) : In K x := fun _ => s (hx _)
lemma In.mul [Fintype I] {B : Type} (hx : In J x) (D : Matrix B I (R n)) :
    In J (D *ᵥ x) := fun _ => J.sum_mem (fun i _ => J.mul_mem_left _ (hx i))

lemma In.lift (hx : In (J ⊔ Ideal.span {r}) x) :
    ∃ y : I → R n, In J (x-r • y) := by
  have q (i) : ∃ b, x i - r*b ∈ J := by
    obtain ⟨a,ha,c,hc,e⟩ := Submodule.mem_sup.mp (hx i)
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hc
    exact ⟨b,by rwa [← e,add_sub_cancel_right]⟩
  choose y h using q
  exact ⟨y,h⟩

lemma In.new (x : I → R n) : In (J ⊔ Ideal.span {r}) (r • x) := by
  intro i
  exact (show Ideal.span {r} ≤ J ⊔ Ideal.span {r} from le_sup_right)
    (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

lemma clear [Fintype I] (h : ∀ i, ∃ c, eval z c ≠ 0 ∧ c*x i ∈ J) :
    ∃ c, eval z c ≠ 0 ∧ In J (c • x) := by
  classical
  choose g hn hg using h
  refine ⟨∏ i, g i,by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i),?_⟩
  intro i
  change (∏ j, g j) * x i ∈ J
  rw [← Finset.prod_erase_mul _ g (Finset.mem_univ i),mul_assoc]
  exact J.mul_mem_left _ (hg i)

def Reg (z : Pts n) (J : Ideal (R n)) (r : R n) :=
  ∀ f : R n, r*f ∈ J → ∃ c, eval z c ≠ 0 ∧ c*f ∈ J

def Lift {a b c : Rows} (z : Pts n) (J : Ideal (R n)) (D : Grid n a b) (G : Grid n b c) :=
  ∀ v, In J (D *ᵥ v) → ∃ t, eval z t ≠ 0 ∧ ∃ u, In J (t • v - G *ᵥ u)

def Squares {a b c : Rows} (J : Ideal (R n)) (D : Grid n a b) (G : Grid n b c) :=
  ∀ u, In J (D *ᵥ (G *ᵥ u))

variable {a b c e : Rows} {D : Grid n a b} {G : Grid n b c} {H : Grid n c e}

set_option maxHeartbeats 1000000 in
lemma shift (rj : Reg z J r) (sq : Squares J D G) (l : Lift z J D G) (k : Lift z J G H) :
    Lift z (J ⊔ Ideal.span {r}) G H := by
  intro v hv
  obtain ⟨q,eq⟩ := hv.lift
  have f := (sq v).sub (eq.mul D)
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,sub_sub_cancel] at f
  obtain ⟨a₀,na,qa⟩ := clear (z:=z) (x:=D *ᵥ q) (fun i => rj _ (f i))
  rw [← Matrix.mulVec_smul] at qa
  obtain ⟨b₀,nb,w,ew⟩ := l _ qa
  rw [smul_smul] at ew
  have g := (eq.scale (b₀*a₀)).add (ew.scale r)
  rw [smul_sub,smul_sub,smul_comm (b₀*a₀) r,sub_add_sub_cancel,
    ← Matrix.mulVec_smul,← Matrix.mulVec_smul,← Matrix.mulVec_sub] at g
  obtain ⟨c₀,nc,u,eu⟩ := k _ g
  refine ⟨c₀*(b₀*a₀),by simp only [map_mul]; exact mul_ne_zero nc (mul_ne_zero nb na),u,?_⟩
  have done' := (eu.inc (show J ≤ J ⊔ Ideal.span {r} from le_sup_left)).add
    (In.new (J:=J) (r:=r) (c₀ • w))
  rw [smul_sub,smul_comm c₀ r,smul_smul] at done'
  convert done' using 1
  abel
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial
variable {n : ℕ} {J : Ideal (R n)} {z : Pts n} {I : Type} {x : I → R n}

def Van (z : Pts n) (J : Ideal (R n)) := J ≤ RingHom.ker (eval z)
def Full (z : Pts n) (J : Ideal (R n)) :=
  ∀ f, eval z f = 0 → ∃ c, eval z c ≠ 0 ∧ c*f ∈ J

inductive Flag (z : Pts n) : Ideal (R n) → ℕ → Prop where
  | stop {J : Ideal (R n)} (v : Van z J) (h : Full z J) : Flag z J 0
  | step {J : Ideal (R n)} {r : R n} {i : ℕ} (a : Reg z J r) (p : Flag z (J ⊔ Ideal.span {r}) i) : Flag z J (i+1)

lemma vanish (h : Van z J) (hx : In J x) : eval z ∘ x = 0 := funext fun i => h (hx i)
lemma const (z : Pts n) (v : I → ℂ) : eval z ∘ (C ∘ v) = v := by ext i; simp

variable {a b c : Rows} {D : Grid n a b} {G : Grid n b c}

def atP (z : Pts n) (D : Grid n a b) : Matrix a.I b.I ℂ := D.map (eval z)

lemma map_at {v : Vec n b} : eval z ∘ (D *ᵥ v) = atP z D *ᵥ (eval z ∘ v) :=
  funext fun _ => RingHom.map_mulVec _ _ _ _

lemma at_const (z : Pts n) (D : Grid n a b) (v : b.I → ℂ) :
    eval z ∘ (D *ᵥ (C ∘ v)) = atP z D *ᵥ v := by rw [map_at,const]

def Exact (z : Pts n) (D : Grid n a b) (G : Grid n b c) :=
  ∀ v, atP z D *ᵥ v = 0 ↔ ∃ u, atP z G *ᵥ u = v

lemma squares_at (h : Van z J) (g : Squares J D G) (u : c.I → ℂ) :
    atP z D *ᵥ (atP z G *ᵥ u) = 0 := by
  rw [← at_const z G u,← map_at]
  exact vanish h (g _)

lemma lift_at (h : Van z J) (g : Full z J) (sq : Squares J D G) (l : Lift z J D G) :
    Exact z D G := by
  intro v
  refine ⟨?_,?_⟩
  · intro ev
    rw [← at_const] at ev
    obtain ⟨r,a₀,eq⟩ := clear (J:=J) (z:=z) (x:=D *ᵥ (C ∘ v))
      (fun i => g _ (congrFun ev i))
    rw [← Matrix.mulVec_smul] at eq
    obtain ⟨s,b₀,u,eu⟩ := l _ eq
    rw [smul_smul] at eu
    have t : atP z G *ᵥ (eval z ∘ u) = eval z (s*r) • v := by
      rw [← map_at]
      funext i
      have e : eval z ((s*r)*C (v i) - (G *ᵥ u) i) = 0 := h (eu i)
      rw [map_sub,map_mul,eval_C,sub_eq_zero] at e
      exact e.symm
    refine ⟨(eval z (s*r))⁻¹ • (eval z ∘ u),?_⟩
    rw [Matrix.mulVec_smul,t,inv_smul_smul₀ (by rw [map_mul]; exact mul_ne_zero b₀ a₀)]
  rintro ⟨u,rfl⟩
  exact squares_at h sq u

lemma exact_rank (e : Exact z D G) :
    (atP z D).rank + (atP z G).rank = Fintype.card b.I := by
  have k : LinearMap.range (atP z G).mulVecLin = LinearMap.ker (atP z D).mulVecLin :=
    Submodule.ext fun v => (e v).symm
  rw [Matrix.rank,Matrix.rank,k,LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi]
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Filter Topology MvPolynomial Module
variable {n : ℕ} {z : Pts n} {J : Ideal (R n)}
abbrev m (z : Pts n) := RingHom.ker (eval z)
def lin (z : Pts n) (L : Pts n →L[ℂ] ℂ) : R n :=
  ∑ i, C (L (Pi.single i 1)) * (X i - C (z i))

def df (z : Pts n) (p : R n) := fderiv ℂ (fun y => eval y p) z

lemma evDiff (z : Pts n) (p : R n) : DifferentiableAt ℂ (fun y => eval y p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (differentiableAt_const (x:=z) (𝕜:=ℂ) a)
  | add p q h k => simp only [map_add]; exact h.add k
  | mul_X p i h =>
    simp only [map_mul,eval_X]; exact h.mul ((differentiable_apply i) z)

lemma dev (z : Pts n) (p : R n) : HasFDerivAt (fun y => eval y p) (df z p) z :=
  (evDiff z p).hasFDerivAt

lemma df_add (z : Pts n) (p q : R n) : df z (p+q) = df z p + df z q := by
  unfold df
  simp only [map_add]
  exact ((dev z p).add (dev z q)).fderiv

lemma df_mul (z : Pts n) (p q : R n) : df z (p*q) = eval z p • df z q + eval z q • df z p := by
  unfold df
  simp only [map_mul]
  exact ((dev z p).fun_mul (dev z q)).fderiv

@[simp] lemma df_C (z : Pts n) (a : ℂ) : df z (C a) = 0 := by simp [df]
@[simp] lemma df_X (z : Pts n) (i) : df z (X i) = ContinuousLinearMap.proj i := by
  simp only [df,eval_X]; exact (hasFDerivAt_apply i z).fderiv

@[simp] lemma ev_lin (z y : Pts n) (L : Pts n →L[ℂ] ℂ) : eval y (lin z L) = L (y-z) := by
  have h : ∑ i, (y-z) i • (Pi.single i 1 : Pts n) = y-z := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  calc
    _ = L (∑ i, (y-z) i • (Pi.single i 1 : Pts n)) := by
      simp [lin,map_sum, mul_comm]
    _ = _ := congrArg L h

@[simp] lemma df_lin (z : Pts n) (L : Pts n →L[ℂ] ℂ) : df z (lin z L) = L := by
  simp only [df,ev_lin]
  exact (L.hasFDerivAt.comp z ((hasFDerivAt_id _).sub_const z)).fderiv

lemma first (z : Pts n) (p : R n) : p - C (eval z p) - lin z (df z p) ∈ (m z)^2 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lin]
  | add p q h k =>
    have e : p+q - C (eval z (p+q)) - lin z (df z (p+q)) =
        (p-C (eval z p)-lin z (df z p)) + (q-C (eval z q)-lin z (df z q)) := by
      apply MvPolynomial.funext; intro y
      simp only [map_add,map_sub,eval_C,ev_lin,df_add,ContinuousLinearMap.add_apply]; ring
    rw [e]; exact Ideal.add_mem _ h k
  | mul_X p i h =>
    have e : p*X i - C (eval z (p*X i)) - lin z (df z (p*X i)) =
        C (z i)*(p-C (eval z p)-lin z (df z p)) + (p-C (eval z p))*(X i-C (z i)) := by
      apply MvPolynomial.funext; intro y
      simp [df_mul]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) ?_
    rw [sq]
    apply Ideal.mul_mem_mul <;> simp [m, RingHom.mem_ker]
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Filter Topology MvPolynomial Module
variable {n : ℕ} {z : Pts n} {J : Ideal (R n)}

def cot (z : Pts n) (J : Ideal (R n)) : Submodule ℂ (Module.Dual ℂ (Pts n)) where
  carrier := {L | ∃ f ∈ J, (df z f).toLinearMap = L}
  zero_mem' := ⟨0, J.zero_mem, by simp [df]⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_, J.add_mem hf hg, by rw [df_add]; rfl⟩
  smul_mem' := by
    rintro a _ ⟨f,hf,rfl⟩
    exact ⟨_, J.mul_mem_left (C a) hf, by ext w; simp [df_mul]⟩

def tangent (z : Pts n) (J : Ideal (R n)) (w : Pts n) :=
  ∀ f ∈ J, df z f w = 0

lemma second (v : Van z J) {p : R n} (h : eval z p = 0)
    (t : ∀ w, tangent z J w → df z p w = 0) : p ∈ J ⊔ (m z)^2 := by
  have a : (df z p).toLinearMap ∈ cot z J := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=cot z J),
      Submodule.mem_dualAnnihilator]
    intro w hw
    rw [Submodule.mem_dualCoannihilator] at hw
    exact t _ (fun f hf => hw _ ⟨f,hf,rfl⟩)
  obtain ⟨f,hf,b⟩ := a
  have e : df z f = df z p := by
    ext w
    exact DFunLike.congr_fun b w
  have d := first z p
  have d' := first z f
  have y : eval z f = 0 := v hf
  simp only [y,h,map_zero,sub_zero,e] at d d'
  exact Submodule.mem_sup.mpr ⟨f,hf,_,sub_mem d d',by ring⟩

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Filter Topology MvPolynomial Module
variable {n : ℕ} {z : Pts n} {J : Ideal (R n)} {F : Pts n → Pts n}

structure Realizes (z : Pts n) (J : Ideal (R n)) (F : Pts n → Pts n) : Prop where
  fix : F z = z
  diff : DifferentiableAt ℂ F z
  van : ∀ᶠ y in 𝓝 z, Van (F y) J
  id : ∀ w, tangent z J w → fderiv ℂ F z w = w

def ray (z y : Pts n) (t : ℂ) := z + t • (y-z)

@[simp] lemma ray_zero (z y : Pts n) : ray z y 0 = z := by simp [ray]

lemma ray_deriv (z y : Pts n) : HasDerivAt (ray z y) (y-z) 0 := by
  have a := (((hasDerivAt_id' (0:ℂ)).smul_const (y-z)).const_add z)
  rw [one_smul] at a
  exact a

lemma Realizes.base (h : Realizes z J F) : Van z J := by simpa only [h.fix] using h.van.self_of_nhds

def Leading (z : Pts n) (J : Ideal (R n)) (F : Pts n → Pts n) (q : ℕ) (p g : R n) :=
  p-g ∈ J ⊔ (m z)^(q+1) ∧ ∀ y, Tendsto (fun t : ℂ => (t^q)⁻¹ * eval (F (ray z y t)) p)
    (𝓝[≠] 0) (𝓝 (eval y g))

lemma leading_one (h : Realizes z J F) {p : R n} (hp : p ∈ m z) :
    ∃ g ∈ m z, Leading z J F 1 p g := by
  have v : eval z p = 0 := hp
  let L := (df z p).comp (fderiv ℂ F z)
  refine ⟨lin z L,by simp [m,RingHom.mem_ker],second h.base (by simp [v]) ?_,?_⟩
  · intro w t
    have e : df z (p-lin z L) = df z p - L := by
      simp only [df,map_sub] at *
      exact ((dev z p).sub (dev z (lin z L))).fderiv.trans (by rw [df_lin]; rfl)
    rw [e,ContinuousLinearMap.sub_apply]
    simp [L,h.id w t]
  · intro y
    have a : HasDerivAt (fun t => F (ray z y t)) (fderiv ℂ F z (y-z)) 0 := by
      have a₀ := (show DifferentiableAt ℂ F (ray z y 0) from by simpa using h.diff).hasFDerivAt.comp_hasDerivAt 0 (ray_deriv z y)
      rw [ray_zero] at a₀
      exact a₀
    have b := (dev (F (ray z y 0)) p).comp_hasDerivAt 0 a
    simpa [v,h.fix,L,Function.comp_def] using hasDerivAt_iff_tendsto_slope_zero.mp b

lemma mixed {a b : ℕ} {p g : R n} (h : p ∈ J ⊔ (m z)^a) (k : g ∈ (m z)^b) :
    p*g ∈ J ⊔ (m z)^(a+b) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  rw [pow_add,add_mul]
  exact Submodule.mem_sup.mpr ⟨_,J.mul_mem_right g hu,_,Ideal.mul_mem_mul hv k,rfl⟩

lemma leading (h : Realizes z J F) (q : ℕ) {p : R n} (hp : p ∈ (m z)^q) :
    ∃ g, Leading z J F q p g := by
  induction q generalizing p with
  | zero =>
    refine ⟨C (eval z p),?_,?_⟩
    · rw [zero_add,pow_one]
      exact (le_sup_right : m z ≤ J ⊔ m z) (by simp [m,RingHom.mem_ker])
    · intro y
      have a := ((evDiff _ p).continuousAt.comp (show ContinuousAt F (ray z y 0)
        from by simpa using h.diff.continuousAt)).comp (ray_deriv z y).continuousAt
      simp only [pow_zero,inv_one,one_mul,eval_C]
      have b := a.tendsto
      simp only [Function.comp_apply,ray_zero,h.fix] at b
      exact b.mono_left nhdsWithin_le_nhds
  | succ q ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      obtain ⟨u,au,l⟩ := ih ha
      obtain ⟨v,hv,bv,r⟩ := leading_one h hb
      refine ⟨u*v,?_,?_⟩
      · have av := mixed au (show v ∈ m z ^ 1 by simpa using hv)
        have ab := mixed bv ha
        rw [show 1+1+q=q+1+1 by omega] at ab
        rw [show a*b-u*v=(a-u)*v+(b-v)*a by ring]
        exact add_mem av ab
      · intro y
        rw [map_mul]
        refine ((l y).mul (r y)).congr' (Eventually.of_forall fun t => ?_)
        simp only [map_mul,pow_one,pow_succ,mul_inv_rev]
        ring
    · rintro a b ⟨u,au,l⟩ ⟨v,bv,r⟩
      refine ⟨u+v,?_,?_⟩
      · rw [show a+b-(u+v)=(a-u)+(b-v) by ring]; exact add_mem au bv
      · intro y
        rw [map_add]
        refine ((l y).add (r y)).congr' (Eventually.of_forall fun t => ?_)
        simp only [map_add,mul_add]

end FrameSyz
end
noncomputable section
namespace FrameSyz
open Set Filter Topology MvPolynomial Module
open scoped ContDiff
abbrev Param (k : ℕ) := Fin k → ℂ
variable {n k : ℕ} {z : Pts n} {J : Ideal (R n)}
structure Chart (z : Pts n) (J : Ideal (R n)) (k : ℕ) where
  S : Param k → Pts n
  L : Pts n →L[ℂ] Param k
  D : Param k →L[ℂ] Pts n
  base : S 0 = z
  analytic : AnalyticAt ℂ S 0
  der : HasFDerivAt S D 0
  near : ∀ᶠ y in 𝓝 0, ContinuousAt S y ∧ Van (S y) J ∧ L (S y - z) = y
  left : ∀ w, tangent z J w → D (L w) = w
  right : ∀ v, L (D v) = v

theorem normalizeWith {g : Param k → Pts n} {a : Param k} (e : g a = z)
    (d : AnalyticAt ℂ g a) (inj : Function.Injective (fderiv ℂ g a))
    (v : ∀ᶠ x in 𝓝 a, Van (g x) J)
    (t : ∀ w, tangent z J w → ∃ x, fderiv ℂ g a x = w)
    (L : Pts n →L[ℂ] Param k) (l : ∀ x, L (fderiv ℂ g a x) = x) :
    ∃ c : Chart z J k, c.L = L ∧ c.D = fderiv ℂ g a := by
  let f := fun x => L (g x - z)
  have c : ContDiffAt ℂ ω f a :=
    ((L.analyticAt _).comp (d.sub analyticAt_const)).contDiffAt
  have d' : HasFDerivAt f (ContinuousLinearEquiv.refl ℂ (Param k) : Param k →L[ℂ] Param k) a := by
    have eq : (ContinuousLinearEquiv.refl ℂ (Param k) : Param k →L[ℂ] Param k)
        = L.comp (fderiv ℂ g a) := ContinuousLinearMap.ext (fun x => (l x).symm)
    rw [eq]
    exact L.hasFDerivAt.comp a (d.differentiableAt.hasFDerivAt.sub_const z)
  have ne : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let r := c.localInverse d' ne
  have f0 : f a = 0 := by simp [f,e]
  have r0 : r 0 = a := by
    rw [← f0]; exact (c.hasStrictFDerivAt' d' ne).eventually_left_inverse.self_of_nhds
  have ar : AnalyticAt ℂ r 0 := by rw [← f0]; exact (c.to_localInverse d' ne).analyticAt
  have dr : HasFDerivAt r (ContinuousLinearMap.id ℂ (Param k)) 0 := by
    rw [← f0]; exact (c.hasStrictFDerivAt' d' ne).to_localInverse.hasFDerivAt
  have dg := d.differentiableAt.hasFDerivAt
  have dg' : HasFDerivAt g (fderiv ℂ g a) (r 0) := by rwa [r0]
  have ag : AnalyticAt ℂ g (r 0) := by rwa [r0]
  refine ⟨⟨g ∘ r,L,fderiv ℂ g a,by simp [r0,e],ag.comp ar,dg'.comp 0 dr,?_,?_,l⟩,rfl,rfl⟩
  · have rr : ∀ᶠ y in 𝓝 0, f (r y) = y := by
      rw [← f0]; exact (c.hasStrictFDerivAt' d' ne).eventually_right_inverse
    have lim : Tendsto r (𝓝 0) (𝓝 a) := by simpa only [r0] using ar.continuousAt.tendsto
    filter_upwards [rr,lim.eventually v,lim.eventually d.eventually_analyticAt,ar.eventually_analyticAt]
      with y hy hv dg dr
    exact ⟨(dg.comp dr).continuousAt,hv,hy⟩
  · intro w h
    obtain ⟨x,rfl⟩ := t w h
    rw [l]

theorem normalize {g : Param k → Pts n} {a : Param k} (e : g a = z)
    (d : AnalyticAt ℂ g a) (inj : Function.Injective (fderiv ℂ g a))
    (v : ∀ᶠ x in 𝓝 a, Van (g x) J)
    (t : ∀ w, tangent z J w → ∃ x, fderiv ℂ g a x = w) : Nonempty (Chart z J k) := by
  obtain ⟨s,b⟩ := (fderiv ℂ g a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  let L := s.toContinuousLinearMap
  have l : ∀ x, L (fderiv ℂ g a x) = x := fun x => DFunLike.congr_fun b x
  obtain ⟨c,_⟩ := normalizeWith e d inj v t L l
  exact ⟨c⟩

end FrameSyz
end
noncomputable section
namespace FrameSyz
open Set Filter Topology MvPolynomial Module
variable {n : ℕ} {z : Pts n} {J : Ideal (R n)} {F : Pts n → Pts n} {p : R n}

lemma infinitesimal (h : Realizes z J F) (h₀ : ∀ᶠ y in 𝓝 z, eval (F y) p = 0) (q : ℕ) :
    p ∈ J ⊔ (m z)^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp ih
    obtain ⟨g,w,l⟩ := leading h q hv
    have eq : g = 0 := by
      apply MvPolynomial.funext; intro y
      rw [map_zero]
      apply tendsto_nhds_unique (l y)
      refine tendsto_const_nhds.congr' ?_
      have a : Tendsto (ray z y) (𝓝[≠] 0) (𝓝 z) := by
        simpa only [ray_zero] using (ray_deriv z y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [a.eventually h₀,a.eventually h.van] with t i j
      have b : eval (F (ray z y t)) u = 0 := j hu
      rw [← e,map_add,b,zero_add] at i
      rw [i,mul_zero]
    rw [eq,sub_zero] at w
    rw [← e]
    exact add_mem ((le_sup_left : J ≤ J ⊔ (m z)^(q+1)) hu) w

lemma clear_inf (h : ∀ q : ℕ, p ∈ J ⊔ (m z)^q) : ∃ c, eval z c ≠ 0 ∧ c*p ∈ J := by
  let π := Ideal.Quotient.mk J
  have m' : π p ∈ ⨅ i : ℕ, (m z)^i • (⊤ : Submodule (R n) (R n ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (h i)
    have q : π u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
    rw [map_add,q,zero_add]
    have a : v • (1 : R n ⧸ J) = π v := by change π v * 1 = _; rw [mul_one]
    rw [← a]
    exact Submodule.smul_mem_smul hv Submodule.mem_top
  obtain ⟨r,e⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (m z) (π p)).mp m'
  have er : eval z r = 0 := r.2
  refine ⟨1-r,by simp [er],Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change π (1-r.val) * π p = 0
  change π r.val * π p = π p at e
  rw [map_sub,map_one,sub_mul,one_mul,e,sub_self]

theorem realize_local (h : Realizes z J F) (h₀ : ∀ᶠ y in 𝓝 z, eval (F y) p = 0) :
    ∃ c, eval z c ≠ 0 ∧ c*p ∈ J := clear_inf (infinitesimal h h₀)

end FrameSyz
end
noncomputable section
namespace FrameSyz
open Set Filter Topology MvPolynomial Module
variable {n k : ℕ} {z : Pts n} {J : Ideal (R n)}
def mask (I : Finset (Fin k)) : Param k →L[ℂ] Param k :=
  ContinuousLinearMap.pi fun i => if i ∈ I then 0 else ContinuousLinearMap.proj i

@[simp] lemma mask_at (I : Finset (Fin k)) (v : Param k) (i) :
    mask I v i = if i ∈ I then 0 else v i := by
  by_cases h : i ∈ I <;> simp [mask,h]

namespace Chart
variable (c : Chart z J k)
def coord (i : Fin k) : R n := lin z ((ContinuousLinearMap.proj i).comp c.L)
def cut (I : Finset (Fin k)) : Ideal (R n) := J ⊔ Ideal.span (c.coord '' (I : Set (Fin k)))
def proj (I : Finset (Fin k)) (y : Pts n) := c.S (mask I (c.L (y-z)))

@[simp] theorem cut_empty : c.cut ∅ = J := by simp [cut]
lemma cut_in (I : Finset (Fin k)) : J ≤ c.cut I := le_sup_left
lemma coord_in {I : Finset (Fin k)} {i} (hi : i ∈ I) : c.coord i ∈ c.cut I :=
  (le_sup_right : Ideal.span (c.coord '' (I : Set (Fin k))) ≤ c.cut I) (Ideal.subset_span ⟨i,hi,rfl⟩)

lemma cut_more (I : Finset (Fin k)) (i) :
    c.cut (insert i I) = c.cut I ⊔ Ideal.span {c.coord i} := by
  simp [cut,Set.image_insert_eq,Ideal.span_insert,sup_assoc,sup_comm,sup_left_comm]

lemma cut_van {I : Finset (Fin k)} {y : Param k} (v : Van (c.S y) J)
    (e : c.L (c.S y - z) = y) (hy : ∀ i ∈ I, y i = 0) : Van (c.S y) (c.cut I) := by
  refine sup_le v (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,hi,rfl⟩
  simpa [RingHom.mem_ker,coord,e] using hy i hi

lemma cut_tan {I : Finset (Fin k)} {w : Pts n} (t : tangent z (c.cut I) w) :
    mask I (c.L w) = c.L w := by
  funext i
  by_cases hi : i ∈ I
  · have a := t _ (c.coord_in hi)
    simpa [coord,hi] using a.symm
  simp [hi]

lemma lim (I : Finset (Fin k)) : Tendsto (fun y => mask I (c.L (y-z))) (𝓝 z) (𝓝 0) := by
  have h : ContinuousAt (fun y => mask I (c.L (y-z))) z := by fun_prop
  simpa using h.tendsto

lemma realizes (I : Finset (Fin k)) : Realizes z (c.cut I) (c.proj I) := by
  let A := (mask I).comp c.L
  have d : HasFDerivAt (fun y => A (y-z)) A z :=
    A.hasFDerivAt.comp z ((hasFDerivAt_id _).sub_const z)
  have d' : HasFDerivAt c.S c.D (A (z-z)) := by simpa using c.der
  have h : HasFDerivAt (c.proj I) (c.D.comp A) z := d'.comp z d
  refine ⟨by simp [proj,c.base],h.differentiableAt,?_,?_⟩
  · filter_upwards [(c.lim I).eventually c.near] with y hy
    exact c.cut_van hy.2.1 hy.2.2 (fun i hi => by simp [hi])
  · intro w t
    rw [h.fderiv]
    change c.D (mask I (c.L w)) = _
    rw [c.cut_tan t,c.left w (fun f hf => t _ (c.cut_in I hf))]

end Chart
end FrameSyz
end
noncomputable section
namespace FrameSyz
open Set Filter Topology MvPolynomial Module
variable {n k : ℕ} {z : Pts n} {J : Ideal (R n)}
namespace Chart
variable (c : Chart z J k)

lemma reg {I : Finset (Fin k)} {i : Fin k} (hi : i ∉ I) : Reg z (c.cut I) (c.coord i) := by
  intro p hp
  apply realize_local (c.realizes I)
  filter_upwards [(c.lim I).eventually c.near.eventually_nhds] with x hx
  let u := mask I (c.L (x-z))
  have cv : ContinuousAt c.S u := hx.self_of_nhds.1
  by_contra hne
  let v := fun t : ℂ => u + t • (Pi.single i 1 : Param k)
  have v0 : v 0 = u := by simp [v]
  have l : Tendsto v (𝓝 0) (𝓝 u) := by
    have a : ContinuousAt v 0 := by unfold v; fun_prop
    simpa only [v0] using a.tendsto
  have q : ∀ᶠ t in 𝓝 0, eval (c.S (v t)) p ≠ 0 :=
    l.eventually (((evDiff _ p).continuousAt.comp cv).eventually_ne hne)
  have u' : ∀ᶠ t in 𝓝 0, u i + t = 0 := by
    filter_upwards [q,l.eventually hx] with t ht hv
    have hz := c.cut_van (I:=I) hv.2.1 hv.2.2 (by
      intro j hj
      have ij : i ≠ j := by rintro rfl; contradiction
      simp [v,u,hj,Pi.single_apply,ij])
    have e : eval (c.S (v t)) (c.coord i * p) = 0 := hz hp
    have y := (mul_eq_zero.mp ((map_mul _ _ _).symm.trans e)).resolve_right ht
    simpa [coord,hv.2.2,v] using y
  have ui : u i = 0 := by simpa using u'.self_of_nhds
  obtain ⟨t,ht,h⟩ := ((u'.filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))).and
    self_mem_nhdsWithin).exists
  exact h (by simpa [ui] using ht)

lemma flag (I : Finset (Fin k)) : Flag z (c.cut I) (k-I.card) := by
  by_cases h : I = Finset.univ
  · subst I
    rw [Finset.card_univ,Fintype.card_fin,Nat.sub_self]
    refine .stop (c.realizes _).base ?_
    intro p e
    apply realize_local (c.realizes _)
    have q : ∀ y : Param k, mask Finset.univ y = 0 := fun y => by ext; simp
    exact Eventually.of_forall (fun y => by simp [proj,q,c.base,e])
  · obtain ⟨i,hi⟩ : ∃ i, i ∉ I := by by_contra! a; exact h (Finset.eq_univ_of_forall a)
    have l : I.card < k := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h)
    have t := flag (insert i I)
    rw [c.cut_more] at t
    rw [show k-I.card = k-(insert i I : Finset _).card+1 by
      rw [Finset.card_insert_of_notMem hi]; omega]
    exact Flag.step (c.reg hi) t
termination_by k-I.card
decreasing_by rw [Finset.card_insert_of_notMem hi]; omega

end Chart

theorem regular_of_chart (c : Chart z J k) : Flag z J k := by
  simpa using c.flag ∅

end FrameSyz
end
end

section
noncomputable section
namespace DiskThin
open OMA.S_wp_hodge_conjecture Set LocalCap
variable {E : Type} [MetricSpace E] {X K L : Set E} {j : ℕ}

lemma minimal_carrier {c : Chain j E} (ck : IsCompact K) (h : ¬ Van X K c) :
    ∃ B ⊆ K, IsCompact B ∧ ¬ Van X B c ∧
    ∀ D ⊆ B, IsCompact D → D ≠ B → Van X D c := by
  let S : Set (Set E) := {D | IsCompact D ∧ ¬ Van X D c}
  have z : ∀ A ⊆ S, IsChain (· ⊆ ·) A → A.Nonempty →
      ∃ B ∈ S, ∀ D ∈ A, B ⊆ D := by
    intro A ha chain n
    let f (D : A) : Set E := D.val
    haveI : Nonempty A := n.to_subtype
    have cf (D : A) : IsClosed (f D) := (ha D.property).1.isClosed
    refine ⟨⋂ i, f i,⟨?_,?_⟩,fun D hD => iInter_subset f ⟨D,hD⟩⟩
    · obtain ⟨D,hD⟩ := n
      exact (ha hD).1.of_isClosed_subset (isClosed_iInter cf) (iInter_subset f ⟨D,hD⟩)
    rintro ⟨w,hw,u⟩
    have d : Directed (· ⊇ ·) f := by
      intro i k
      rcases chain.total i.property k.property with h|h
      · exact ⟨i,Subset.rfl,h⟩
      · exact ⟨k,h,Subset.rfl⟩
    obtain ⟨D,hD⟩ := (compact_carrier _).elim_directed_family_closed f cf
      (by simpa only [Set.disjoint_iff_inter_eq_empty] using
        (subset_compl_iff_disjoint_right.mp u.carrier_sub)) d
    exact (ha D.property).2 ⟨w,hw,(on_carrier _).mono
      (subset_compl_iff_disjoint_right.mpr (by
        simpa only [Set.disjoint_iff_inter_eq_empty] using hD))⟩
  obtain ⟨B,b,bc,bm⟩ := zorn_superset_nonempty S z K ⟨ck,h⟩
  refine ⟨B,b,bc.1,bc.2,fun D s cd ne => ?_⟩
  by_contra nv
  exact ne (Subset.antisymm s (bm (show D ∈ S from ⟨cd,nv⟩) s))
end DiskThin
end
end

section
noncomputable section
namespace DiskThin
open OMA.S_wp_hodge_conjecture Set LocalCap TopologicalSpace
variable {E I : Type} [MetricSpace E] {X K L : Set E} {j m : ℕ} {g : I → E → ℝ}

def proj (g : I → E → ℝ) (u : Fin m → I) (x : E) : Fin m → ℝ := fun i => g (u i) x

/-- Every coordinate projection to m dimensions has empty interior.
Useful for lower-dimensional supports. -/
def Thin (g : I → E → ℝ) (m : ℕ) (K : Set E) : Prop :=
  ∀ u : Fin m → I, ∀ D : Set (Fin m → ℝ), IsOpen D → D.Nonempty → ¬ D ⊆ proj g u '' K

lemma Thin.mono (h : Thin g m K) (s : L ⊆ K) : Thin g m L :=
  fun u D o n b => h u D o n (b.trans (image_mono s))

lemma Thin.empty (h : Thin g 0 K) : K = ∅ := by
  by_contra he
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  exact h Fin.elim0 univ isOpen_univ univ_nonempty
    (fun _ _ => ⟨x,hx,funext fun i => Fin.elim0 i⟩)

lemma Thin.slice [Countable I] (hg : ∀ i, Continuous (g i)) (ck : IsCompact K)
    (h : Thin g (m+1) K) (i : I) {a b : ℝ} (ab : a < b) :
    ∃ t ∈ Ioo a b, Thin g m (K ∩ g i ⁻¹' {t}) := by
  let Z := Fin m → ℝ
  obtain ⟨B,cb,empty,basis⟩ := exists_countable_basis (Fin m → ℝ)
  letI : Countable B := cb.to_subtype
  let W (u : Fin m → I) := (fun x => (g i x, proj g u x)) '' K
  have cw (u : Fin m → I) : IsClosed (W u) :=
    (ck.image ((hg i).prodMk (continuous_pi fun j => hg (u j)))).isClosed
  let bad (p : (Fin m → I) × B) : Set ℝ := {t | ∀ y ∈ p.2.val, (t,y) ∈ W p.1}
  have cl (p : (Fin m → I) × B) : IsClosed (bad p) := by
    have e : bad p = ⋂ y ∈ p.2.val, (fun t => (t,y)) ⁻¹' W p.1 := by ext; simp [bad]
    rw [e]
    exact isClosed_biInter fun _ _ => (cw _).preimage (continuous_id.prodMk continuous_const)
  have de (p : (Fin m → I) × B) : Dense (bad p)ᶜ := by
    rw [dense_iff_inter_open]
    intro U o n
    by_contra hn
    have sub : U ⊆ bad p := fun x hx => by
      by_contra h'
      exact hn ⟨x,hx,h'⟩
    let D := (fun f : Fin (m+1) → ℝ => (f 0,fun j : Fin m => f j.succ)) ⁻¹' (U ×ˢ p.2.val)
    have op : IsOpen D :=
      (o.prod (basis.isOpen p.2.property)).preimage ((continuous_apply 0).prodMk
        (continuous_pi fun j => continuous_apply j.succ))
    obtain ⟨t,ht⟩ := n
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr (show p.2.val ≠ ∅ from
      fun e => empty (e ▸ p.2.property))
    have ne : D.Nonempty := by
      refine ⟨Fin.cons t y,ht,?_⟩
      simpa using hy
    apply h (Fin.cons i p.1) D op ne
    intro f hf
    obtain ⟨x,hx,hxy⟩ := sub hf.1 _ hf.2
    refine ⟨x,hx,?_⟩
    funext j
    cases j using Fin.cases with
    | zero => exact congrArg Prod.fst hxy
    | succ j =>
      simp only [proj,Fin.cons_succ]
      exact congrFun (congrArg Prod.snd hxy) j
  obtain ⟨t,ht,u⟩ := (dense_iInter_of_isOpen (fun p => (cl p).isOpen_compl) de).inter_open_nonempty
    (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr ab)
  refine ⟨t,ht,?_⟩
  intro f D o n s
  obtain ⟨y,hy⟩ := n
  obtain ⟨V,hv,_,v⟩ := basis.exists_subset_of_mem_open hy o
  apply mem_iInter.mp u (f,⟨V,hv⟩)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := s (v hy)
  exact ⟨x,hx.1,Prod.ext hx.2 rfl⟩
end DiskThin
end
end

section
noncomputable section
namespace DiskThin
open OMA.S_wp_hodge_conjecture Set LocalCap TopologicalSpace
variable {E I : Type} [MetricSpace E] {X K L : Set E} {j m N : ℕ} {g : I → E → ℝ}

/-- In an N-manifold, a compact support with no m-dimensional coordinate interior
is invisible to relative chains of degree N-m. The coordinates are allowed to be
an arbitrary countable point-separating family of continuous functions. -/
theorem Thin.triv [Zero E] [Countable I] (hg : ∀ i, Continuous (g i))
    (sep : ∀ x y, x ≠ y → ∃ i, g i x ≠ g i y)
    (atlas : Atlas X N) (ck : IsCompact K) (s : K ⊆ X)
    (e : j+1+m=N) (h : Thin g m K) : TrivAt X K j := by
  induction m generalizing j K with
  | zero =>
    rw [h.empty]
    exact fun c _ => Van.empty X c
  | succ m ih =>
    intro c hc
    by_contra bad
    obtain ⟨B,b,cb,nb,minimal⟩ := minimal_carrier ck bad
    obtain ⟨x,hx⟩ : B.Nonempty := nonempty_iff_ne_empty.mpr (by
      intro he; rw [he] at nb; exact nb (Van.empty X c))
    have pair : ∃ x ∈ B, ∃ y ∈ B, ∃ i, g i x < g i y := by
      by_cases hsingle : B = {x}
      · apply False.elim
        apply nb
        have hs := (atlas.point (s (b hx))).off j (by omega)
        rw [← hsingle] at hs
        exact hs c (hc.restrict b)
      obtain ⟨y,hy,ne⟩ : ∃ y ∈ B, x ≠ y := by
        by_contra! fail
        exact hsingle (Subset.antisymm (fun y hy => (fail y hy).symm) (singleton_subset_iff.mpr hx))
      obtain ⟨i,hi⟩ := sep x y ne
      rcases hi.lt_or_gt with h|h
      · exact ⟨x,hx,y,hy,i,h⟩
      · exact ⟨y,hy,x,hx,i,h⟩
    obtain ⟨x,hx,y,hy,i,hxy⟩ := pair
    obtain ⟨t,⟨xt,ty⟩,small⟩ := (h.mono b).slice hg cb i hxy
    let L := B ∩ g i ⁻¹' Iic t
    let R := B ∩ g i ⁻¹' Ici t
    have cl : IsCompact L := cb.inter_right (isClosed_Iic.preimage (hg i))
    have cr : IsCompact R := cb.inter_right (isClosed_Ici.preimage (hg i))
    have vl : Van X L c := minimal L inter_subset_left cl (fun f => ty.not_ge
      (show y ∈ L from f.symm ▸ hy).2)
    have vr : Van X R c := minimal R inter_subset_left cr (fun f => xt.not_ge
      (show x ∈ R from f.symm ▸ hx).2)
    have sm : Thin g m (L ∩ R) :=
      small.mono (fun _ z => ⟨z.1.1,le_antisymm z.1.2 z.2.2⟩)
    have tr : TrivAt X (L ∩ R) (j+1) := ih (cl.inter_right cr.isClosed)
      (fun _ z => s (b z.1.1)) (by omega) sm
    apply nb
    apply (Van.union_of_triv cl.isClosed cr.isClosed tr hc.inside vl vr).restrict
    intro z hz
    exact (le_total (g i z) t).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)
end DiskThin
end
end

section
noncomputable section
namespace DiskThin
open OMA.S_wp_hodge_conjecture Set LocalCap Module Metric
open scoped ENNReal Topology
variable {n d m k N : ℕ} {X K : Set (HSpace n)}

abbrev Ix (n : ℕ) := (Fin (n+1) × Fin (n+1)) × Bool

def coord (i : Ix n) (x : HSpace n) := if i.2 then (x i.1).re else (x i.1).im

lemma coord_diff (i : Ix n) : Differentiable ℝ (coord i) := by
  unfold coord
  cases e : i.2
  · exact Complex.imCLM.differentiable.comp (differentiable_apply _)
  · exact Complex.reCLM.differentiable.comp (differentiable_apply _)

lemma coord_sep (x y : HSpace n) (ne : x ≠ y) : ∃ i, coord i x ≠ coord i y := by
  by_contra! e
  exact ne (funext fun i => Complex.ext (e (i,true)) (e (i,false)))

/-- A countable cover by sets of bounded local slope suffices, even when
the original derivative has no continuity assumption. -/
lemma slope_image {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (h : DifferentiableOn ℝ f s) :
    dimH (f '' s) ≤ dimH s := by
  let P (n : ℕ) := {x ∈ s | ∀ y ∈ s, dist y x < ((n:ℝ)+1)⁻¹ →
    dist (f y) (f x) ≤ n * dist y x}
  have cover : s ⊆ ⋃ n, P n := by
    intro x hx
    obtain ⟨C,b⟩ := (h x hx).isBigO_sub.bound
    simp only [← dist_eq_norm, Metric.nhdsWithin_basis_ball.eventually_iff] at b
    obtain ⟨r,hr,e⟩ := b
    obtain ⟨n,hn⟩ := exists_nat_gt (max C r⁻¹)
    have a := (le_max_left _ _).trans_lt hn
    have b' := (le_max_right _ _).trans_lt hn
    have small : ((n:ℝ)+1)⁻¹ < r := by
      rw [inv_lt_comm₀ (by positivity) hr]
      linarith
    refine mem_iUnion.mpr ⟨n,hx,fun y hy d => ?_⟩
    exact (e ⟨mem_ball.mpr (d.trans small),hy⟩).trans
      (mul_le_mul_of_nonneg_right a.le dist_nonneg)
  apply (dimH_mono (image_mono cover)).trans
  rw [image_iUnion,dimH_iUnion]
  refine iSup_le fun n => le_trans ?_ (dimH_mono (show P n ⊆ s from fun _ x => x.1))
  apply dimH_image_le_of_locally_lipschitzOn
  intro x _
  let r := ((n:ℝ)+1)⁻¹ / 2
  refine ⟨n,P n ∩ ball x r,inter_mem_nhdsWithin _ (ball_mem_nhds x (show 0 < r by unfold r; positivity)),?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  simp only [NNReal.coe_natCast]
  exact hz.1.2 y hy.1.1 (by
    have a := mem_ball.mp hy.2
    have b := mem_ball.mp hz.2
    unfold r at a b
    linarith [dist_triangle_right y z x])

lemma thin_dim (small : dimH K < m) : Thin coord m K := by
  intro u D o n s
  have df : Differentiable ℝ (proj coord u) := differentiable_pi.mpr fun i => coord_diff _
  have lt := (dimH_mono s).trans_lt ((slope_image df.differentiableOn).trans_lt small)
  rw [Real.dimH_of_nonempty_interior (by rwa [o.interior_eq]),finrank_pi,Fintype.card_fin] at lt
  exact lt_irrefl _ lt

lemma triv_dim (atlas : Atlas X N) (ck : IsCompact K) (s : K ⊆ X)
    (e : k+1+m=N) (small : dimH K < m) : TrivAt X K k :=
  (thin_dim small).triv (fun i => (coord_diff i).continuous) coord_sep atlas ck s e

def Projections (Z : Set (HSpace m)) (F : C(HSpace m,HSpace n)) : Prop :=
  ∃ S : Set (Fin (n+1) → Fin (m+1)),
    ∀ z : HChartSpace (m+1), z ≠ 0 → projPt z ∈ Z →
      (∃ l ∈ S, z ∘ l ≠ 0) ∧ ∀ l ∈ S, z ∘ l ≠ 0 → projPt (z ∘ l) = F (projPt z)

variable {Z : Set (HSpace m)} {F : C(HSpace m,HSpace n)} {g : HChartSpace d → HChartSpace (m+1)}
  {U : Set (HChartSpace d)}

lemma projection_diff (p : Projections Z F) (h : HolLiftInto Z U g) :
    DifferentiableOn ℝ (fun t => F (projPt (g t))) U := by
  obtain ⟨S,s⟩ := p
  intro t ht
  obtain ⟨nz,im⟩ := h.2.2 t ht
  obtain ⟨⟨l,hl,n⟩,e⟩ := s _ nz im
  let f := fun x => g x ∘ l
  have d : DifferentiableAt ℂ f t := differentiableAt_pi.mpr fun i =>
    (differentiableAt_apply _ _).comp _ (h.2.1.differentiableAt (h.1.mem_nhds ht))
  have df : DifferentiableAt ℝ (projPt ∘ f) t :=
    (proj_diff n).comp t (d.restrictScalars ℝ)
  apply DifferentiableAt.differentiableWithinAt
  apply df.congr_of_eventuallyEq
  filter_upwards [h.1.mem_nhds ht,d.continuousAt.eventually_ne n] with x hx ng
  exact ((s _ (h.2.2 x hx).1 (h.2.2 x hx).2).2 l hl ng).symm

lemma image_dim (p : Projections Z F) (sm : SmoothProj m d Z) :
    dimH (F '' Z) ≤ ↑(2*d : ℕ) := by
  choose! U V g h hg op hit eq _ _ _ using sm.2.2
  obtain ⟨I,c⟩ := (projective_compact sm.1).elim_finite_subcover
    (fun i : Z => V i) (fun i => op i i.property)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hit x hx⟩)
  let W := fun i : I => (fun t => F (projPt (g i.val.val t))) '' U i.val.val
  have s : F '' Z ⊆ ⋃ i, W i := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (c hx)
    obtain ⟨t,ht,rfl⟩ := (eq i i.property).symm ▸ (show x ∈ Z ∩ V i from ⟨hx,hxi⟩)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,t,ht,rfl⟩
  apply (dimH_mono s).trans
  rw [dimH_iUnion]
  refine iSup_le fun i => (slope_image (projection_diff p (hg i.val i.val.property))).trans ?_
  apply (dimH_mono (subset_univ _)).trans
  rw [Real.dimH_univ_eq_finrank,finrank_pi_fintype]
  simp [Complex.finrank_real_complex,Nat.mul_comm]
end DiskThin
end
end

section
noncomputable section
/- Projective row certificate and elimination from the public OMA Hodge R3 finite-source proof. -/
namespace SupportLiftBase

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set
open scoped BigOperators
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

end Projective
end SupportLiftBase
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

end Avoidance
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
end SupportDimension
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture SupportDimension SupportDimension.Facts Set Module Filter Topology
variable {m n : ℕ} {Z : Set (HSpace m)} {F : C(HSpace m,HSpace n)}

lemma image_alg (p : DiskThin.Projections Z F) (h : ProjAlg m Z) : ProjAlg n (F '' Z) := by
  obtain ⟨S,q⟩ := p
  let e := fun l : S => l.val
  have cover (z) (hz : z ∈ coneOf Z) : ∃ l i, z (e l i) ≠ 0 := by
    obtain ⟨l,hl,n⟩ := (q z hz.1 hz.2).1
    obtain ⟨i,v⟩ := Function.ne_iff.mp n
    exact ⟨⟨l,hl⟩,i,v⟩
  suffices F '' Z = projectRows Z e by rw [this]; exact algebraic_projectRows h e
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨A,a,z⟩ := h
    obtain ⟨u,nu,rfl,_⟩ := (z x).mp hx
    obtain ⟨⟨l,hl,t⟩,g⟩ := q _ nu hx
    refine ⟨u ∘ l,t,g _ hl t,u,⟨nu,hx⟩,?_⟩
    intro j b c
    by_cases nv : u ∘ e j = 0
    · have u0 (i) : u (e j i) = 0 := congrFun nv i
      rw [u0,u0,mul_zero,mul_zero,sub_zero]
    obtain ⟨scalar,_,eq⟩ := exists_smul_of_projPt_eq nv t ((g _ j.property nv).trans (g _ hl t).symm)
    have u0 (i) : u (e j i) = scalar * (u ∘ l) i := congrFun eq i
    rw [u0,u0]
    ring
  rintro ⟨v,hv,rfl,b⟩
  obtain ⟨z,hz,x,_,r⟩ := factor_fibre cover hv b
  obtain ⟨l,hl,n⟩ := (q z hz.1 hz.2).1
  have e' : z ∘ l = x ⟨l,hl⟩ • v := funext fun i => r ⟨l,hl⟩ i
  have ne : x ⟨l,hl⟩ ≠ 0 := by intro c; rw [c,zero_smul] at e'; exact n e'
  exact ⟨_,hz.2,((q z hz.1 hz.2).2 _ hl n).symm.trans
    ((congrArg projPt e').trans (SupportLiftBase.projPt_smul v ne))⟩
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open Set Module Filter Topology RouteEight.Nets Metric
open scoped ContDiff
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] {x : E} {f : E → T} {X : Set E}

lemma ker_thin (L : E →L[ℂ] ℂ) (v : E) (hv : L v = 1) :
    Thin (2*finrank ℂ E - 2) (LinearMap.ker L.toLinearMap : Set E) := by
  let W := LinearMap.ker L.toLinearMap
  have rank : finrank ℝ W = 2*finrank ℂ E - 2 := by
    have surj : Function.Surjective L.toLinearMap := by
      intro c
      refine ⟨c • v,?_⟩
      change L (c • v) = c
      rw [map_smul,hv,smul_eq_mul,mul_one]
    have d := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top_of_surjective _ surj,finrank_top,finrank_self] at d
    rw [← finrank_mul_finrank ℝ ℂ W,Complex.finrank_real_complex]
    unfold W
    omega
  rw [← rank]
  apply ((thin_space W).smooth (f:=W.subtypeL) (𝕂:=ℂ)
    (fun _ _ => W.subtypeL.contDiff.contDiffAt)).mono
  exact fun y hy => ⟨⟨y,hy⟩,mem_univ _,rfl⟩

set_option maxHeartbeats 1000000 in
lemma regular_thin (h : ∀ t ∈ X, ContDiffAt ℂ 1 f t ∧ f t = 0 ∧ fderiv ℂ f t ≠ 0) :
    Thin (2*finrank ℂ E - 2) X := by
  apply thin_local
  intro x hx
  obtain ⟨d,z,ne⟩ := h x hx
  obtain ⟨u,hu⟩ : ∃ u, fderiv ℂ f x u ≠ 0 := by
    by_contra! hn
    exact ne (ContinuousLinearMap.ext hn)
  obtain ⟨l,hl⟩ := SeparatingDual.exists_ne_zero (R:=ℂ) hu
  let L := l.comp (fderiv ℂ f x)
  let v := (L u)⁻¹ • u
  have hv : L v = 1 := by
    exact (map_smul L _ u).trans (inv_mul_cancel₀ hl)
  let g := fun y => y + (l (f y) - L y) • v
  have dg : ContDiffAt ℂ 1 g x := contDiffAt_id.add
    (((l.contDiff.contDiffAt.comp x d).sub L.contDiff.contDiffAt).smul contDiffAt_const)
  have eq : fderiv ℂ g x = ContinuousLinearMap.id ℂ E := by
    have a : HasFDerivAt (fun y => l (f y)) L x := l.hasFDerivAt.comp x
      (d.differentiableAt one_ne_zero).hasFDerivAt
    have e := ((hasFDerivAt_id x).add ((a.sub L.hasFDerivAt).smul_const v)).fderiv
    simp at e; exact e
  have inj : Function.Injective (fderiv ℂ g x) := by rw [eq]; exact Function.injective_id
  obtain ⟨V,o,c,p,b⟩ := local_lower dg inj
  have sub : g '' (X ∩ V) ⊆ (LinearMap.ker L.toLinearMap : Set E) := by
    rintro _ ⟨y,hy,rfl⟩
    change L (y + (l (f y) - L y) • v) = 0
    rw [map_add,map_smul,hv,smul_eq_mul,mul_one,(h y hy.1).2.1,map_zero]
    abel
  have t := (ker_thin L v hv).mono sub
  refine ⟨V,o,?_⟩
  have q : Thin (2*finrank ℂ E - 2) (id '' (X ∩ V)) :=
    t.transport (g:=id) p (fun y hy z hz => b y hy.2 z hz.2)
  simpa using q
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open Set Module Filter Topology RouteEight.Nets Metric
open scoped ContDiff
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [CompleteSpace T]
    {x : E} {f : E → T}

lemma flat (a : AnalyticAt ℂ f x) (hz : ∀ n, iteratedFDeriv ℂ n f x = 0) :
    f =ᶠ[𝓝 x] 0 := by
  obtain ⟨p,r,h⟩ := a
  filter_upwards [eball_mem_nhds x h.r_pos] with y hy
  have hs := h.hasSum (y:=y-x) (by simpa [mem_eball,edist_eq_enorm_sub] using hy)
  rw [add_sub_cancel] at hs
  have zero (n : ℕ) : p n (fun _ => y-x) = 0 := by
    have e := h.iteratedFDeriv_eq_sum_of_completeSpace (n:=n) (fun _ => y-x)
    rw [hz,ContinuousMultilinearMap.zero_apply,Finset.sum_const] at e
    rw [← Nat.cast_smul_eq_nsmul ℂ] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (by simp)
  simp only [zero] at hs
  exact hs.unique hasSum_zero

lemma order (a : AnalyticAt ℂ f x) (z : f x = 0) (nz : ¬ f =ᶠ[𝓝 x] 0) :
    ∃ n, iteratedFDeriv ℂ n f x = 0 ∧ fderiv ℂ (iteratedFDeriv ℂ n f) x ≠ 0 := by
  by_contra! hn
  apply nz
  apply flat a
  intro n
  induction n with
  | zero => ext m; simp only [iteratedFDeriv_zero_apply,z,ContinuousMultilinearMap.zero_apply]
  | succ n ih =>
    ext m
    rw [iteratedFDeriv_succ_apply_left,hn n ih]
    rfl
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open Set Module Filter Topology RouteEight.Nets Metric
open scoped ContDiff
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [CompleteSpace T]
    {x : E} {f : E → T} {X : Set E}

lemma zero_thin (h : ∀ t ∈ X, AnalyticAt ℂ f t ∧ f t = 0 ∧ ¬ f =ᶠ[𝓝 t] 0) :
    Thin (2*finrank ℂ E - 2) X := by
  let S := fun n => {t ∈ X | iteratedFDeriv ℂ n f t = 0 ∧ fderiv ℂ (iteratedFDeriv ℂ n f) t ≠ 0}
  have q (n) : Thin (2*finrank ℂ E - 2) (S n) := by
    apply regular_thin (f:=iteratedFDeriv ℂ n f)
    intro t ht
    have cd : ContDiffAt ℂ ω f t := (h t ht.1).1.contDiffAt
    exact ⟨cd.iteratedFDeriv_right (by exact le_top),ht.2⟩
  apply (thin_union S q).mono
  intro t ht
  obtain ⟨a,z,nz⟩ := h t ht
  obtain ⟨n,e⟩ := order a z nz
  exact mem_iUnion.mpr ⟨n,ht,e⟩
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture Set Module Filter Topology Metric RouteEight.Nets
open scoped ContDiff
variable {n k : ℕ} {U : Set (HChartSpace k)} {x : HChartSpace k}
    {f : HChartSpace k → HChartSpace k} {g : HChartSpace k → HChartSpace n}

def jac (f : HChartSpace k → HChartSpace k) (x : HChartSpace k) : ℂ :=
  (fderiv ℂ f x).toLinearMap.det

lemma jac_analytic (h : AnalyticAt ℂ f x) : AnalyticAt ℂ (jac f) x := by
  unfold jac
  simp_rw [← LinearMap.det_toMatrix',Matrix.det_apply',LinearMap.toMatrix'_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  exact (analyticAt_pi_iff.mp (((ContinuousLinearMap.apply ℂ (HChartSpace k))
    (Pi.single i 1)).analyticAt _ |>.comp h.fderiv)) (σ i)

lemma jac_zero : jac f x = 0 ↔ ¬ Function.Injective (fderiv ℂ f x) := by
  rw [jac,LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
  rfl

lemma project_inj (d : DifferentiableAt ℂ g x) (h : Function.Injective (fderiv ℂ g x)) :
    ∃ L : HChartSpace n →L[ℂ] HChartSpace k, jac (L ∘ g) x ≠ 0 := by
  obtain ⟨s,e⟩ := (fderiv ℂ g x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let L := s.toContinuousLinearMap
  refine ⟨L,fun z => jac_zero.mp z ?_⟩
  rw [(L.hasFDerivAt.comp x d.hasFDerivAt).fderiv]
  exact (show Function.Injective (s.comp (fderiv ℂ g x).toLinearMap) by
    rw [e]; exact Function.injective_id)

lemma project_bad (d : DifferentiableAt ℂ g x) (h : ¬ Function.Injective (fderiv ℂ g x))
    (L : HChartSpace n →L[ℂ] HChartSpace k) : jac (L ∘ g) x = 0 := by
  apply jac_zero.mpr
  rw [(L.hasFDerivAt.comp x d.hasFDerivAt).fderiv]
  exact fun j => h (fun _ _ e => j (congrArg L e))

lemma critical (a : AnalyticOnNhd ℂ g U) (p : IsPreconnected U) (t : x ∈ U)
    (h : Function.Injective (fderiv ℂ g x)) :
    Thin (2*k - 2) {y ∈ U | ¬ Function.Injective (fderiv ℂ g y)} := by
  obtain ⟨L,v⟩ := project_inj (a x t).differentiableAt h
  have j : AnalyticOnNhd ℂ (jac (L ∘ g)) U := fun y hy =>
    jac_analytic ((L.analyticAt _).comp (a y hy))
  have e : finrank ℂ (HChartSpace k) = k := by simp [HChartSpace]
  have q := zero_thin (f:=jac (L ∘ g))
    (X:={y ∈ U | ¬ Function.Injective (fderiv ℂ g y)})
  rw [e] at q
  apply q
  rintro y ⟨hy,b⟩
  refine ⟨j _ hy,project_bad (a y hy).differentiableAt b L,?_⟩
  intro e
  exact v (j.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) p hy e t)
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open Set Module Filter Topology RouteEight.Nets Metric
open scoped Convex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A U : Set E} {x y : E} {j : ℕ}

def cone (x : E) (A : Set E) : Set E :=
  (fun p : E × ℝ => x + p.2 • (p.1-x)) '' (A ×ˢ univ)

lemma avoid (hx : x ∉ A) (hy : y ∉ cone x A) :
    segment ℝ x y ⊆ Aᶜ := by
  rw [segment_eq_image']
  rintro _ ⟨t,ht,rfl⟩ hit
  by_cases b : t = 0
  · simp [b] at hit; exact hx hit
  apply hy
  refine ⟨(_,t⁻¹),⟨hit,mem_univ _⟩,?_⟩
  dsimp
  rw [add_sub_cancel_left,inv_smul_smul₀ b,add_sub_cancel]

lemma cone_dim (h : Thin j A) (x : E) (d : j+1 < finrank ℝ E) :
    dimH (cone x A) < finrank ℝ E := by
  have t : Thin 1 (univ : Set ℝ) := by simpa using thin_space ℝ
  have q : Thin (j+1) (cone x A) := (h.product t).smooth (𝕂:=ℝ)
    (f:=fun p : E × ℝ => x + p.2 • (p.1-x)) (by intro p hp; fun_prop)
  exact q.dim.trans_lt (by exact_mod_cast d)

theorem connected_compl (h : Thin j A) (d : j+1 < finrank ℝ E) (c : Convex ℝ U)
    (o : IsOpen U) (n : U.Nonempty) : IsPathConnected (U ∩ Aᶜ) := by
  rw [isPathConnected_iff]
  refine ⟨(dense_compl_of_dimH_lt_finrank (h.dim.trans_lt (by
    exact_mod_cast (show j < finrank ℝ E by omega)))).inter_open_nonempty _ o n,?_⟩
  intro x hx y hy
  have t : dimH (cone x A ∪ cone y A) < finrank ℝ E := by
    rw [dimH_union]
    exact max_lt (cone_dim h x d) (cone_dim h y d)
  obtain ⟨z,hz,e⟩ := (dense_compl_of_dimH_lt_finrank t).inter_open_nonempty _ o n
  exact (JoinedIn.of_segment_subset (subset_inter (c.segment_subset hx.1 hz)
      (avoid hx.2 (fun m => e (Or.inl m))))).trans
    (JoinedIn.of_segment_subset (subset_inter (c.segment_subset hy.1 hz)
      (avoid hy.2 (fun m => e (Or.inr m))))).symm
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology RouteEight.Nets Metric

lemma across {E : Type} [TopologicalSpace E] {Z Y : Set E} (s : Y ⊆ Z) (p : IsPreconnected Z)
    (a : ∀ x ∈ Z, x ∈ closure Y ∧ ∃ W ⊆ Y, W ∈ 𝓝[Y] x ∧ IsPreconnected W) :
    IsPreconnected Y := by
  intro u v ou ov h nu nv
  have b : Z ⊆ closure (Y ∩ u) ∪ closure (Y ∩ v) := by
    rw [← closure_union,← inter_union_distrib_left,inter_eq_self_of_subset_left h]
    exact fun x hx => (a x hx).1
  obtain ⟨x,hx,xu,xv⟩ := isPreconnected_closed_iff.mp p _ _ isClosed_closure isClosed_closure b
    (nu.mono (fun _ a => ⟨s a.1,subset_closure a⟩)) (nv.mono (fun _ a => ⟨s a.1,subset_closure a⟩))
  obtain ⟨W,i,hw,c⟩ := (a x hx).2
  obtain ⟨D,d,o,xD⟩ := mem_nhdsWithin.mp hw
  obtain ⟨y,yd,yy,yu⟩ := _root_.mem_closure_iff.mp xu D d o
  obtain ⟨z,zd,zy,zv⟩ := _root_.mem_closure_iff.mp xv D d o
  exact (c u v ou ov (i.trans h) ⟨y,xD ⟨yd,yy⟩,yu⟩
    ⟨z,xD ⟨zd,zy⟩,zv⟩).mono (inter_subset_inter_left_or_right i)
where inter_subset_inter_left_or_right {C D T : Set E} (i : C ⊆ D) : C ∩ T ⊆ D ∩ T :=
    inter_subset_inter i Subset.rfl

variable {m k : ℕ} {Z A : Set (HSpace m)}
abbrev Param (Z : Set (HSpace m)) (k : ℕ) := Plate Z (HChartSpace k)

lemma dim_chart : finrank ℝ (HChartSpace k) = 2*k := by
  unfold HChartSpace
  rw [finrank_pi_fintype]
  simp [Complex.finrank_real_complex,Nat.mul_comm]

lemma around (w : Param Z (k+1)) {x : HSpace m} (hx : x ∈ w.dom)
    (a : Thin (2*k) (w.T ∩ w.down ⁻¹' A)) :
    x ∈ closure (Z ∩ Aᶜ) ∧
    ∃ W ⊆ Z ∩ Aᶜ, W ∈ 𝓝[Z ∩ Aᶜ] x ∧ IsPreconnected W := by
  let B := w.T ∩ w.down ⁻¹' A
  have d : 2*k+1 < finrank ℝ (HChartSpace (k+1)) := by rw [dim_chart]; omega
  have t := w.ft hx
  have im (U : Set (HChartSpace (k+1))) (s : U ⊆ w.T) :
      w.down '' (U ∩ Bᶜ) ⊆ Z ∩ Aᶜ := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨(w.gt (s hu.1)).1,fun z => hu.2 ⟨s hu.1,z⟩⟩
  constructor
  · apply _root_.mem_closure_iff.mpr
    intro D o hit
    have ht := (w.dg _ t).continuousAt (w.ot.mem_nhds t)
    have e : w.down (w.up x) ∈ D := (w.left _ hx).symm ▸ hit
    obtain ⟨r,pos,i⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (w.ot.mem_nhds t) (ht.preimage_mem_nhds (o.mem_nhds e)))
    obtain ⟨u,hu⟩ := (connected_compl a d (convex_ball _ _) isOpen_ball
      ⟨_,mem_ball_self pos⟩).nonempty
    exact ⟨_,(i hu.1).2,im _ (i.trans inter_subset_left) ⟨u,hu,rfl⟩⟩
  obtain ⟨r,pos,i⟩ := Metric.mem_nhds_iff.mp (w.ot.mem_nhds t)
  let U := ball (w.up x) r
  refine ⟨_,im U i,?_,(connected_compl a d (convex_ball _ _) isOpen_ball
      ⟨_,mem_ball_self pos⟩).isConnected.isPreconnected.image _ (w.dg.mono (inter_subset_left.trans i))⟩
  have nh := (w.df _ hx).preimage_mem_nhdsWithin (ball_mem_nhds (w.up x) pos)
  obtain ⟨D,o,h,j⟩ := mem_nhdsWithin.mp nh
  refine mem_nhdsWithin.mpr ⟨D ∩ w.V,o.inter w.ov,⟨h,hx.2⟩,?_⟩
  rintro y ⟨⟨yd,yv⟩,yz,ya⟩
  have yx : y ∈ w.dom := ⟨yz,yv⟩
  exact ⟨w.up y,⟨j ⟨yd,yx⟩,fun b => ya ((w.left _ yx) ▸ (show w.down (w.up y) ∈ A from b.2))⟩,
    w.left _ yx⟩

lemma glob (s : SmoothProj m (k+1) Z)
    (h : ∀ w : Param Z (k+1), Regular w → Thin (2*k) (w.T ∩ w.down ⁻¹' A)) :
    IsPreconnected (Z ∩ Aᶜ) := by
  apply across inter_subset_left s.2.1.isPreconnected
  intro x hx
  obtain ⟨w,r,t⟩ := regular_cover s x hx
  exact around w t (h w r)
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology Metric DiskThin
open scoped ContDiff
variable {n m k : ℕ} {Z : Set (HSpace m)} {w v : Plate Z (HChartSpace k)}
  {F : C(HSpace m,HSpace n)} {u : HChartSpace k} {i : Fin (n+1)} {x : HSpace m}

def lift (i : Fin (n+1)) (y : HSpace n) : HChartSpace (n+1) := fun j => y (j,i) / y (i,i)

lemma lift_proj {z : HChartSpace (n+1)} (h : z i ≠ 0) :
    lift i (projPt z) = normalized i z := funext fun j => (normalized_val h j).symm

lemma lift_diff {y : HSpace n} (h : y (i,i) ≠ 0) : DifferentiableAt ℝ (lift i) y := by
  apply differentiableAt_pi.mpr
  intro j
  have d := differentiableAt_pi.mp (differentiableAt_id (𝕜:=ℝ) (x:=y))
  change DifferentiableAt ℝ (fun z : HSpace n => z (j,i) / z (i,i)) y
  simp_rw [div_eq_mul_inv]
  exact (d (j,i)).mul ((d (i,i)).inv h)

lemma local_rep (p : Projections Z F) (a : Regular w) (t : u ∈ w.T) :
    ∃ g : HChartSpace k → HChartSpace (n+1), AnalyticAt ℂ g u ∧ g u ≠ 0 ∧
      F ∘ w.down =ᶠ[𝓝 u] projPt ∘ g := by
  obtain ⟨S,s⟩ := p
  obtain ⟨f,h,e,_⟩ := a
  obtain ⟨nz,im⟩ := h.2.2 u t
  obtain ⟨⟨l,hl,n⟩,eq⟩ := s _ nz im
  let g := fun x => f x ∘ l
  have d : AnalyticAt ℂ g u := analyticAt_pi_iff.mpr fun i =>
    (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (m+1) => ℂ) (l i)).analyticAt _
      |>.comp (RouteEight.TaylorRead.hol_analytic h.1 h.2.1 u t)
  refine ⟨g,d,n,?_⟩
  filter_upwards [w.ot.mem_nhds t,d.continuousAt.eventually_ne n] with y hy ng
  rw [e]
  exact ((s _ (h.2.2 y hy).1 (h.2.2 y hy).2).2 l hl ng).symm

lemma local_real (p : Projections Z F) (a : Regular w) (t : u ∈ w.T) :
    AnalyticAt ℝ (F ∘ w.down) u := by
  obtain ⟨g,d,n,e⟩ := local_rep p a t
  exact ((RouteEight.TaylorRead.projective_analytic n).comp d.restrictScalars).congr e.symm

lemma normalizes (p : Projections Z F) (a : Regular w) (t : u ∈ w.T)
    (hi : F (w.down u) (i,i) ≠ 0) :
    AnalyticAt ℂ (lift i ∘ F ∘ w.down) u ∧
    lift i (F (w.down u)) ≠ 0 ∧ projPt (lift i (F (w.down u))) = F (w.down u) := by
  obtain ⟨g,d,n,e⟩ := local_rep p a t
  have eq : F (w.down u) = projPt (g u) := e.self_of_nhds
  rw [eq] at hi ⊢
  have h : g u i ≠ 0 := by intro hz; exact hi (by simp [projPt,hz])
  rw [lift_proj h]
  refine ⟨?_,normalize_nonzero h,normalized_proj h⟩
  have l := analyticAt_pi_iff.mp d i
  have dn : AnalyticAt ℂ (normalized i ∘ g) u := (l.inv h).smul d
  apply dn.congr
  filter_upwards [e,l.continuousAt.eventually_ne h] with v ev hv
  exact (congrArg (lift i) ev).trans (lift_proj hv) |>.symm

def Imm (F : C(HSpace m,HSpace n)) (w : Plate Z (HChartSpace k)) (u : HChartSpace k) :=
  Function.Injective (fderiv ℝ (F ∘ w.down) u)

lemma imm_iff (p : Projections Z F) (a : Regular w) (t : u ∈ w.T)
    (hi : F (w.down u) (i,i) ≠ 0) :
    Imm F w u ↔ Function.Injective (fderiv ℂ (lift i ∘ F ∘ w.down) u) := by
  have dr := (local_real p a t).differentiableAt
  obtain ⟨d,n,_⟩ := normalizes p a t hi
  have dl := d.differentiableAt.hasFDerivAt.restrictScalars ℝ
  constructor
  · intro h
    have e : F ∘ w.down =ᶠ[𝓝 u] projPt ∘ lift i ∘ F ∘ w.down := by
      filter_upwards [w.ot.mem_nhds t,
        (differentiableAt_pi.mp dr (i,i)).continuousAt.eventually_ne hi] with y hy hv
      exact (normalizes p a hy hv).2.2.symm
    have eq := (((proj_diff n).hasFDerivAt.comp u dl).congr_of_eventuallyEq e).fderiv
    unfold Imm at h
    rw [eq] at h
    exact fun x y k => h (congrArg (fderiv ℝ projPt (lift i (F (w.down u)))) k)
  · intro h x y e
    have eq := dl.unique ((lift_diff hi).hasFDerivAt.comp u dr.hasFDerivAt)
    apply h
    change (fderiv ℂ (lift i ∘ F ∘ w.down) u).restrictScalars ℝ x =
      (fderiv ℂ (lift i ∘ F ∘ w.down) u).restrictScalars ℝ y
    rw [eq]
    exact congrArg (fderiv ℝ (lift i) (F (w.down u))) e
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology DiskThin MeasureTheory
variable {n m k : ℕ} {Z : Set (HSpace m)} {w v : Plate Z (HChartSpace k)}
  {F : C(HSpace m,HSpace n)} {u : HChartSpace k} {x : HSpace m}

def Good (Z : Set (HSpace m)) (k : ℕ) (F : C(HSpace m,HSpace n)) : Set (HSpace m) :=
  {x | ∃ w : Plate Z (HChartSpace k), Regular w ∧ x ∈ w.dom ∧ Imm F w (w.up x)}

lemma good_iff (p : Projections Z F) (a : Regular w) (t : u ∈ w.T) :
    w.down u ∈ Good Z k F ↔ Imm F w u := by
  refine ⟨?_, fun i => ⟨w,a,w.gt t,by rwa [w.right _ t]⟩⟩
  rintro ⟨v,b,y,h⟩
  have q := w.gt t
  obtain ⟨L,d,j⟩ := compatible a b q y
  rw [w.right _ t] at d
  have g : HasFDerivAt (F ∘ v.down) (fderiv ℝ (F ∘ v.down) (v.up (w.down u)))
      ((v.up ∘ w.down) u) := (local_real p b (v.ft y)).differentiableAt.hasFDerivAt
  have e : F ∘ w.down =ᶠ[𝓝 u] (F ∘ v.down) ∘ (v.up ∘ w.down) := by
    have o := overlap q y
    rw [w.right _ t] at o
    filter_upwards [o] with x hx
    simp only [Function.comp_apply,v.left _ hx.2]
  unfold Imm
  rw [((g.comp _ (d.restrictScalars ℝ)).congr_of_eventuallyEq e).fderiv]
  exact fun _ _ e => j (h e)

set_option maxHeartbeats 800000 in
lemma some_good (p : Projections Z F) (s : SmoothProj m k Z)
    (nt : ¬ Thin coord (2*k) (F '' Z)) : (Good Z k F).Nonempty := by
  by_contra empty
  apply nt
  intro i D o ne inc
  have dim : finrank ℝ (Fin (2*k) → ℝ) = finrank ℝ (HChartSpace k) := by
    rw [finrank_pi,Fintype.card_fin]
    unfold HChartSpace
    rw [finrank_pi_fintype]
    simp [Complex.finrank_real_complex,Nat.mul_comm]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr dim
  let μ : Measure (HChartSpace k) := Measure.addHaar
  let π := e ∘ proj coord i
  have pd : Differentiable ℝ π :=
    e.differentiable.comp (differentiable_pi.mpr fun j => coord_diff (i j))
  have zero (w : Plate Z (HChartSpace k)) (r : Regular w) :
      μ ((π ∘ F ∘ w.down) '' w.T) = 0 := by
    let d := fun u => (fderiv ℝ π (F (w.down u))).comp (fderiv ℝ (F ∘ w.down) u)
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f':=d) μ
    · intro u hu
      exact ((pd _).hasFDerivAt.comp _ (local_real p r hu).differentiableAt.hasFDerivAt).hasFDerivWithinAt
    intro u hu
    change (d u).toLinearMap.det = 0
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro eq
    have inj := LinearMap.ker_eq_bot.mp eq
    exact empty ⟨_,(good_iff p r hu).mpr fun x y h => inj (congrArg (fderiv ℝ π (F (w.down u))) h)⟩
  choose w r hx using fun x : Z => regular_cover s x x.property
  obtain ⟨I,c⟩ := (projective_compact s.1).elim_finite_subcover
    (fun x => (w x).V) (fun x => (w x).ov)
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,(hx ⟨x,h⟩).2⟩)
  let G := fun x : I => (π ∘ F ∘ (w x).down) '' (w x).T
  have sub : e '' D ⊆ ⋃ x : I, G x := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := inc hq
    obtain ⟨x,hx',xv⟩ := mem_iUnion₂.mp (c hz)
    have t : z ∈ (w x).dom := ⟨hz,xv⟩
    exact mem_iUnion.mpr ⟨⟨x,hx'⟩,(w x).up z,(w x).ft t,by
      simp only [Function.comp_apply,(w x).left _ t,π]⟩
  have m := measure_iUnion_null (μ:=μ) (s:=G) (fun x => zero _ (r x))
  exact ((e.isOpenMap D o).measure_pos μ (ne.image e)).not_ge ((measure_mono sub).trans_eq m)
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology Metric RouteEight.Nets
variable {n m k : ℕ} {Z A : Set (HSpace m)} {w : Param Z (k+1)}
    {F : C(HSpace m,HSpace n)} {u : HChartSpace (k+1)} {x : HSpace m}

lemma meet (s : A ⊆ Z) (h : w.down u ∈ closure A) (t : u ∈ w.T)
    {U : Set (HChartSpace (k+1))} (o : U ∈ 𝓝 u) : ∃ v ∈ U, w.down v ∈ A := by
  have q := w.gt t
  have e : U ∈ 𝓝 (w.up (w.down u)) := by rwa [w.right _ t]
  obtain ⟨D,d,y,i⟩ := mem_nhdsWithin.mp ((w.df _ q).preimage_mem_nhdsWithin e)
  obtain ⟨z,⟨zd,zv⟩,za⟩ := _root_.mem_closure_iff.mp h _ (d.inter w.ov) ⟨y,q.2⟩
  have dom : z ∈ w.dom := ⟨s za,zv⟩
  exact ⟨_,i ⟨zd,dom⟩,by rw [w.left _ dom]; exact za⟩

lemma good_subset : Good Z k F ⊆ Z := by
  rintro x ⟨w,r,xw,h⟩
  exact xw.1

lemma exists_norm (p : DiskThin.Projections Z F) (a : Regular w) (t : u ∈ w.T) :
    ∃ i, F (w.down u) (i,i) ≠ 0 := by
  obtain ⟨g,d,n,e⟩ := local_rep p a t
  obtain ⟨i,l⟩ : ∃ i, g u i ≠ 0 := by
    by_contra! h
    exact n (funext h)
  exact ⟨i,by rw [show F (w.down u) = projPt (g u) from e.self_of_nhds]; exact diagonal_ne l⟩

lemma local_critical (p : DiskThin.Projections Z F) (a : Regular w) (t : u ∈ w.T)
    (h : w.down u ∈ closure (Good Z (k+1) F)) :
    ∃ U ∈ 𝓝 u, U ⊆ w.T ∧ Thin (2*k) (U ∩ w.down ⁻¹' (Good Z (k+1) F)ᶜ) := by
  obtain ⟨i,j⟩ := exists_norm p a t
  have l := (differentiableAt_pi.mp (local_real p a t).differentiableAt (i,i)).continuousAt
  obtain ⟨r,pos,b⟩ := Metric.mem_nhds_iff.mp (inter_mem (w.ot.mem_nhds t) (l.eventually_ne j))
  obtain ⟨v,hv,y⟩ := meet good_subset h t (ball_mem_nhds u pos)
  have an : AnalyticOnNhd ℂ (lift i ∘ F ∘ w.down) (ball u r) :=
    fun z hz => (normalizes p a (b hz).1 (b hz).2).1
  have inj := (imm_iff p a (b hv).1 (b hv).2).mp ((good_iff p a (b hv).1).mp y)
  have z := critical an (convex_ball _ _).isPreconnected hv inj
  rw [show 2*(k+1)-2 = 2*k by omega] at z
  refine ⟨_,ball_mem_nhds u pos,b.trans inter_subset_left,z.mono ?_⟩
  rintro z ⟨hz,bad⟩
  exact ⟨hz,fun g => bad ((good_iff p a (b hz).1).mpr ((imm_iff p a (b hz).1 (b hz).2).mpr g))⟩

lemma dense_good (p : DiskThin.Projections Z F) (s : SmoothProj m (k+1) Z)
    (ne : (Good Z (k+1) F).Nonempty) : Z ⊆ closure (Good Z (k+1) F) := by
  let G := Good Z (k+1) F
  let A := Z ∩ (closure G)ᶜ
  by_contra b
  obtain ⟨x,hx,hbr⟩ := not_subset.mp b
  obtain ⟨y,hy⟩ := ne
  have i : Z ⊆ closure G ∪ closure A := by
    intro z hz
    by_cases q : z ∈ closure G
    · exact Or.inl q
    exact Or.inr (subset_closure ⟨hz,q⟩)
  obtain ⟨z,hz,zg,za⟩ := isPreconnected_closed_iff.mp s.2.1.isPreconnected _ _
    isClosed_closure isClosed_closure i ⟨y,good_subset hy,subset_closure hy⟩
    ⟨x,hx,subset_closure ⟨hx,hbr⟩⟩
  obtain ⟨w,a,t⟩ := regular_cover s z hz
  have zg' : w.down (w.up z) ∈ closure G := by rwa [w.left _ t]
  have za' : w.down (w.up z) ∈ closure A := by rwa [w.left _ t]
  obtain ⟨U,o,iU,h⟩ := local_critical p a (w.ft t) zg'
  obtain ⟨r,pos,rU⟩ := Metric.mem_nhds_iff.mp o
  obtain ⟨v,hv,q⟩ := meet (A:=A) inter_subset_left za' (w.ft t) (ball_mem_nhds _ pos)
  have e : w.down v ∈ (closure G)ᶜ := q.2
  have V := w.dg.continuousAt (w.ot.mem_nhds (iU (rU hv)))
  obtain ⟨δ,pδ,j⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hv) (V.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds e)))
  have hδ : Thin (2*k) (ball v δ) := h.mono (fun y hy =>
    ⟨rU (j hy).1,fun hy' => (j hy).2 (subset_closure hy')⟩)
  have d := hδ.dim
  rw [Real.dimH_of_nonempty_interior (by rw [isOpen_ball.interior_eq]; exact ⟨_,mem_ball_self pδ⟩),
    dim_chart] at d
  exact (show ¬ 2*(k+1) ≤ 2*k by omega) (by exact_mod_cast d)

lemma critical_chart (p : DiskThin.Projections Z F) (s : SmoothProj m (k+1) Z)
    (ne : (Good Z (k+1) F).Nonempty) (a : Regular w) :
    Thin (2*k) (w.T ∩ w.down ⁻¹' (Good Z (k+1) F)ᶜ) := by
  apply thin_local
  intro u hu
  obtain ⟨U,o,i,h⟩ := local_critical p a hu.1 (dense_good p s ne (w.gt hu.1).1)
  exact ⟨U,o,h.mono (fun _ q => ⟨q.2,q.1.2⟩)⟩
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology Metric RouteEight.Nets
variable {n m k : ℕ} {Z A : Set (HSpace m)} {w v : Param Z k}
    {F : C(HSpace m,HSpace n)} {u a : HChartSpace k} {x y : HSpace m} {i : Fin (n+1)}

lemma plate_event {P : HSpace m → Prop} (t : u ∈ w.T) :
    (∀ᶠ z in 𝓝[Z] (w.down u), P z) ↔ ∀ᶠ b in 𝓝 u, P (w.down b) := by
  constructor
  · intro e
    have f : Tendsto w.down (𝓝 u) (𝓝[Z] (w.down u)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((w.dg _ t).continuousAt (w.ot.mem_nhds t)).tendsto,
        (w.ot.eventually_mem t).mono fun _ h => (w.gt h).1⟩
    exact f.eventually e
  intro e
  have q := w.gt t
  have ev : ∀ᶠ b in 𝓝 (w.up (w.down u)), P (w.down b) := by rwa [w.right _ t]
  obtain ⟨D,o,h,j⟩ := mem_nhdsWithin.mp ((w.df _ q).eventually ev)
  refine mem_nhdsWithin.mpr ⟨D ∩ w.V,o.inter w.ov,⟨h,q.2⟩,?_⟩
  rintro y ⟨⟨yd,yv⟩,yz⟩
  have yx : y ∈ w.dom := ⟨yz,yv⟩
  have r : P (w.down (w.up y)) := j ⟨yd,yx⟩
  rwa [w.left _ yx] at r

def Inside (Z : Set (HSpace m)) (F : C(HSpace m,HSpace n)) (x y : HSpace m) :=
  ∀ U ∈ 𝓝[Z] y, ∀ᶠ z in 𝓝[Z] x, F z ∈ F '' U

lemma inside_of_germ (t : u ∈ w.T) (s : a ∈ v.T)
    {r : HChartSpace k → HChartSpace k} (l : Tendsto r (𝓝 u) (𝓝 a))
    (e : F ∘ w.down =ᶠ[𝓝 u] (F ∘ v.down) ∘ r) : Inside Z F (w.down u) (v.down a) := by
  intro U o
  apply (plate_event t).mpr
  have h := (plate_event (P:=(· ∈ U)) s).mp o
  filter_upwards [l.eventually h,e] with y hy eq
  exact ⟨v.down (r y),hy,eq.symm⟩

lemma inside_of_normal (p : DiskThin.Projections Z F) (rw : Regular w) (rv : Regular v)
    (t : u ∈ w.T) (s : a ∈ v.T) (j : F (w.down u) (i,i) ≠ 0)
    (e : F (w.down u) = F (v.down a))
    {r : HChartSpace k → HChartSpace k} (l : Tendsto r (𝓝 u) (𝓝 a))
    (h : lift i ∘ F ∘ w.down =ᶠ[𝓝 u] (lift i ∘ F ∘ v.down) ∘ r) :
    Inside Z F (w.down u) (v.down a) := by
  apply inside_of_germ t s l
  have j' : F (v.down a) (i,i) ≠ 0 := by rwa [← e]
  have hw := (differentiableAt_pi.mp (local_real p rw t).differentiableAt (i,i)).continuousAt.eventually_ne j
  have hv := (differentiableAt_pi.mp (local_real p rv s).differentiableAt (i,i)).continuousAt.eventually_ne j'
  filter_upwards [h,w.ot.mem_nhds t,l.eventually (v.ot.eventually_mem s),hw,l.eventually hv] with y h t s j k
  exact ((normalizes p rw t j).2.2.symm.trans (congrArg projPt h)).trans (normalizes p rv s k).2.2
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology RouteEight.Nets
open scoped ContDiff
variable {𝕂 E G : Type} [RCLike 𝕂] [NormedAddCommGroup E] [NormedSpace 𝕂 E]
    [FiniteDimensional 𝕂 E] [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace 𝕂 G] [FiniteDimensional 𝕂 G]
    {x : E} {f : E → G}

lemma retract (a : AnalyticAt 𝕂 f x) (j : Function.Injective (fderiv 𝕂 f x)) :
    ∃ r : G → E, AnalyticAt 𝕂 r (f x) ∧ (r ∘ f =ᶠ[𝓝 x] id) := by
  obtain ⟨s,e⟩ := (fderiv 𝕂 f x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr j)
  let L := s.toContinuousLinearMap
  have h : ContDiffAt 𝕂 ω (L ∘ f) x := ((L.analyticAt _).comp a).contDiffAt
  have dl : HasFDerivAt (L ∘ f) (ContinuousLinearEquiv.refl 𝕂 E : E →L[𝕂] E) x := by
    convert L.hasFDerivAt.comp x a.differentiableAt.hasFDerivAt using 1
    exact ContinuousLinearMap.ext (fun z => congrArg (fun T : E →ₗ[𝕂] E => T z) e.symm)
  have ne : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have dh : AnalyticAt 𝕂 (h.localInverse dl ne) (L (f x)) := (h.to_localInverse dl ne).analyticAt
  exact ⟨h.localInverse dl ne ∘ L,dh.comp (L.analyticAt (f x)),
    (h.hasStrictFDerivAt' dl ne).eventually_left_inverse⟩

lemma thin_back [SecondCountableTopology E] [SecondCountableTopology G] {A : Set E} {B : Set G} {i : ℕ}
    (b : Thin i B) (h : ∀ t ∈ A, f t ∈ B ∧ AnalyticAt 𝕂 f t ∧ Function.Injective (fderiv 𝕂 f t)) :
    Thin i A := by
  apply thin_local
  intro x hx
  obtain ⟨_,a,j⟩ := h x hx
  obtain ⟨r,d,l⟩ := retract a j
  let U := {y | AnalyticAt 𝕂 r y}
  have nh : U ∈ 𝓝 (f x) := d.eventually_analyticAt
  have t := ((b.mono (inter_subset_left (s:=B) (t:=U))).smooth (𝕂:=𝕂) (f:=r)
    (fun _ hy => hy.2.contDiffAt))
  refine ⟨_,inter_mem (a.continuousAt.preimage_mem_nhds nh) l,t.mono ?_⟩
  intro y hy
  exact ⟨f y,⟨(h y hy.1).1,hy.2.1⟩,hy.2.2⟩
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology RouteEight.Nets
variable {n m k : ℕ} {Z : Set (HSpace m)} {w v : Param Z (k+1)}
    {F : C(HSpace m,HSpace n)}

def collisions (Z : Set (HSpace m)) (k : ℕ) (F : C(HSpace m,HSpace n)) :=
  {q : HSpace m × HSpace m | q.1 ∈ Z ∧ q.2 ∈ Good Z k F ∧ F q.1 = F q.2 ∧ ¬ Inside Z F q.1 q.2}

def pairs (w v : Param Z (k+1)) (F : C(HSpace m,HSpace n)) :=
  {q : HChartSpace (k+1) × HChartSpace (k+1) |
    q.1 ∈ w.T ∧ q.2 ∈ v.T ∧ (w.down q.1,v.down q.2) ∈ collisions Z (k+1) F}

set_option maxHeartbeats 1200000 in
lemma pair_thin (p : DiskThin.Projections Z F) (rw : Regular w) (rv : Regular v) :
    Thin (2*k) (Prod.fst '' pairs w v F) := by
  apply thin_local_image
  rintro ⟨u,a⟩ ⟨t,s,_,good,e,_⟩
  change F (w.down u) = F (v.down a) at e
  obtain ⟨i,j⟩ := exists_norm p rw t
  have j' : F (v.down a) (i,i) ≠ 0 := by rwa [← e]
  let A := lift i ∘ F ∘ w.down
  let B := lift i ∘ F ∘ v.down
  have d : AnalyticAt ℂ A u := (normalizes p rw t j).1
  have c : AnalyticAt ℂ B a := (normalizes p rv s j').1
  have inj := (imm_iff p rv s j').mp ((good_iff p rv s).mp good)
  obtain ⟨r,b,h⟩ := retract c inj
  have eq : A u = B a := congrArg (lift i) e
  have l : r (A u) = a := by rw [eq]; exact h.self_of_nhds
  have b' : AnalyticAt ℂ r (A u) := by rwa [eq]
  have br : AnalyticAt ℂ (r ∘ A) u := b'.comp d
  have da : AnalyticAt ℂ B ((r ∘ A) u) := by rw [Function.comp_apply,l]; exact c
  let g := fun y => A y - B (r (A y))
  have dg : AnalyticAt ℂ g u := d.sub (da.comp br)
  have hw := (differentiableAt_pi.mp (local_real p rw t).differentiableAt (i,i)).continuousAt.eventually_ne j
  refine ⟨_,prod_mem_nhds (inter_mem hw (inter_mem dg.eventually_analyticAt br.eventually_analyticAt)) h,?_⟩
  rw [show 2*k = 2*finrank ℂ (HChartSpace (k+1))-2 by simp [HChartSpace]; omega]
  apply zero_thin (f:=g)
  rintro _ ⟨⟨u',a'⟩,⟨⟨t',s',_,_,eq',bad⟩,⟨⟨j'',d',l'⟩,r'⟩⟩,rfl⟩
  have ee : A u' = B a' := congrArg (lift i) eq'
  have er : (r ∘ A) u' = a' := by rw [Function.comp_apply,ee]; exact r'
  refine ⟨d',sub_eq_zero.mpr ?_,?_⟩
  · exact ee.trans (congrArg B er.symm)
  intro germ
  have lim : Tendsto (r ∘ A) (𝓝 u') (𝓝 a') := er ▸ l'.continuousAt.tendsto
  apply bad
  exact inside_of_normal p rw rv t' s' j'' eq' lim (germ.mono fun _ gz => sub_eq_zero.mp gz)

lemma collide_thin (p : DiskThin.Projections Z F) (s : SmoothProj m (k+1) Z) :
    Thin (2*k) ((F ∘ Prod.fst) '' collisions Z (k+1) F) := by
  apply thin_local_image
  rintro ⟨x,y⟩ ⟨hx,hy,_,_⟩
  obtain ⟨w,r,a⟩ := regular_cover s x hx
  obtain ⟨v,q,b⟩ := regular_cover s y (good_subset hy)
  refine ⟨w.V ×ˢ v.V,prod_mem_nhds (w.ov.mem_nhds a.2) (v.ov.mem_nhds b.2),?_⟩
  have i : Prod.fst '' pairs w v F ⊆ w.T := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.1
  apply ((pair_thin p r q).smooth (𝕂:=ℝ) (f:=F ∘ w.down)
    (fun _ hu => (local_real p r (i hu)).contDiffAt)).mono
  rintro _ ⟨⟨x',y'⟩,⟨m,hx',hy'⟩,rfl⟩
  have dx : x' ∈ w.dom := ⟨m.1,hx'⟩
  have dy : y' ∈ v.dom := ⟨good_subset m.2.1,hy'⟩
  have j : (w.up x',v.up y') ∈ pairs w v F := by
    refine ⟨w.ft dx,v.ft dy,?_⟩
    simp only [w.left _ dx,v.left _ dy]
    exact m
  exact ⟨w.up x',⟨_,j,rfl⟩,congrArg F (w.left _ dx)⟩
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology RouteEight.Nets
variable {n m k : ℕ} {Z : Set (HSpace m)} {w : Param Z (k+1)}
    {F : C(HSpace m,HSpace n)} {S : Set (HSpace n)}

lemma thin_or {E : Type} [NormedAddCommGroup E] {i : ℕ} {U V : Set E}
    (h : Thin i U) (a : Thin i V) : Thin i (U ∪ V) := by
  let W := fun t : Bool => if t then U else V
  apply (thin_union W (by intro t; cases t <;> simp [W,h,a])).mono
  rintro x (hx|hx)
  · exact mem_iUnion.mpr ⟨true,hx⟩
  · exact mem_iUnion.mpr ⟨false,hx⟩

lemma critical_values (p : DiskThin.Projections Z F) (s : SmoothProj m (k+1) Z)
    (ne : (Good Z (k+1) F).Nonempty) :
    Thin (2*k) (F '' (Z ∩ (Good Z (k+1) F)ᶜ)) := by
  apply thin_local_image
  intro x hx
  obtain ⟨w,a,t⟩ := regular_cover s x hx.1
  refine ⟨_,w.ov.mem_nhds t.2,?_⟩
  apply ((critical_chart p s ne a).smooth (𝕂:=ℝ) (f:=F ∘ w.down)
    (fun _ hu => (local_real p a hu.1).contDiffAt)).mono
  rintro _ ⟨y,⟨⟨yz,yb⟩,yv⟩,rfl⟩
  have d : y ∈ w.dom := ⟨yz,yv⟩
  refine ⟨w.up y,⟨w.ft d,?_⟩,congrArg F (w.left _ d)⟩
  change w.down (w.up y) ∈ (Good Z (k+1) F)ᶜ
  rwa [w.left _ d]

def bad (Z : Set (HSpace m)) (k : ℕ) (F : C(HSpace m,HSpace n)) :=
  (F '' (Z ∩ (Good Z k F)ᶜ)) ∪ ((F ∘ Prod.fst) '' collisions Z k F)

lemma bad_thin (p : DiskThin.Projections Z F) (s : SmoothProj m (k+1) Z)
    (ne : (Good Z (k+1) F).Nonempty) : Thin (2*k) (bad Z (k+1) F) :=
  thin_or (critical_values p s ne) (collide_thin p s)

lemma connected_image (p : DiskThin.Projections Z F) (s : SmoothProj m (k+1) Z)
    (ne : (Good Z (k+1) F).Nonempty) (h : Thin (2*k) S) :
    IsPreconnected ((F '' Z) ∩ Sᶜ) := by
  rw [← image_inter_preimage]
  apply IsPreconnected.image _ _ F.continuous.continuousOn
  rw [preimage_compl]
  apply glob s
  intro w r
  let A := {t ∈ w.T | F (w.down t) ∈ S ∧ Imm F w t}
  have u : Thin (2*k) A := thin_back (𝕂:=ℝ) (f:=F ∘ w.down) h
    (fun _ a => ⟨a.2.1,local_real p r a.1,a.2.2⟩)
  apply (thin_or (critical_chart p s ne r) u).mono
  rintro t ⟨tt,hb⟩
  by_cases b : w.down t ∈ Good Z (k+1) F
  · exact Or.inr ⟨tt,hb,(good_iff p r tt).mp b⟩
  exact Or.inl ⟨tt,b⟩
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology RouteEight.Nets SupportDimension
variable {n m k d : ℕ} {Z : Set (HSpace m)} {X K : Set (HSpace n)} {F : C(HSpace m,HSpace n)}

theorem thin_image (p : DiskThin.Projections Z F) (s : SmoothProj m k Z) :
    Thin (2*k) (F '' Z) := by
  apply thin_local_image
  intro x hx
  obtain ⟨w,a,t⟩ := regular_cover s x hx
  refine ⟨_,w.ov.mem_nhds t.2,?_⟩
  have q : Thin (2*k) w.T := by
    rw [← dim_chart]
    exact (thin_space _).mono (subset_univ _)
  apply (q.smooth (𝕂:=ℝ) (f:=F ∘ w.down) (fun _ hu => (local_real p a hu).contDiffAt)).mono
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨w.up z,w.ft hz,congrArg F (w.left _ hz)⟩

lemma complement (h : SmoothProj n d X) (t : Thin (2*k) K) (l : k < d) :
    X ⊆ closure (X ∩ Kᶜ) := by
  intro x hx
  obtain ⟨w,⟨g,a,e,r⟩,u⟩ := regular_cover h x hx
  have v := w.ft u
  have thin : Thin (2*k) (w.T ∩ w.down ⁻¹' K) := by
    apply thin_back (𝕂:=ℝ) (f:=w.down) t
    intro y hy
    exact ⟨hy.2,by rw [e]; exact RouteEight.TaylorRead.chart_analytic a _ hy.1,r _ hy.1⟩
  apply mem_closure_iff.mpr
  intro V o xV
  have e' : w.down (w.up x) ∈ V := by rwa [w.left _ u]
  obtain ⟨O,i,q,b⟩ := mem_nhds_iff.mp
    (inter_mem (w.ot.mem_nhds v) ((w.dg.continuousAt (w.ot.mem_nhds v)).preimage_mem_nhds
      (o.mem_nhds e')))
  have bound : dimH (w.T ∩ w.down ⁻¹' K) < finrank ℝ (HChartSpace d) := by
    rw [dim_chart]
    exact thin.dim.trans_lt (by exact_mod_cast (show 2*k < 2*d by omega))
  obtain ⟨y,yO,bad⟩ := (dense_compl_of_dimH_lt_finrank bound).inter_open_nonempty _ q ⟨_,b⟩
  exact ⟨w.down y,(i yO).2,(w.gt (i yO).1).1,fun k => bad ⟨(i yO).1,k⟩⟩

lemma cone_dense (h : ProjAlg n X) (t : X ⊆ closure (X ∩ Kᶜ)) :
    coneOf X ⊆ closure (coneOf X ∩ (coneOf K)ᶜ) := by
  intro z hz
  obtain ⟨i,l⟩ : ∃ i, z i ≠ 0 := by
    by_contra! e
    exact hz.1 (funext e)
  let r := fun x => z i • lift i x
  have a : r (projPt z) = z := by unfold r; rw [lift_proj l,normalized,smul_inv_smul₀ l]
  have d := diagonal_ne l
  have c : ContinuousAt r (projPt z) := (show ContinuousAt (fun _ : HSpace n => z i) (projPt z) from continuousAt_const).smul (lift_diff d).continuousAt
  apply mem_closure_iff.mpr
  intro V o zV
  have e : r (projPt z) ∈ V := by rwa [a]
  obtain ⟨O,s,p,b⟩ := mem_nhds_iff.mp
    (inter_mem (c.preimage_mem_nhds (o.mem_nhds e))
      ((continuous_apply (i,i)).continuousAt.eventually_ne d))
  obtain ⟨x,xO,hx,hk⟩ := mem_closure_iff.mp (t hz.2) _ p b
  obtain ⟨A,_,eq⟩ := h
  obtain ⟨y,ny,rfl,_⟩ := (eq x).mp hx
  have j : y i ≠ 0 := by intro hy; exact (s xO).2 (by simp [projPt,hy])
  have f : projPt (r (projPt y)) = projPt y := by
    unfold r
    rw [lift_proj j,SupportLiftBase.projPt_smul _ l,normalized_proj j]
  have nz : r (projPt y) ≠ 0 := by
    unfold r
    rw [lift_proj j]
    exact smul_ne_zero l (normalize_nonzero j)
  exact ⟨_,(s xO).1,⟨nz,by rwa [f]⟩,fun bad => hk (f ▸ bad.2)⟩
end HolDisk
end
end

section
noncomputable section
namespace DiskMV
open OMA.S_wp_hodge_conjecture Set LocalCap
variable {E : Type} [MetricSpace E] {X K L A B : Set E} {j : ℕ}

def Relative (X K : Set E) : ∀ {j : ℕ}, Chain j E → Prop
  | 0, c => On X c
  | _+1, c => Rel X K c

def Clears (X K : Set E) (j : ℕ) : Prop := ∀ c : Chain j E, Relative X K c → Van X K c

lemma cut_bd (oa : IsOpen A) (ob : IsOpen B)
    {c : Chain (j+1) E} (h : Rel (X ∩ (A ∪ B)) K c) :
    ∃ d, On (X ∩ (A ∪ B)) d ∧ On Kᶜ d ∧
      Cut ((X ∩ A) ∩ Kᶜ) ((X ∩ B) ∩ Kᶜ) (boundary j (c-d)) := by
  have bd := h.inside.bd.both h.bd
  cases j with
  | zero =>
    refine ⟨0,On.zero _,On.zero _,?_⟩
    rw [sub_zero]
    apply Cut.of_small
    intro s hs
    let t : BarySimplex 0 := _root_.stdSimplex.vertex 0
    rcases bd.support hs t with ⟨⟨x,a|b⟩,k⟩
    · exact Or.inl fun y => by rw [Subsingleton.elim y t]; exact ⟨⟨x,a⟩,k⟩
    · exact Or.inr fun y => by rw [Subsingleton.elim y t]; exact ⟨⟨x,b⟩,k⟩
  | succ j =>
    have l : (X ∩ (A ∪ B) ∩ Kᶜ) ∩ A ⊆ (X ∩ A) ∩ Kᶜ :=
      fun _ p => ⟨⟨p.1.1.1,p.2⟩,p.1.2⟩
    have r : (X ∩ (A ∪ B) ∩ Kᶜ) ∩ B ⊆ (X ∩ B) ∩ Kᶜ :=
      fun _ p => ⟨⟨p.1.1.1,p.2⟩,p.1.2⟩
    have b : Cut ((X ∩ A) ∩ Kᶜ) ((X ∩ B) ∩ Kᶜ) (boundary j (boundary (j+1) c)) := by
      rw [bd_bd]; exact Cut.zero _ _
    obtain ⟨d,hd,v⟩ := Cut.split bd oa ob (h.inside.bd.mono inter_subset_right) l r b
    exact ⟨d,hd.mono inter_subset_left,hd.mono inter_subset_right,by rw [map_sub]; exact v⟩

/-- Mayer–Vietoris for relative cycles in a degree where the preceding
relative group of the overlap vanishes. Neither piece needs to be closed. -/
lemma split (oa : IsOpen A) (ob : IsOpen B)
    {c : Chain (j+1) E} (h : Rel (X ∩ (A ∪ B)) K c)
    (clear : Clears (X ∩ (A ∩ B)) K j) :
    ∃ u v, Rel (X ∩ A) K u ∧ Rel (X ∩ B) K v ∧ Van (X ∩ (A ∪ B)) K (c - (u+v)) := by
  obtain ⟨d,hd,od,g,f,hg,hf,e⟩ := cut_bd oa ob h
  have b : Cut (X ∩ A) (X ∩ B) (boundary j (c-d)) :=
    ⟨_,_,hg.mono inter_subset_left,hf.mono inter_subset_left,e⟩
  have o := h.inside.sub hd
  obtain ⟨w,hw,u,v,hu,hv,q⟩ := Cut.split (U:=X ∩ A) (V:=X ∩ B) o oa ob (o.mono inter_subset_right)
    (fun _ h => ⟨h.1.1,h.2⟩) (fun _ h => ⟨h.1.1,h.2⟩) b
  have eq := congrArg (boundary j) q
  rw [map_sub,bd_bd,sub_zero,e,map_add] at eq
  have y : boundary j u - g = f - boundary j v := by
    rw [sub_eq_sub_iff_add_eq_add,add_comm f]
    exact eq.symm
  have hy : On (X ∩ (A ∩ B)) (boundary j u - g) := by
    have a := hu.bd.sub (hg.mono inter_subset_left)
    have d := (hf.mono inter_subset_left).sub hv.bd
    rw [←y] at d
    exact (a.both d).mono fun _ z => ⟨z.1.1,z.1.2,z.2.2⟩
  have yy : Relative (X ∩ (A ∩ B)) K (boundary j u - g) := by
    cases j with
    | zero => exact hy
    | succ j =>
      refine ⟨hy,?_⟩
      rw [map_sub,bd_bd,zero_sub]
      exact (hg.mono inter_subset_right).bd.neg
  obtain ⟨a,ha,pa⟩ := clear _ yy
  refine ⟨u-a,v+a,⟨hu.sub (ha.mono (fun _ z => ⟨z.1,z.2.1⟩)),?_⟩,
    ⟨hv.add (ha.mono (fun _ z => ⟨z.1,z.2.2⟩)),?_⟩,w,hw,?_⟩
  · rw [map_sub]
    convert pa.add (hg.mono inter_subset_right) using 1
    abel
  · rw [map_add]
    rw [y] at pa
    convert (hf.mono inter_subset_right).sub pa using 1
    abel
  · rw [show u-a+(v+a)=u+v by abel,←q]
    convert od using 1
    abel
end DiskMV
end
end

section
noncomputable section
namespace DiskMV
open OMA.S_wp_hodge_conjecture Set LocalCap
variable {E : Type} [MetricSpace E] {X K L A B D V : Set E} {j : ℕ}

lemma Relative.on {c : Chain j E} (h : Relative X K c) : On X c := by
  cases j with
  | zero => exact h
  | succ j => exact h.inside

lemma Relative.move {c : Chain j E} (h : Relative X K c) (z : On A c) : Relative A K c := by
  cases j with
  | zero => exact z
  | succ j => exact ⟨z,h.bd⟩

def Pass (X K A : Set E) (P : Chain j E → Prop) : Prop :=
  ∀ c, Relative (X ∩ A) K c → P c

def Glue (X K D : Set E) (P : Chain j E → Prop) : Prop :=
  ∀ c u v, Van (X ∩ D) K (c - (u+v)) → P u → P v → P c

def Below (X K D : Set E) (j : ℕ) : Prop :=
  ∀ i, i+1=j → ∀ A, IsOpen A → A ⊆ D → Clears (X ∩ A) K i

variable {P : Chain j E → Prop}

lemma Pass.union (oa : IsOpen A) (ob : IsOpen B) (a : A ⊆ D) (b : B ⊆ D)
    (i : Below X K D j) (g : Glue X K D P)
    (p : Pass X K A P) (q : Pass X K B P) : Pass X K (A ∪ B) P := by
  intro c hc
  cases j with
  | zero =>
    have e : Cut (X ∩ A) (X ∩ B) c := by
      apply Cut.of_small
      intro s hs
      let t : BarySimplex 0 := _root_.stdSimplex.vertex 0
      rcases (Relative.on hc).support hs t with ⟨x,h|h⟩
      · exact Or.inl fun y => by rw [Subsingleton.elim y t]; exact ⟨x,h⟩
      · exact Or.inr fun y => by rw [Subsingleton.elim y t]; exact ⟨x,h⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := e
    exact g _ _ _ (by rw [sub_self]; exact Van.zero _ _) (p _ hu) (q _ hv)
  | succ j =>
    obtain ⟨u,v,hu,hv,w⟩ := split oa ob hc
      (i j rfl _ (oa.inter ob) (inter_subset_left.trans a))
    exact g _ _ _ (w.mono fun _ z => ⟨z.1,union_subset a b z.2⟩) (p _ hu) (q _ hv)

lemma cover (i : Below X K D j) (g : Glue X K D P) (zero : P 0)
    (patch : ∀ x ∈ X ∩ D, ∃ A, IsOpen A ∧ A ⊆ D ∧ x ∈ A ∧ Pass X K A P) :
    Pass X K D P := by
  classical
  intro c hc
  let J := {A : Set E // IsOpen A ∧ A ⊆ D ∧ Pass X K A P}
  let F (a : J) : Set E := a.val
  have cov : carrier c ⊆ ⋃ a, F a := by
    intro x hx
    obtain ⟨A,o,s,h,p⟩ := patch x (hc.on.carrier_sub hx)
    exact mem_iUnion.mpr ⟨⟨A,o,s,p⟩,h⟩
  obtain ⟨T,sub⟩ := (compact_carrier c).elim_finite_subcover F (fun a => a.property.1) cov
  have pass (U : Finset J) : IsOpen (⋃ a ∈ U, F a) ∧
      (⋃ a ∈ U, F a) ⊆ D ∧ Pass X K (⋃ a ∈ U, F a) P := by
    induction U using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      refine ⟨isOpen_empty, empty_subset _, ?_⟩
      intro b hb
      rw [(hb.on.mono inter_subset_right).empty]
      exact zero
    | @insert a U _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨a.property.1.union ih.1,union_subset a.property.2.1 ih.2.1,
        a.property.2.2.union a.property.1 ih.1 a.property.2.1 ih.2.1 i g ih.2.2⟩
  exact (pass T).2.2 c (hc.move ((hc.on.mono inter_subset_left).both ((on_carrier c).mono sub)))

lemma clears_of_charts (o : IsOpen D) (s : D ⊆ V) {h : ℕ} (lt : j < h)
    (patch : ∀ x ∈ X ∩ V, ∀ D, IsOpen D → x ∈ D →
      ∃ A, IsOpen A ∧ A ⊆ D ∧ x ∈ A ∧ ∀ j < h, Clears (X ∩ A) K j) :
    Clears (X ∩ D) K j := by
  induction j using Nat.strong_induction_on generalizing D with
  | h j ih =>
    have i : Below X K D j :=
      fun k hk A oa a => ih k (by omega) oa (a.trans s) (by omega)
    apply cover i (P:=fun c => Van (X ∩ D) K c) _ (Van.zero _ _)
    · intro x hx
      obtain ⟨A,op,sub,u,p⟩ := patch x ⟨hx.1,s hx.2⟩ D o hx.2
      exact ⟨A,op,sub,u,fun c hc => (p j lt c hc).mono (fun _ z => ⟨z.1,sub z.2⟩)⟩
    · exact fun _ _ _ v a b => v.plus (a.add b)
end DiskMV
end
end

section
noncomputable section
namespace DiskMV
open OMA.S_wp_hodge_conjecture Set LocalCap
variable {E : Type} [MetricSpace E] {X K L A B D V : Set E} {j : ℕ}

structure Patch (X K A : Set E) (j : ℕ) : Prop where
  top : TopOne (X ∩ A) K j
  low : ∀ i < j+1, Clears (X ∩ A) K i
  point : ∀ x ∈ K ∩ A, ∀ B, IsOpen B → x ∈ B →
    ∃ z : Chain (j+1) E, Rel (X ∩ A) K z ∧ On B z ∧ ¬ Van (X ∩ A) K z

def Regular (X K V : Set E) (j : ℕ) : Prop :=
  ∀ x ∈ K ∩ V, ∀ D, IsOpen D → x ∈ D →
    ∃ A, IsOpen A ∧ A ⊆ D ∧ x ∈ A ∧ Patch X K A j

def Line (X K : Set E) (z c : Chain (j+1) E) : Prop :=
  ∃ a : ℚ, Van X K (c-a • z)

variable {z : Chain (j+1) E}
lemma Line.glue : Glue X K D (Line X K z) := by
  rintro c u v e ⟨a,h⟩ ⟨b,g⟩
  refine ⟨a+b,?_⟩
  have t := (e.mono inter_subset_left).add (h.add g)
  rw [add_smul]
  convert t using 1
  abel

lemma Patch.pass (p : Patch X K A j)
    {u : Chain (j+1) E} (r : Rel (X ∩ A) K u) (n : ¬ Van (X ∩ A) K u)
    (l : Line X K z u) : Pass X K A (Line X K z) := by
  obtain ⟨b,h⟩ := l
  intro c hc
  obtain ⟨a,v⟩ := p.top u r n c hc
  refine ⟨a*b,?_⟩
  have t := (v.mono inter_subset_left).add (h.scale a)
  rw [smul_sub,smul_smul,sub_add_sub_cancel] at t
  exact t

lemma Patch.propagate (p : Patch X K A j)
    (o : IsOpen B) (q : Pass X K B (Line X K z))
    {x : E} (h : x ∈ K ∩ A) (hb : x ∈ B) : Pass X K A (Line X K z) := by
  obtain ⟨w,r,v,n⟩ := p.point x h B o hb
  exact p.pass r n (q w ⟨(r.inside.mono inter_subset_left).both v,r.bd⟩)

lemma Regular.propagate (reg : Regular X K V j) (pc : IsPreconnected (K ∩ V))
    (op : IsOpen A) (hit : (K ∩ V ∩ A).Nonempty) (a : Pass X K A (Line X K z)) :
    ∀ x ∈ K ∩ V, ∃ B, IsOpen B ∧ x ∈ B ∧ Pass X K B (Line X K z) := by
  let G : Set E := {x | ∃ B, IsOpen B ∧ x ∈ B ∧ Pass X K B (Line X K z)}
  have og : IsOpen G := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨B,o,h,p⟩
    exact ⟨B,fun y hy => ⟨B,o,hy,p⟩,o,h⟩
  have gh : (K ∩ V ∩ G).Nonempty := by
    obtain ⟨x,hx,ha⟩ := hit
    exact ⟨x,hx,A,op,ha,a⟩
  intro x hx
  by_contra bad
  have cov : K ∩ V ⊆ G ∪ (closure (K ∩ V ∩ G))ᶜ := by
    intro y hy
    by_cases g : y ∈ G
    · exact Or.inl g
    right
    intro e
    obtain ⟨B,ob,_,u,p⟩ := reg y hy univ isOpen_univ trivial
    obtain ⟨t,ht,⟨hk,_⟩,D,od,d,q⟩ := mem_closure_iff.mp e B ob u
    exact g ⟨B,ob,u,p.propagate od q ⟨hk,ht⟩ d⟩
  have n : (K ∩ V ∩ (closure (K ∩ V ∩ G))ᶜ).Nonempty :=
    ⟨x,hx,(cov hx).resolve_left bad⟩
  obtain ⟨y,hy,g,e⟩ := pc G _ og isClosed_closure.isOpen_compl cov gh n
  exact e (subset_closure ⟨hy,g⟩)

lemma Regular.below (reg : Regular X K V j) (cl : IsClosed K) : Below X K V (j+1) := by
  intro i e D od s
  apply clears_of_charts od s (h:=j+1) (by omega)
  intro x hx U o u
  by_cases h : x ∈ K
  · obtain ⟨A,oa,a,ha,p⟩ := reg x ⟨h,hx.2⟩ U o u
    exact ⟨A,oa,a,ha,p.low⟩
  · refine ⟨U ∩ Kᶜ,o.inter cl.isOpen_compl,inter_subset_left,⟨u,h⟩,?_⟩
    intro i _ c hc
    exact Van.off (hc.on.mono fun _ z => z.2.2) _

lemma Regular.line (reg : Regular X K V j) (cl : IsClosed K)
    (pc : IsPreconnected (K ∩ V)) (ov : IsOpen V)
    (op : IsOpen A) (hit : (K ∩ V ∩ A).Nonempty) (a : Pass X K A (Line X K z)) :
    Pass X K V (Line X K z) := by
  apply cover (reg.below cl) Line.glue ⟨0,by rw [zero_smul,sub_zero]; exact Van.zero _ _⟩
  intro x hx
  by_cases h : x ∈ K
  · obtain ⟨B,ob,b,p⟩ := reg.propagate pc op hit a x ⟨h,hx.2⟩
    refine ⟨V ∩ B,ov.inter ob,inter_subset_left,⟨hx.2,b⟩,?_⟩
    intro c hc
    exact p _ (hc.move (hc.on.mono fun _ z => ⟨z.1,z.2.2⟩))
  · refine ⟨V ∩ Kᶜ,ov.inter cl.isOpen_compl,inter_subset_left,⟨hx.2,h⟩,?_⟩
    intro c hc
    exact ⟨0,by rw [zero_smul,sub_zero]; exact Van.off (hc.on.mono fun _ z => z.2.2) _⟩

lemma Regular.span (reg : Regular X K V j) (cl : IsClosed K)
    (pc : IsPreconnected (K ∩ V)) (ov : IsOpen V) (clear : TrivAt X Vᶜ j)
    (op : IsOpen A) (hit : (K ∩ V ∩ A).Nonempty) (p : Patch X K A j)
    (hz : Rel (X ∩ A) K z) (nz : ¬ Van (X ∩ A) K z)
    {c : Chain (j+1) E} (hc : Rel X K c) (kc : Vᶜ ⊆ K) : Line X K z c := by
  have u := p.pass hz nz (z:=z) ⟨1,by rw [one_smul,sub_self]; exact Van.zero _ _⟩
  obtain ⟨b,hb,e⟩ := clear c (hc.restrict kc)
  rw [compl_compl] at e
  have r : Rel (X ∩ V) K (c-boundary (j+1) b) :=
    ⟨(hc.inside.sub hb.bd).both e,by rw [map_sub,bd_bd,sub_zero]; exact hc.bd⟩
  obtain ⟨a,v⟩ := reg.line cl pc ov op hit u _ r
  refine ⟨a,?_⟩
  convert v.add (Van.bd hb K) using 1
  abel

end DiskMV
end
end

section
noncomputable section
namespace DiskMV
open OMA.S_wp_hodge_conjecture Set LocalCap
abbrev R (j : ℕ) := Fin (j+1) → ℝ
variable {E A : Type} [MetricSpace E] [Zero E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {X K B : Set E} {j i : ℕ}

def plane (A : Type) (j : ℕ) : Set (A × R j) := {y | y.2 = 0}

lemma zero_off {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}
    (n : Sᶜ.Nonempty) (c : Chain 0 V) : Van univ S c := by
  obtain ⟨x,hx⟩ := n
  let a := (ContinuousMap.const (BarySimplex 0) x : Simplex 0 V)
  let v := Finsupp.single a (1:ℚ)
  have z : Closed (c - wt 0 c • v) :=
    ⟨trivial,fun _ => by rw [map_sub,map_smul,wt_one,smul_eq_mul,mul_one,sub_self]⟩
  obtain ⟨w,h,e⟩ := fill_all z
  refine ⟨w,h,?_⟩
  rw [e,sub_sub_cancel]
  exact (On.atom 1 (fun _ => hx)).scale _

lemma collapse_iff {c : Chain (i+1) (A × R j)} (r : Rel univ (plane A j) c) :
    Van univ (plane A j) c ↔ Van univ {0} (send Prod.snd (i+1) c) := by
  constructor
  · intro v
    exact v.send_to r.inside continuous_snd.continuousOn (fun _ _ => trivial)
      (fun _ _ h => h)
  intro h
  let f : R j → A × R j := fun y => (0,y)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  have v := h.send_to (On.univ _) hf.continuousOn (fun _ _ => mem_univ _)
    (Q:=plane A j) (fun _ _ e => e)
  rw [send_then continuous_snd.continuousOn hf r.inside] at v
  refine Van.plus ?_ v
  have w := straight_van continuousOn_id (hf.comp continuous_snd).continuousOn r.inside
    (B:=plane A j) r.bd
  rw [send_identity] at w
  apply w
  intro x _ e t _ u
  apply e
  simpa [plane,f] using u

lemma pt_facts (j : ℕ) : Facts (j+1) univ ({0} : Set (R j)) := by
  simpa using coord_facts (le_refl (0 : R j))

lemma plane_top (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (j : ℕ) :
    TopOne univ (plane A j) j := by
  intro z rz nz c rc
  have map (w : Chain (j+1) (A × R j)) (r : Rel univ (plane A j) w) :
      Rel univ {0} (send Prod.snd (j+1) w) :=
    r.send_to continuous_snd.continuousOn (fun _ _ => trivial) (fun _ _ h => h)
  obtain ⟨a,v⟩ := (pt_facts j).rank j _ (map z rz)
    (fun v => nz ((collapse_iff rz).mpr v)) _ (map c rc)
  refine ⟨a,(collapse_iff (rc.sub (rz.scale a))).mpr ?_⟩
  rwa [map_sub,map_smul]

lemma plane_low (i : ℕ) (lt : i < j+1) : Clears univ (plane A j) i := by
  intro c hc
  cases i with
  | zero =>
    refine zero_off ⟨(0,fun _ => 1),?_⟩ c
    intro e
    have he := congrFun (show (fun _ : Fin (j+1) => (1:ℝ)) = 0 from e) 0
    exact one_ne_zero he
  | succ i =>
    apply (collapse_iff hc).mpr
    exact (pt_facts j).off i lt.ne _ (hc.send_to continuous_snd.continuousOn
      (fun _ _ => trivial) (fun _ _ h => h))

lemma plane_point {a : A} {D : Set (A × R j)} (o : IsOpen D) (h : (a,0) ∈ D) :
    ∃ z : Chain (j+1) (A × R j), Rel univ (plane A j) z ∧ On D z ∧
      ¬ Van univ (plane A j) z := by
  let f := fun y : R j => (a,y)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  obtain ⟨c,hc,nc⟩ := puncture_origin j
  obtain ⟨u,ru,v⟩ := hc.localize (o.preimage hf) isClosed_singleton (singleton_subset_iff.mpr h)
  have rel : Rel univ (plane A j) (send f (j+1) u) :=
    ru.send_to hf.continuousOn (fun _ _ => trivial) (fun _ _ x => x)
  refine ⟨_,rel,ru.inside.send_to hf.continuousOn (fun _ s => s.2),?_⟩
  intro bad
  have b := (collapse_iff rel).mp bad
  rw [send_then hf.continuousOn continuous_snd ru.inside] at b
  change Van univ {0} (send id (j+1) u) at b
  rw [send_identity] at b
  exact nc (v.plus b)

structure Model (w : Window X (A × R j)) (K : Set E) : Prop where
  flat : ∀ x ∈ w.dom, x ∈ K ↔ (w.f x).2 = 0

namespace Model
variable {w : Window X (A × R j)} (m : Model w K)
include m

lemma out (x : E) (hx : x ∈ w.dom) (h : x ∉ K) : w.f x ∉ plane A j :=
  fun e => h ((m.flat _ hx).mpr e)

lemma back (y : A × R j) (_ : y ∈ univ) (h : y ∉ plane A j) : w.g y ∉ K := by
  intro e
  have b := (m.flat _ (w.hits y)).mp e
  rw [w.right] at b
  exact h b

lemma vanished {c : Chain i E} (hc : On w.dom c) :
    Van w.dom K c ↔ Van univ (plane A j) (send w.f i c) := by
  constructor
  · exact fun v => v.send_to hc w.df (fun _ _ => trivial) m.out
  intro h
  have g := h.send_to (On.univ _) w.dg.continuousOn
    (show MapsTo w.g univ w.dom from fun y _ => w.hits y) m.back
  rwa [send_back (Y:=univ) w.df w.dg.continuousOn (fun _ _ => trivial) w.left hc] at g

lemma patch (s : K ⊆ X) : Patch X K w.O j := by
  constructor
  · intro z hz nz c hc
    obtain ⟨a,v⟩ := plane_top A j _
      (hz.send_to w.df (fun _ _ => trivial) m.out)
      (fun v => nz ((m.vanished hz.inside).mpr v)) _
      (hc.send_to w.df (fun _ _ => trivial) m.out)
    refine ⟨a,(m.vanished (hc.sub (hz.scale a)).inside).mpr ?_⟩
    rwa [map_sub,map_smul]
  · intro i lt c hc
    apply (m.vanished hc.on).mpr
    apply plane_low i lt
    cases i with
    | zero => exact On.univ _
    | succ i =>
      have r : Rel w.dom K c := hc
      exact r.send_to w.df (fun _ _ => trivial) m.out
  · intro x h B ob bx
    have hs : x ∈ w.dom := by
      exact ⟨s h.1,h.2⟩
    have b : ((w.f x).1,0) ∈ w.g ⁻¹' B := by
      rw [←(m.flat _ hs).mp h.1,Prod.mk.eta,mem_preimage,w.left x hs]
      exact bx
    obtain ⟨z,r,hz,nz⟩ := plane_point (ob.preimage w.dg) b
    have g : MapsTo w.g univ w.dom := fun y _ => w.hits y
    have rel := r.send_to w.dg.continuousOn g m.back
    refine ⟨_,rel,hz.send_to w.dg.continuousOn (fun _ h => h),?_⟩
    intro v
    have bad := (m.vanished rel.inside).mp v
    rw [send_back w.dg.continuousOn w.df g (fun y _ => w.right y) r.inside] at bad
    exact nz bad
end Model
end DiskMV
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology Metric DiskMV
variable {E A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [MetricSpace E] [Zero E]
    {j : ℕ} {X K D : Set E} {x : E} {w : Plate X (A × R j)}

lemma radial (a : A × R j) (z : a.2 = 0) {r : ℝ} (hr : 0 < r) (y : A × R j) :
    ((OpenPartialHomeomorph.univBall a r) y).2 = 0 ↔ y.2 = 0 := by
  rw [OpenPartialHomeomorph.univBall,dif_pos hr]
  change r • ((Real.sqrt (1 + ‖y‖^2))⁻¹ • y.2) + a.2 = 0 ↔ _
  rw [z,add_zero,smul_eq_zero,smul_eq_zero]
  have h : (Real.sqrt (1 + ‖y‖^2))⁻¹ ≠ 0 := by positivity
  simp [hr.ne',h]

set_option maxHeartbeats 1200000 in
lemma clip (s : K ⊆ X) (hx : x ∈ w.dom) (kx : x ∈ K) (o : IsOpen D) (dx : x ∈ D)
    (flat : ∀ y ∈ w.T, w.down y ∈ K ↔ y.2 = 0) :
    ∃ O, IsOpen O ∧ O ⊆ D ∧ x ∈ O ∧ Patch X K O j := by
  have t := w.ft hx
  have z : (w.up x).2 = 0 := (flat _ t).mp (by rwa [w.left _ hx])
  have n : w.down (w.up x) ∈ D := by rwa [w.left _ hx]
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (w.ot.mem_nhds t)
      ((w.dg.continuousAt (w.ot.mem_nhds t)).preimage_mem_nhds (o.mem_nhds n)))
  let B := ball (w.up x) r
  let P : OpenPartialHomeomorph (A × R j) (A × R j) := OpenPartialHomeomorph.univBall (w.up x) r
  have fP : ∀ y, y ∈ P.source := by simp [P]
  have tP : P.target = B := OpenPartialHomeomorph.univBall_target _ hr
  have hit (y) : P y ∈ B := tP ▸ P.map_source (fP y)
  have cp : Continuous P := OpenPartialHomeomorph.continuous_univBall _ _
  obtain ⟨S,os,es⟩ := continuousOn_iff'.mp w.df B isOpen_ball
  let O := (D ∩ w.V) ∩ S
  let W := X ∩ O
  have wh (u : E) (hu : u ∈ w.dom) : u ∈ S ↔ w.up u ∈ B := by
    have a := Set.ext_iff.mp es u
    simpa only [mem_inter_iff,mem_preimage,hu.1,hu.2,and_true] using a.symm
  have ww : W ⊆ w.dom := fun _ hu => ⟨hu.1,hu.2.1.2⟩
  have hB (u : E) (hu : u ∈ W) : w.up u ∈ B := (wh u (ww hu)).mp hu.2.2
  let f := P.symm ∘ w.up
  let l := w.down ∘ P
  have cf : ContinuousOn f W := P.symm.continuousOn.comp (w.df.mono ww)
    (by intro y hy; change w.up y ∈ P.target; rw [tP]; exact hB _ hy)
  have cl : Continuous l := w.dg.comp_continuous cp (fun y => (sub (hit _)).1)
  have hi (u) : l u ∈ W := by
    have i := (sub (hit u)).1
    have a : l u ∈ w.dom := w.gt i
    refine ⟨a.1,⟨(sub (hit u)).2,a.2⟩,(wh _ a).mpr ?_⟩
    rw [show l u = w.down (P u) from rfl,w.right _ i]
    exact hit _
  have le (u : E) (hu : u ∈ W) : l (f u) = u := by
    have q : w.up u ∈ P.target := tP.symm ▸ hB _ hu
    exact (congrArg w.down (P.right_inv q)).trans (w.left _ (ww hu))
  have ri (u) : f (l u) = u := by
    simp only [l,f,Function.comp_apply,w.right _ (sub (hit u)).1,P.left_inv (fP _)]
  let g : Window X (A × R j) := ⟨O,(o.inter w.ov).inter os,f,l,cf,cl,hi,le,ri⟩
  have c : Model g K := by
    constructor
    intro y hy
    have e : P (f y) = w.up y := P.right_inv (tP.symm ▸ hB _ hy)
    change y ∈ K ↔ (f y).2 = 0
    rw [← radial _ z hr (f y),show OpenPartialHomeomorph.univBall (w.up x) r (f y) = w.up y from e,
      ← flat _ (w.ft (ww hy)),w.left _ (ww hy)]
  exact ⟨O,g.op,fun _ u => u.1.1,⟨⟨dx,hx.2⟩,(wh _ hx).mpr (mem_ball_self hr)⟩,c.patch s⟩
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology DiskMV
variable {n d k j : ℕ} {X K : Set (HSpace n)} {y : HSpace n}

def Flat (X K : Set (HSpace n)) (k j : ℕ) (y : HSpace n) :=
  ∃ w : Plate X (HChartSpace k × R j), y ∈ w.dom ∧
    ∀ z ∈ w.T, w.down z ∈ K ↔ z.2 = 0

lemma flat_plate (v : Plate X (HChartSpace d))
    (P : OpenPartialHomeomorph (HChartSpace k × R j) (HChartSpace d)) (m : y ∈ X)
    (l : ∀ᶠ z in 𝓝[X] y, z ∈ v.V ∧ v.up z ∈ P.target ∧ (z ∈ K ↔ (P.symm (v.up z)).2 = 0)) :
    Flat X K k j y := by
  obtain ⟨V,o,yv,t⟩ := mem_nhdsWithin.mp l
  let T := P.source ∩ P ⁻¹' (v.T ∩ v.down ⁻¹' V)
  have ot : IsOpen T :=
    P.continuousOn.isOpen_inter_preimage P.open_source (v.dg.isOpen_inter_preimage v.ot o)
  have e (z) (h : z ∈ X ∩ V) : z ∈ v.V ∧ v.up z ∈ P.target ∧ (z ∈ K ↔ (P.symm (v.up z)).2 = 0) :=
    t ⟨h.2,h.1⟩
  have sub : X ∩ V ⊆ v.dom := fun z h => ⟨h.1,(e z h).1⟩
  have q : MapsTo (v.down ∘ P) T (X ∩ V) := fun _ h => ⟨(v.gt h.2.1).1,h.2.2⟩
  have eq (z) (h : z ∈ T) : (P.symm ∘ v.up) ((v.down ∘ P) z) = z := by
    simp only [Function.comp_apply,v.right _ h.2.1,P.left_inv h.1]
  let w : Plate X (HChartSpace k × R j) := {
    V := V
    T := T
    up := P.symm ∘ v.up
    down := v.down ∘ P
    ov := o
    ot := ot
    df := P.symm.continuousOn.comp (v.df.mono sub) (fun z h => (e z h).2.1)
    dg := v.dg.comp (P.continuousOn.mono inter_subset_left) (fun z h => h.2.1)
    ft := by
      intro z h
      have s := (e z h).2.1
      refine ⟨P.map_target s,?_⟩
      change P (P.symm (v.up z)) ∈ v.T ∩ v.down ⁻¹' V
      rw [P.right_inv s]
      exact ⟨v.ft (sub h),by change v.down (v.up z) ∈ V; rw [v.left _ (sub h)]; exact h.2⟩
    gt := q
    left := fun z h => (congrArg v.down (P.right_inv (e z h).2.1)).trans (v.left _ (sub h))
    right := eq }
  refine ⟨w,⟨m,yv⟩,?_⟩
  intro z h
  have a := (e _ (q h)).2.2
  change (v.down ∘ P) z ∈ K ↔ ((P.symm ∘ v.up) ((v.down ∘ P) z)).2 = 0 at a
  rw [eq _ h] at a
  exact a

def flatOpen (X K : Set (HSpace n)) (k j : ℕ) :=
  Kᶜ ∪ ⋃ (w : Plate X (HChartSpace k × R j))
    (_h : ∀ z ∈ w.T, w.down z ∈ K ↔ z.2 = 0), w.V

lemma flat_open (c : IsClosed K) : IsOpen (flatOpen X K k j) :=
  c.isOpen_compl.union (isOpen_iUnion fun w => isOpen_iUnion fun _ => w.ov)

lemma flat_iff (s : K ⊆ X) (m : y ∈ K) : y ∈ flatOpen X K k j ↔ Flat X K k j y := by
  refine ⟨?_,?_⟩
  · intro b
    obtain ⟨w,h,t⟩ := mem_iUnion₂.mp (b.resolve_left (not_not.mpr m))
    exact ⟨w,⟨s m,t⟩,h⟩
  rintro ⟨w,t,h⟩
  exact Or.inr (mem_iUnion₂.mpr ⟨w,h,t.2⟩)

lemma flat_regular (s : K ⊆ X) : DiskMV.Regular X K (flatOpen X K k j) j := by
  rintro y ⟨m,a⟩ D o d
  obtain ⟨w,t,h⟩ := (flat_iff s m).mp a
  exact clip s t m o d h
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open Set Module Filter Topology
variable {A B T : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {f : A → B} {x : A}

lemma split (L : A →L[ℝ] B) (j : Function.Injective L)
    (d : finrank ℝ A + finrank ℝ T = finrank ℝ B) :
    ∃ R : T →L[ℝ] B, ∃ e : (A × T) ≃L[ℝ] B, ∀ y : A × T, e y = L y.1 + R y.2 := by
  let W := L.toLinearMap.range
  let a : A ≃ₗ[ℝ] W := LinearEquiv.ofInjective L.toLinearMap j
  obtain ⟨V,h⟩ := W.exists_isCompl
  have m : finrank ℝ T = finrank ℝ V := by
    have q := Submodule.finrank_add_eq_of_isCompl h
    rw [← a.finrank_eq] at q
    omega
  obtain ⟨b⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr m
  exact ⟨V.subtypeL.comp b.toContinuousLinearMap,
    ((LinearEquiv.prodCongr a b.toLinearEquiv).trans (W.prodEquivOfIsCompl V h)).toContinuousLinearEquiv,
    fun _ => rfl⟩

lemma graph (h : AnalyticAt ℝ f x) (j : Function.Injective (fderiv ℝ f x))
    (d : finrank ℝ A + finrank ℝ T = finrank ℝ B) :
    ∃ P : OpenPartialHomeomorph (A × T) B, (x,0) ∈ P.source ∧ ∀ u, P (u,0) = f u := by
  obtain ⟨R,e,l⟩ := split _ j d
  let g := fun z : A × T => f z.1 + R z.2
  have hg : ContDiffAt ℝ 1 g (x,0) :=
    (h.contDiffAt.comp (x,0) contDiffAt_fst).add (R.contDiff.contDiffAt.comp (x,0) contDiffAt_snd)
  have q : HasFDerivAt g (e : (A × T) →L[ℝ] B) (x,0) := by
    have t := (h.differentiableAt.hasFDerivAt.comp (x,(0:T))
      (ContinuousLinearMap.fst ℝ A T).hasFDerivAt).add
      (R.hasFDerivAt.comp (x,(0:T)) (ContinuousLinearMap.snd ℝ A T).hasFDerivAt)
    change HasFDerivAt g (((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ A T)) + (R.comp (ContinuousLinearMap.snd ℝ A T))) (x,0) at t
    convert t using 1
    apply ContinuousLinearMap.ext
    exact l
  refine ⟨hg.toOpenPartialHomeomorph g q one_ne_zero,hg.mem_toOpenPartialHomeomorph_source q one_ne_zero,?_⟩
  intro u
  change f u + R 0 = f u
  rw [map_zero,add_zero]
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology
variable {n m k : ℕ} {Z : Set (HSpace m)} {w : Param Z k}
    {F : C(HSpace m,HSpace n)} {u : HChartSpace k} {x : HSpace m}

lemma push_nbhd (h : IsCompact Z) (hx : x ∈ Z)
    (all : ∀ z ∈ Z, F z = F x → Inside Z F z x)
    {U : Set (HSpace m)} (hu : U ∈ 𝓝[Z] x) :
    F '' U ∈ 𝓝[F '' Z] (F x) := by
  let V := interior (Zᶜ ∪ F ⁻¹' (F '' U))
  have closed : IsClosed (F '' (Z ∩ Vᶜ)) :=
    (h.inter_right isOpen_interior.isClosed_compl).image F.continuous |>.isClosed
  have near (z) (hz : z ∈ Z) (e : F z = F x) : z ∈ V := by
    obtain ⟨D,hD,d,s⟩ := mem_nhdsWithin.mp (all z hz e U hu)
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (hD.mem_nhds d)
    intro a ha
    by_cases b : a ∈ Z
    · exact Or.inr (s ⟨ha,b⟩)
    exact Or.inl b
  have o : F x ∈ (F '' (Z ∩ Vᶜ))ᶜ := by
    rintro ⟨z,⟨hz,v⟩,e⟩
    exact v (near z hz e)
  refine mem_nhdsWithin.mpr ⟨_,closed.isOpen_compl,o,?_⟩
  rintro _ ⟨l,z,hz,rfl⟩
  have zV : z ∈ V := by
    by_contra b
    exact l ⟨z,⟨hz,b⟩,rfl⟩
  exact (interior_subset zV).resolve_left (not_not.mpr hz)

def Strong (K : Set (HSpace n)) (f : HChartSpace k → HSpace n) (u : HChartSpace k) :=
  AnalyticAt ℝ f u ∧ Function.Injective (fderiv ℝ f u) ∧ (∀ᶠ y in 𝓝 u, f y ∈ K) ∧
    ∀ U ∈ 𝓝 u, f '' U ∈ 𝓝[K] (f u)

lemma strong_chart (p : DiskThin.Projections Z F) (rw : Regular w)
    (h : IsCompact Z) (t : u ∈ w.T) (i : Imm F w u)
    (all : ∀ z ∈ Z, F z = F (w.down u) → Inside Z F z (w.down u)) :
    Strong (F '' Z) (F ∘ w.down) u := by
  refine ⟨local_real p rw t,i,
    (w.ot.eventually_mem t).mono (fun y hy => mem_image_of_mem F (w.gt hy).1),?_⟩
  intro U hU
  rw [Set.image_comp]
  have e : w.down '' U ∈ 𝓝[Z] (w.down u) :=
    (plate_event (P:=(· ∈ w.down '' U)) t).mpr ((show ∀ᶠ y in 𝓝 u, y ∈ U from hU).mono (fun y hy =>
      mem_image_of_mem _ hy))
  exact push_nbhd h (w.gt t).1 all e
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology
variable {n d k j : ℕ} {X K : Set (HSpace n)} {u : HChartSpace k}
    {v : Param X d} {f : HChartSpace k → HSpace n}

lemma plate_tend {y : HSpace n} (e : y ∈ v.dom) :
    Tendsto v.up (𝓝[X] y) (𝓝 (v.up y)) := by
  have h : Tendsto v.up (𝓝[X ∩ v.V] y) (𝓝 (v.up y)) := v.df _ e
  rwa [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (v.ov.mem_nhds e.2))] at h

lemma into_plate (s : K ⊆ X) (h : Strong K f u) (a : Regular v) (e : f u ∈ v.dom) :
    AnalyticAt ℝ (v.up ∘ f) u ∧ Function.Injective (fderiv ℝ (v.up ∘ f) u) := by
  have t := v.ft e
  have av : AnalyticAt ℝ v.down (v.up (f u)) := by
    obtain ⟨g,g',eq,_⟩ := a
    rw [eq]
    exact RouteEight.TaylorRead.chart_analytic g' _ t
  obtain ⟨r,b,l⟩ := retract av (a.choose_spec.2.2 _ t)
  rw [v.left _ e] at b
  have lim : Tendsto f (𝓝 u) (𝓝[X] (f u)) := tendsto_nhdsWithin_iff.mpr
    ⟨h.1.continuousAt.tendsto,h.2.2.1.mono (fun _ i => s i)⟩
  have dom : ∀ᶠ y in 𝓝 u, f y ∈ v.dom := by
    filter_upwards [h.2.2.1,h.1.continuousAt.preimage_mem_nhds (v.ov.mem_nhds e.2)]
      with y hy yv
    exact ⟨s hy,yv⟩
  have eq : r ∘ f =ᶠ[𝓝 u] v.up ∘ f := by
    filter_upwards [dom,((plate_tend e).comp lim).eventually l] with y hy i
    exact (congrArg r (v.left _ hy).symm).trans i
  have an := (b.comp h.1).congr eq
  have fv : f =ᶠ[𝓝 u] v.down ∘ v.up ∘ f := dom.mono fun _ hy => (v.left _ hy).symm
  have o := ((av.differentiableAt.hasFDerivAt.comp u an.differentiableAt.hasFDerivAt).congr_of_eventuallyEq fv).fderiv
  have inj := h.2.1
  rw [o] at inj
  exact ⟨an,fun _ _ q => inj (congrArg (fderiv ℝ v.down (v.up (f u))) q)⟩

set_option maxHeartbeats 1000000 in
lemma strong_flat (s : K ⊆ X) (h : Strong K f u) (a : Regular v) (e : f u ∈ v.dom)
    (dim : 2*k+j+1=2*d) : Flat X K k j (f u) := by
  obtain ⟨an,inj⟩ := into_plate s h a e
  have d' : finrank ℝ (HChartSpace k) + finrank ℝ (DiskMV.R j) =
      finrank ℝ (HChartSpace d) := by
    rw [dim_chart,dim_chart]
    unfold DiskMV.R
    rw [finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨P,t,eq⟩ := graph an inj d'
  have q : v.up (f u) ∈ P.target := by rw [← show P (u,0) = v.up (f u) from eq u]; exact P.map_source t
  have eu : P.symm (v.up (f u)) = (u,0) :=
    (congrArg P.symm (eq u).symm).trans (P.left_inv t)
  have lim : Tendsto (P.symm ∘ v.up) (𝓝[X] (f u)) (𝓝 (u,0)) := by
    rw [← eu]
    exact ((P.symm.continuousOn.continuousAt (P.open_target.mem_nhds q)).tendsto.comp (plate_tend e))
  have near : ∀ᶠ y in 𝓝 u, f y ∈ K ∧ f y ∈ v.dom := by
    filter_upwards [h.2.2.1,h.1.continuousAt.preimage_mem_nhds (v.ov.mem_nhds e.2)] with y hy yv
    exact ⟨hy,s hy,yv⟩
  let U := {y : HChartSpace k | (y,(0:DiskMV.R j)) ∈ P.source}
  have aU : U ∈ 𝓝 u :=
    (continuousAt_id.prodMk_nhds continuousAt_const) (P.open_source.mem_nhds t)
  obtain ⟨O,o,xo,l⟩ := mem_nhdsWithin.mp (h.2.2.2 U aU)
  apply flat_plate v P e.1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (v.ov.mem_nhds e.2),
    mem_nhdsWithin_of_mem_nhds (o.mem_nhds xo),(plate_tend e).eventually (P.open_target.eventually_mem q),
    (continuousAt_fst.tendsto.comp lim).eventually near] with z zx zv zo ht hz
  refine ⟨zv,ht,?_⟩
  constructor
  · intro zk
    obtain ⟨b,bU,rfl⟩ := l ⟨zo,zk⟩
    exact congrArg Prod.snd ((congrArg P.symm (eq b).symm).trans (P.left_inv bU))
  intro zero
  let b := (P.symm (v.up z)).1
  have eb : (b,0) = P.symm (v.up z) := Prod.ext rfl zero.symm
  have ef : v.up (f b) = v.up z := (eq b).symm.trans ((congrArg P eb).trans (P.right_inv ht))
  have g : f b = z := (v.left _ hz.2).symm.trans ((congrArg v.down ef).trans (v.left _ ⟨zx,zv⟩))
  exact g ▸ (show f b ∈ K from hz.1)
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology SupportDimension
variable {n d : ℕ} {X : Set (HSpace n)} {z : HChartSpace (n+1)}

lemma inject_left {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {f : A → B} {r : B → A} {a : A}
    (h : DifferentiableAt ℂ f a) (g : DifferentiableAt ℝ r (f a))
    (e : id =ᶠ[𝓝 a] r ∘ f) : Function.Injective (fderiv ℂ f a) := by
  have q := ((g.hasFDerivAt.comp a (h.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e).unique
    (hasFDerivAt_id _)
  have l : Function.LeftInverse (fderiv ℝ r (f a)) (fderiv ℂ f a) := fun x =>
    congrArg (fun T : A →L[ℝ] A => T x) q
  exact l.injective

set_option maxHeartbeats 1600000 in
theorem cone_chart (h : SmoothProj n d X) (hz : z ∈ coneOf X) :
    ∃ (g : HChartSpace (d+1) → HChartSpace (n+1)) (a : HChartSpace (d+1)), g a = z ∧ AnalyticAt ℂ g a ∧
      Function.Injective (fderiv ℂ g a) ∧ (∀ᶠ y in 𝓝 a, g y ∈ coneOf X) ∧
      ∀ U ∈ 𝓝 a, g '' U ∈ 𝓝[coneOf X] z := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by by_contra! l; exact hz.1 (funext l)
  obtain ⟨w,⟨f,hf,e,inj⟩,t⟩ := regular_cover h _ hz.2
  let u := w.up (projPt z)
  have tu : u ∈ w.T := w.ft t
  have v : w.down u = projPt z := w.left _ t
  have av : AnalyticAt ℝ w.down u := by
    rw [e]
    exact RouteEight.TaylorRead.chart_analytic hf _ tu
  obtain ⟨r,b,l⟩ := retract av (inj _ tu)
  rw [v] at b
  have j : f u i ≠ 0 := same_coord hi (by rw [← v,e]; rfl)
  have d' := RouteEight.TaylorRead.hol_analytic hf.1 hf.2.1 u tu
  have da := analyticAt_pi_iff.mp d' i
  have norm : AnalyticAt ℂ (normalized i ∘ f) u := (da.inv j).smul d'
  have size : finrank ℂ (HChartSpace (d+1)) = finrank ℂ (ℂ × HChartSpace d) := by
    simp [HChartSpace,Module.finrank_prod,Nat.add_comm]
  obtain ⟨E⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr size
  let a := E.symm (z i,u)
  let g := fun y => (E y).1 • normalized i (f (E y).2)
  let R := fun y : HChartSpace (n+1) => E.symm (y i, r (projPt y))
  have ea : E a = (z i,u) := E.apply_symm_apply _
  have eq : g a = z := by
    have q : projPt (f u) = projPt z := by rw [e] at v; exact v
    simp only [g,ea]; rw [← normalized_eq hi q.symm,normalized,smul_inv_smul₀ hi]
  have d1 : AnalyticAt ℂ (fun y => (E y).1) a :=
    (ContinuousLinearMap.fst ℂ ℂ (HChartSpace d)).analyticAt _ |>.comp (E.analyticAt _)
  have d2 : AnalyticAt ℂ (fun y => (E y).2) a :=
    (ContinuousLinearMap.snd ℂ ℂ (HChartSpace d)).analyticAt _ |>.comp (E.analyticAt _)
  have n' : AnalyticAt ℂ (normalized i ∘ f) (E a).2 := by rw [ea]; exact norm
  have ag : AnalyticAt ℂ g a := d1.smul (n'.comp (f:=fun y => (E y).2) d2)
  have dr : DifferentiableAt ℝ R z := by
    have p := differentiableAt_pi.mp (differentiableAt_id (𝕜:=ℝ) (x:=z)) i
    exact (E.symm.differentiableAt.restrictScalars ℝ).comp z
      (p.prodMk (b.differentiableAt.comp z (proj_diff hz.1)))
  have tend : Tendsto (fun y => (E y).2) (𝓝 a) (𝓝 u) := by
    simpa only [ea] using d2.continuousAt.tendsto
  have near : ∀ᶠ y in 𝓝 a, g y ∈ coneOf X ∧ R (g y) = y := by
    filter_upwards [d1.continuousAt.eventually_ne (by rw [ea]; exact hi : (E a).1 ≠ 0),
      tend.eventually (w.ot.eventually_mem tu), tend.eventually l,
      tend.eventually (da.continuousAt.eventually_ne j)] with y ny ty ly jy
    have q : projPt (g y) = w.down (E y).2 := by
      rw [e]
      unfold g
      rw [SupportLiftBase.projPt_smul _ ny,normalized_proj jy]
      rfl
    refine ⟨⟨smul_ne_zero ny (normalize_nonzero jy),by rw [q]; exact (w.gt ty).1⟩,?_⟩
    have u' : g y i = (E y).1 := by
      simp [g,normalized,jy]
    have r' : r (w.down (E y).2) = (E y).2 := ly
    rw [show R (g y) = E.symm (g y i,r (projPt (g y))) from rfl,q,r',u']
    exact E.symm_apply_apply _
  have ri : R z = a := by rw [← eq]; exact near.self_of_nhds.2
  refine ⟨g,a,eq,ag,inject_left (r:=R) ag.differentiableAt
    (by rw [eq]; exact dr) (near.mono (fun _ h => h.2.symm)),near.mono (fun _ h => h.1),?_⟩
  intro U o
  have pt : Tendsto projPt (𝓝[coneOf X] z) (𝓝[X] (projPt z)) := tendsto_nhdsWithin_iff.mpr
    ⟨(proj_diff hz.1).continuousAt.continuousWithinAt, (eventually_mem_nhdsWithin).mono fun _ a => a.2⟩
  have up : Tendsto (w.up ∘ projPt) (𝓝[coneOf X] z) (𝓝 u) := (plate_tend t).comp pt
  have mem : U ∈ 𝓝 (R z) := by rwa [ri]
  filter_upwards [pt.eventually (eventually_mem_nhdsWithin),pt.eventually
    (mem_nhdsWithin_of_mem_nhds (w.ov.mem_nhds t.2)), up.eventually l,
    mem_nhdsWithin_of_mem_nhds (dr.continuousAt.preimage_mem_nhds mem),
    mem_nhdsWithin_of_mem_nhds ((continuous_apply i).continuousAt.eventually_ne hi)]
    with y hy yv k hU ny
  refine ⟨R y,hU,?_⟩
  have q := w.left _ ⟨hy,yv⟩
  have ry : r (projPt y) = w.up (projPt y) := (congrArg r q.symm).trans k
  have l' : projPt (f (w.up (projPt y))) = projPt y := by rw [e] at q; exact q
  simp only [g,R,E.apply_symm_apply,ry]; rw [← normalized_eq ny l'.symm,normalized,smul_inv_smul₀ ny]
end HolDisk
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial
local instance degreePieces2 (σ : Type) : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ ℂ) := MvPolynomial.gradedAlgebra
variable {n : ℕ} {a b : Rows}

lemma split_vec (x : Vec n b) : ∃ S : Finset ℕ, ∑ t ∈ S, slice (b:=b) x t = x := by
  let d := Finset.univ.sup (fun j => b.w j + (x j).totalDegree)
  refine ⟨Finset.range (d+1),?_⟩
  funext j
  rw [Finset.sum_apply]
  apply part_total
  intro i h
  have le : b.w j + (x j).totalDegree ≤ d := Finset.le_sup
    (f:=fun j => b.w j + (x j).totalDegree) (Finset.mem_univ j)
  rw [Finset.mem_range]
  omega

lemma generate (M : Submodule (R n) (Vec n b))
    (h : ∀ x ∈ M, ∀ t, slice (b:=b) x t ∈ M) :
    ∃ c : Rows, ∃ A : Grid n b c, Graded A ∧ LinearMap.range A.mulVecLin = M := by
  classical
  let L := {v : Vec n b | v ∈ M ∧ ∃ t, ∀ i, Hom (b.w i) t (v i)}
  have span : Submodule.span (R n) L = M := by
    apply le_antisymm (Submodule.span_le.mpr fun _ m => m.1)
    intro v hv
    obtain ⟨S,e⟩ := split_vec v
    rw [← e]
    exact Submodule.sum_mem _ (fun t _ => Submodule.subset_span ⟨h v hv t,t,fun _ => part_hom _ _ _⟩)
  obtain ⟨B,i,g⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R:=R n) L).mp
    (IsNoetherian.noetherian _)
  choose w hw using fun j : B => (i j.property).2
  let c : Rows := ⟨B,inferInstance,w⟩
  let A : Grid n b c := Matrix.of fun i j => (show ↥B from j).val i
  have rng : Set.range A.col = ↑B := by
    ext y
    exact ⟨by rintro ⟨j,rfl⟩; exact (show ↥B from j).property,fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
  exact ⟨c,A,fun i j => hw j i,by rw [Matrix.range_mulVecLin,rng,← g,span]⟩

lemma next {J : Ideal (R n)} (h : J.IsHomogeneous (homogeneousSubmodule _ _))
    {D : Grid n a b} (d : Graded D) :
    ∃ c : Rows, ∃ E : Grid n b c, Graded E ∧ LinearMap.range E.mulVecLin = syz J D :=
  generate (syz J D) fun _ hv => syz_slice h d hv
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial
local instance degreePieces3 (σ : Type) : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ ℂ) := MvPolynomial.gradedAlgebra
variable {n : ℕ} {J : Ideal (R n)} {a b c : Rows} {D : Grid n a b}
  {G : Grid n b c} {z : Pts n}

structure Complex (n : ℕ) where
  row : ℕ → Rows
  d : ∀ i, Grid n (row i) (row (i+1))
  grade : ∀ i, Graded (d i)

def Resolves (J : Ideal (R n)) (L : Complex n) :=
  ∀ i, LinearMap.range (L.d (i+1)).mulVecLin = syz J (L.d i)

structure Data (n : ℕ) where
  a : Rows
  b : Rows
  d : Grid n a b
  g : Graded d

def Data.more (h : J.IsHomogeneous (homogeneousSubmodule _ _)) (P : Data n) : Data n :=
  let t := FrameSyz.next h P.g
  ⟨P.b,t.choose,t.choose_spec.choose,t.choose_spec.choose_spec.1⟩

def Data.run (h : J.IsHomogeneous (homogeneousSubmodule _ _)) (P : Data n) : ℕ → Data n
  | 0 => P
  | i+1 => (P.run h i).more h

def Data.seq (h : J.IsHomogeneous (homogeneousSubmodule _ _)) (P : Data n) : Complex n where
  row i := (P.run h i).a
  d i := (P.run h i).d
  grade i := (P.run h i).g

lemma Data.resolves (h : J.IsHomogeneous (homogeneousSubmodule _ _)) (P : Data n) :
    Resolves J (P.seq h) :=
  fun i => (FrameSyz.next h (P.run h i).g).choose_spec.choose_spec.2

lemma syz_sq (h : LinearMap.range G.mulVecLin = syz J D) : Squares J D G := by
  intro u
  change G.mulVecLin u ∈ syz J D
  rw [← h]
  exact ⟨u,rfl⟩

lemma syz_get (h : LinearMap.range G.mulVecLin = syz J D) {v} (hv : In J (D *ᵥ v)) :
    ∃ w, G *ᵥ w = v := by
  change v ∈ LinearMap.range G.mulVecLin
  rw [h]
  exact hv

lemma syz_lift (h : LinearMap.range G.mulVecLin = syz J D) : Lift z J D G := by
  intro v hv
  obtain ⟨w,rfl⟩ := syz_get h hv
  exact ⟨1,by simp,w,by rw [one_smul,sub_self]; exact fun i => J.zero_mem⟩

variable {L : Complex n}

lemma shift_many {k : ℕ} (f : Flag z J k) (sq : ∀ i, Squares J (L.d i) (L.d (i+1)))
    (b : ℕ) (l : ∀ i, b ≤ i → Lift z J (L.d i) (L.d (i+1))) :
    ∀ i, b+k ≤ i → Exact z (L.d i) (L.d (i+1)) := by
  induction f generalizing b with
  | stop v h =>
    intro i hi
    exact lift_at v h (sq i) (l i hi)
  | @step J r k a p ih =>
    have s : J ≤ J ⊔ Ideal.span {r} := le_sup_left
    have nextlift : ∀ i, b+1 ≤ i → Lift z (J ⊔ Ideal.span {r}) (L.d i) (L.d (i+1)) := by
      rintro (_|i) hi
      · omega
      exact shift a (sq i) (l i (by omega)) (l (i+1) (by omega))
    exact fun i hi => ih (fun j u => (sq j u).inc s) (b+1) nextlift i (by omega)

theorem high {k : ℕ} (r : Resolves J L) (f : Flag z J k) {i : ℕ} (e : k ≤ i) :
    Exact z (L.d i) (L.d (i+1)) :=
  shift_many f (fun j => syz_sq (r j)) 0 (fun j _ => syz_lift (r j)) i (by omega)
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial
variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J]

open scoped Classical in
def row (e : I → J) (v : I → R n) (j : J) : R n := ∑ i, if e i = j then v i else 0

lemma row_in (e : I → J) (v : I → R n) (i : I) (h : Function.Injective e) :
    row e v (e i) = v i := by
  classical
  simp [row,h.eq_iff]

lemma row_hom (e : I → J) (v : I → R n) (a : ℕ) (w : J → ℕ) (h : Function.Injective e)
    (g : ∀ i, Hom a (w (e i)) (v i)) (j : J) : Hom a (w j) (row e v j) := by
  by_cases q : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := q
    rw [row_in _ _ _ h]
    exact g i
  push Not at q
  exact Or.inl (by simp [row,q])

lemma row_eval (e : I → J) (v : I → R n) (y : J → ℂ) (z : Pts n) :
    (∑ j, eval z (row e v j) * y j) = ∑ i, eval z (v i) * y (e i) := by
  classical
  simp only [row,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro j _ ne
    simp [Ne.symm ne]
  · simp

def std (a : Rows) : Grid n a a := by classical exact 1

lemma std_graded (a : Rows) : Graded (std (n:=n) a) := by
  classical
  intro i j
  by_cases e : i = j
  · subst j
    refine Or.inr ⟨0,by simp,?_⟩
    simpa [std] using (isHomogeneous_C (Fin (n+1)) (1:ℂ))
  exact Or.inl (by simp [std,Matrix.one_apply,e])

lemma std_mul (a : Rows) (z : Pts n) (v : a.I → ℂ) : atP z (std a) *ᵥ v = v := by
  classical
  rw [show atP z (std a) = (1 : Matrix a.I a.I ℂ) by
    ext i j; simp [atP,std,Matrix.one_apply,apply_ite (eval z)]]
  exact Matrix.one_mulVec _

variable (L : Complex n) (m : ℕ)
def evenR : Rows where
  I := Σ i : Fin (m+1), (L.row (2*i.val)).I
  fin := inferInstance
  w i := (L.row (2*i.1.val)).w i.2

def lowerR : Rows where
  I := Σ i : Fin m, (L.row (2*i.val+1)).I
  fin := inferInstance
  w i := (L.row (2*i.1.val+1)).w i.2

abbrev sumR (A B : Rows) : Rows where
  I := A.I ⊕ B.I
  fin := inferInstance
  w := Sum.elim A.w B.w

def oddR := sumR (lowerR L m) (L.row (2*m))
def oddC := sumR (lowerR L m) (L.row (2*m+1))

def lastGrid : Grid n (oddR L m) (oddC L m) :=
  Matrix.fromBlocks (std (lowerR L m)) 0 0 (L.d (2*m))

lemma last_graded : Graded (lastGrid L m) := by
  intro i j
  cases i <;> cases j
  · exact std_graded _ _ _
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact L.grade _ _ _

def evenCol (i : Fin m) (a : (L.row (2*i.val+1+1)).I) : (evenR L m).I := ⟨i.succ,a⟩

def oddCol (i : Fin m) (a : (L.row (2*i.val+1)).I) : (oddR L m).I := Sum.inl ⟨i,a⟩

def up : Grid n (oddR L m) (evenR L m) := Matrix.of (fun a =>
  Sum.elim (fun i : (lowerR L m).I => row (evenCol L m i.1) (L.d (2*i.1.val+1) i.2))
    (fun _ => 0) a)

def downAt (i : Fin (m+1)) : (L.row (2*i.val)).I → (oddR L m).I → R n :=
  Fin.lastCases (motive:=fun j => (L.row (2*j.val)).I → (oddR L m).I → R n)
    (fun a => row Sum.inr (std (L.row (2*m)) a))
    (fun j a => row (oddCol L m j) (L.d (2*j.val) a)) i

def down : Grid n (evenR L m) (oddR L m) := Matrix.of fun i => downAt L m i.1 i.2

lemma even_inj (i : Fin m) : Function.Injective (evenCol L m i) := by
  intro x y h
  unfold evenCol at h
  exact sigma_mk_injective (β:=fun j : Fin (m+1) => (L.row (2*j.val)).I) (i:=i.succ) h

lemma odd_inj (i : Fin m) : Function.Injective (oddCol L m i) := by
  intro x y h
  unfold oddCol at h
  exact sigma_mk_injective (β:=fun j : Fin m => (L.row (2*j.val+1)).I) (i:=i) (Sum.inl.inj h)

lemma up_graded : Graded (up L m) := by
  intro i j
  cases i with
  | inl i =>
    exact row_hom (evenCol L m i.1) (L.d (2*i.1.val+1) i.2)
      ((lowerR L m).w i) (evenR L m).w (even_inj L m i.1)
      (fun a => L.grade (2*i.1.val+1) i.2 a) j
  | inr _ => exact Or.inl rfl

lemma down_graded : Graded (down L m) := by
  rintro ⟨i,x⟩ y
  change Hom ((L.row (2*i.val)).w x) ((oddR L m).w y) (downAt L m i x y)
  induction i using Fin.lastCases with
  | last =>
    rw [downAt,Fin.lastCases_last]
    exact row_hom (J:=(oddR L m).I) Sum.inr (std (n:=n) (L.row (2*m)) x)
      ((L.row (2*m)).w x) (oddR L m).w Sum.inr_injective (fun b => std_graded (L.row (2*m)) x b) y
  | cast i =>
    rw [downAt,Fin.lastCases_castSucc]
    exact row_hom (oddCol L m i) (L.d (2*i.val) x)
      ((L.row (2*i.val)).w x) (oddR L m).w (odd_inj L m i)
      (fun a => L.grade (2*i.val) x a) y
end FrameSyz
end
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial Module
variable {n : ℕ} (z : Pts n) (A B C : Rows) (D : Grid n B C)

def block : Grid n (sumR A B) (sumR A C) :=
  Matrix.fromBlocks (std A) 0 0 D

lemma block_mul (x : A.I ⊕ C.I → ℂ) : atP z (block A B C D) *ᵥ x =
    Sum.elim (x ∘ Sum.inl) (atP z D *ᵥ (x ∘ Sum.inr)) := by
  have eq : atP z (block A B C D) = Matrix.fromBlocks (atP z (std A)) 0 0 (atP z D) := by
    ext i j
    cases i <;> cases j <;> simp [atP,block]
  rw [eq,fromBlocks_mulVec,std_mul,zero_mulVec,zero_mulVec,zero_add,add_zero]

lemma block_iff (y : A.I ⊕ B.I → ℂ) :
    y ∈ (atP z (block A B C D)).mulVecLin.range ↔
      y ∘ Sum.inr ∈ (atP z D).mulVecLin.range := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x ∘ Sum.inr,by rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,block_mul]; rfl⟩
  rintro ⟨v,hv⟩
  refine ⟨Sum.elim (y ∘ Sum.inl) v,?_⟩
  rw [Matrix.mulVecLin_apply,block_mul]
  change atP z D *ᵥ v = y ∘ Sum.inr at hv
  change Sum.elim (y ∘ Sum.inl) (atP z D *ᵥ v) = y
  rw [hv]
  funext i
  cases i <;> rfl

set_option maxHeartbeats 1000000 in
lemma block_rank : (atP z (block A B C D)).rank = Fintype.card A.I + (atP z D).rank := by
  let U := (atP z (block A B C D)).mulVecLin.range
  let W := (atP z D).mulVecLin.range
  let e : U ≃ₗ[ℂ] ((A.I → ℂ) × W) := {
    toFun := fun y => (y.val ∘ Sum.inl,⟨y.val ∘ Sum.inr,(block_iff z A B C D y.val).mp y.property⟩)
    invFun := fun p => ⟨Sum.elim p.1 p.2.val,(block_iff z A B C D _).mpr p.2.property⟩
    left_inv := by
      intro y
      apply Subtype.ext
      funext i
      cases i <;> rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change finrank ℂ U = Fintype.card A.I + finrank ℂ W
  rw [e.finrank_eq,Module.finrank_prod,Module.finrank_pi]

lemma std_rank : (atP z (std A)).rank = Fintype.card A.I := by
  rw [Matrix.rank,LinearMap.range_eq_top_of_surjective _ (fun y => ⟨y,std_mul A z y⟩),
    finrank_top,Module.finrank_pi]
end FrameSyz
end
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial Module
variable {n : ℕ} (L : Complex n) (m : ℕ) (z : Pts n)

def E (i : Fin (m+1)) (x : (L.row (2*i.val)).I) : (evenR L m).I := ⟨i,x⟩

lemma up_low (x : (evenR L m).I → ℂ) (i : Fin m) :
    (atP z (up L m) *ᵥ x) ∘ oddCol L m i =
    atP z (L.d (2*i.val+1)) *ᵥ (x ∘ E L m i.succ) := by
  funext j
  exact row_eval (evenCol L m i) (L.d (2*i.val+1) j) x z

lemma up_last (x : (evenR L m).I → ℂ) (i : (L.row (2*m)).I) :
    (atP z (up L m) *ᵥ x) (Sum.inr i) = 0 := by
  change (∑ j, eval z 0 * x j) = 0
  simp

lemma down_low (x : (oddR L m).I → ℂ) (i : Fin m) :
    (atP z (down L m) *ᵥ x) ∘ E L m i.castSucc =
    atP z (L.d (2*i.val)) *ᵥ (x ∘ oddCol L m i) := by
  funext j
  change (∑ y,eval z (downAt L m i.castSucc j y)*x y) = _
  rw [downAt,Fin.lastCases_castSucc]
  exact row_eval (oddCol L m i) (L.d (2*i.val) j) x z

lemma down_last (x : (oddR L m).I → ℂ) :
    (atP z (down L m) *ᵥ x) ∘ E L m (Fin.last m) = x ∘ Sum.inr := by
  funext j
  change (∑ y,eval z (downAt L m (Fin.last m) j y)*x y) = _
  rw [downAt,Fin.lastCases_last]
  exact (row_eval Sum.inr (std (n:=n) (L.row (2*m)) j) x z).trans
    (congrFun (std_mul (L.row (2*m)) z (x ∘ Sum.inr)) j)

lemma down_squares {J : Ideal (R n)} (h : Resolves J L) (vj : Van z J)
    (x : (oddR L m).I → ℂ)
    (last : x ∘ Sum.inr ∈ (atP z (L.d (2*m))).mulVecLin.range) :
    atP z (up L m) *ᵥ (atP z (down L m) *ᵥ x) = 0 := by
  have pull (i : Fin (m+1)) : ∃ u, atP z (L.d (2*i.val)) *ᵥ u =
      (atP z (down L m) *ᵥ x) ∘ E L m i := by
    induction i using Fin.lastCases with
    | last => rw [down_last]; exact last
    | cast i => exact ⟨_,(down_low _ _ _ _ i).symm⟩
  funext q
  cases q with
  | inr k => exact up_last _ _ _ _ k
  | inl w =>
    obtain ⟨i,j⟩ := w
    obtain ⟨u,b⟩ := pull i.succ
    have e := up_low L m z (atP z (down L m) *ᵥ x) i
    rw [← b] at e
    exact congrFun (e.trans (squares_at vj (syz_sq (h (2*i.val+1))) u)) j

lemma down_kernel (e : ∀ i, Exact z (L.d i) (L.d (i+1)))
    (x : (oddR L m).I → ℂ) (b : atP z (down L m) *ᵥ x = 0) :
    ∃ y, atP z (up L m) *ᵥ y = x := by
  have last := down_last L m z x
  rw [b] at last
  have eq (i : Fin m) : ∃ y, atP z (L.d (2*i.val+1)) *ᵥ y = x ∘ oddCol L m i := by
    apply (e (2*i.val) _).mp
    rw [← down_low,b]
    rfl
  choose y hy using eq
  let g : (i : Fin (m+1)) → ((L.row (2*i.val)).I → ℂ) :=
    Fin.cases (motive:=fun i => (L.row (2*i.val)).I → ℂ) 0 y
  let G : (evenR L m).I → ℂ := fun k => g k.1 k.2
  have mid (i : Fin m) : G ∘ E L m i.succ = y i := by
    change g i.succ = y i
    exact Fin.cases_succ _
  refine ⟨G,?_⟩
  funext q
  cases q with
  | inr j => exact (up_last L m z G j).trans (congrFun last j)
  | inl k =>
    obtain ⟨i,j⟩ := k
    have h := up_low L m z G i
    rw [mid,hy] at h
    exact congrFun h j
end FrameSyz
end
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial
local instance degreePieces4 (σ : Type) : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ ℂ) := MvPolynomial.gradedAlgebra
variable {n : ℕ} {J : Ideal (R n)} {a b c : Rows} {D : Grid n a b}

def dummy (t : ℕ) : Rows := ⟨Fin t,inferInstance,fun _ => 0⟩

lemma next_big (h : J.IsHomogeneous (homogeneousSubmodule _ _)) (g : Graded D) (t : ℕ) :
    ∃ c : Rows, ∃ E : Grid n b c, Graded E ∧ LinearMap.range E.mulVecLin = syz J D ∧
    t ≤ Fintype.card c.I := by
  obtain ⟨e,E,d,r⟩ := FrameSyz.next h g
  let M : Grid n b (sumR e (dummy t)) := Matrix.fromCols E 0
  refine ⟨_,M,?_,?_,?_⟩
  · intro i j
    cases j with
    | inl a => exact d i a
    | inr _ => exact Or.inl rfl
  · rw [← r]
    apply Submodule.ext
    intro x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y ∘ Sum.inl,by simp [M,Matrix.fromCols_mulVec]⟩
    rintro ⟨y,rfl⟩
    refine ⟨Sum.elim y 0,?_⟩
    unfold M
    rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,Matrix.fromCols_mulVec,Matrix.zero_mulVec,add_zero]
    rfl
  change t ≤ Fintype.card (e.I ⊕ Fin t)
  simp

variable (t : ℕ)

def Data.moreBig (h : J.IsHomogeneous (homogeneousSubmodule _ _)) (P : Data n) : Data n :=
  let u := next_big h P.g t
  ⟨P.b,u.choose,u.choose_spec.choose,u.choose_spec.choose_spec.1⟩

def Data.runBig (t : ℕ) (h : J.IsHomogeneous (homogeneousSubmodule _ _)) (P : Data n) : ℕ → Data n
  | 0 => P
  | i+1 => (P.runBig t h i).moreBig t h

def Data.seqBig (h : J.IsHomogeneous (homogeneousSubmodule _ _)) (P : Data n) : Complex n where
  row i := (P.runBig t h i).a
  d i := (P.runBig t h i).d
  grade i := (P.runBig t h i).g

lemma Data.resolvesBig (h : J.IsHomogeneous (homogeneousSubmodule _ _)) (P : Data n) :
    Resolves J (P.seqBig t h) :=
  fun i => (next_big h (P.runBig t h i).g t).choose_spec.choose_spec.2.1

lemma Data.lowerBig (h : J.IsHomogeneous (homogeneousSubmodule _ _)) (P : Data n) (i : ℕ) :
    t ≤ Fintype.card ((P.seqBig t h).row (i+2)).I :=
  (next_big h (P.runBig t h i).g t).choose_spec.choose_spec.2.2

lemma even_succ (L : Complex n) (m : ℕ) :
    Fintype.card (evenR L (m+1)).I =
    Fintype.card (evenR L m).I + Fintype.card (L.row (2*m+2)).I := by
  unfold evenR
  simp only [Fintype.card_sigma]
  rw [Fin.sum_univ_castSucc]
  rfl

lemma odd_succ (L : Complex n) (m : ℕ) :
    Fintype.card (lowerR L (m+1)).I =
    Fintype.card (lowerR L m).I + Fintype.card (L.row (2*m+1)).I := by
  unfold lowerR
  simp only [Fintype.card_sigma]
  rw [Fin.sum_univ_castSucc]
  rfl

lemma card_balance {L : Complex n} {z : Pts n}
    (base : (atP z (L.d 0)).rank = Fintype.card (L.row 0).I)
    (ex : ∀ i, Exact z (L.d i) (L.d (i+1))) (m : ℕ) :
    Fintype.card (evenR L m).I =
    Fintype.card (lowerR L m).I + (atP z (L.d (2*m))).rank := by
  induction m with
  | zero =>
    unfold lowerR evenR
    simp only [Fintype.card_sigma]
    simp [base]
  | succ m ih =>
    rw [even_succ,odd_succ,ih,Nat.mul_succ]
    have q := exact_rank (ex (2*m))
    have r := exact_rank (ex (2*m+1))
    change (atP z (L.d (2*m+1))).rank + (atP z (L.d (2*m+2))).rank = Fintype.card (L.row (2*m+2)).I at r
    omega
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial
variable {n : ℕ} {J : Ideal (R n)} {a b c : Rows} {D : Grid n a b}
  {G : Grid n b c} {z : Pts n}

def Split (z : Pts n) (J : Ideal (R n)) (D : Grid n a b) :=
  ∃ t, eval z t ≠ 0 ∧ ∃ R : Grid n b a, ∀ v, In J (D *ᵥ (t • v - R *ᵥ (D *ᵥ v)))

lemma solve_cols (h : LinearMap.range G.mulVecLin = syz J D) {e : Rows} (B : Grid n b e)
    (j : ∀ v, In J (D *ᵥ (B *ᵥ v))) :
    ∃ A : Grid n c e, G*A = B := by
  classical
  choose w hw using fun i => syz_get h (j (Pi.single i 1))
  let A : Grid n c e := Matrix.of fun i k => w k i
  refine ⟨A,?_⟩
  apply Matrix.ext
  intro i k
  have q := hw k
  rw [Matrix.mulVec_single_one] at q
  exact congrFun q i

lemma Split.step (q : Split z J D) (h : LinearMap.range G.mulVecLin = syz J D) :
    Split z J G := by
  classical
  obtain ⟨t,ne,R,l⟩ := q
  let B : Grid n b b := t • (1 : Grid n b b) - R*D
  have e (v) : B *ᵥ v = t • v - R *ᵥ (D *ᵥ v) := by
    unfold B
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec]
  obtain ⟨A,ha⟩ := solve_cols h B (fun v => by rw [e]; exact l v)
  refine ⟨t,ne,A,?_⟩
  intro v
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec _ G A,ha,e,sub_sub_cancel]
  exact (syz_sq h v).mul R

set_option maxHeartbeats 800000 in
lemma Split.residue (q : Split z J D) (h : LinearMap.range G.mulVecLin = syz J D)
    (v : Van z J) : Exact z D G := by
  intro x
  constructor
  · intro a
    obtain ⟨t,ne,R,l⟩ := q
    obtain ⟨w,ew⟩ := syz_get h (l (C ∘ x))
    have e : atP z G *ᵥ (eval z ∘ w) = eval z t • x := by
      rw [← map_at,ew]
      have eq : eval z ∘ (R *ᵥ (D *ᵥ (C ∘ x))) = 0 := by
        rw [map_at,at_const,a,Matrix.mulVec_zero]
      funext i
      simp only [Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,eval_C]
      have t' := congrFun eq i
      simp only [Function.comp_apply, Pi.zero_apply] at t'
      rw [t',sub_zero]
    exact ⟨(eval z t)⁻¹ • (eval z ∘ w),by rw [Matrix.mulVec_smul,e,inv_smul_smul₀ ne]⟩
  rintro ⟨w,rfl⟩
  exact squares_at v (syz_sq h) w

theorem split_all {L : Complex n} (r : Resolves J L) (h : Split z J (L.d 0)) (v : Van z J)
    (i : ℕ) : Exact z (L.d i) (L.d (i+1)) := by
  have t (j : ℕ) : Split z J (L.d j) := by
    induction j with
    | zero => exact h
    | succ j ih => exact ih.step (r j)
  exact (t i).residue (r i) v

def one : Rows := ⟨Unit,inferInstance,fun _ => 0⟩

lemma first_split {D : Grid n one b} (v : Vec n b) (h : eval z ((D *ᵥ v) ()) ≠ 0) :
    Split z J D := by
  let R : Grid n b one := Matrix.of fun i _ => v i
  refine ⟨_,h,R,?_⟩
  intro w
  have e : R *ᵥ (D *ᵥ w) = ((D *ᵥ w) ()) • v := by
    funext i
    change (∑ j : Unit, v i * (D *ᵥ w) j) = (D *ᵥ w) () * v i
    simp [mul_comm]
  rw [e,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul]
  intro i
  change (D *ᵥ v) () * (D *ᵥ w) i - (D *ᵥ w) () * (D *ᵥ v) i ∈ J
  cases i
  rw [mul_comm,sub_self]
  exact J.zero_mem
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial Module SupportDimension OMA.S_wp_hodge_conjecture
local instance degreePieces5 (σ : Type) : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ ℂ) := MvPolynomial.gradedAlgebra
variable {n : ℕ} {J : Ideal (R n)} {z : Pts n} {K X : Set (HSpace n)} {a : Rows}

def equations (K : Set (HSpace n)) : Set (R n) :=
  {f | (∃ d, f.IsHomogeneous d) ∧ ∀ z ∈ coneOf K, eval z f = 0}

def ideal (K : Set (HSpace n)) : Ideal (R n) := Ideal.span (equations K)

lemma homogeneous (K : Set (HSpace n)) :
    (ideal K).IsHomogeneous (homogeneousSubmodule _ _) :=
  Ideal.homogeneous_span _ _ (fun _ h => h.1)

lemma van (h : z ∈ coneOf K) : Van z (ideal K) :=
  Ideal.span_le.mpr fun f hf => hf.2 z h

lemma ideal_mono (i : K ⊆ X) : ideal X ≤ ideal K :=
  Ideal.span_mono (fun _ h => ⟨h.1,fun _ a => h.2 _ ⟨a.1,i a.2⟩⟩)

lemma out (k : ProjAlg n K) (nz : z ≠ 0) (h : projPt z ∉ K) :
    ∃ f ∈ ideal K, eval z f ≠ 0 := by
  obtain ⟨S,a,e⟩ := k
  by_contra! b
  apply h
  refine (e _).mpr ⟨z,nz,rfl,?_⟩
  intro f hf
  apply b
  apply Ideal.subset_span
  refine ⟨a _ hf,?_⟩
  intro w hw
  obtain ⟨u,nu,eq,v⟩ := (e _).mp hw.2
  obtain ⟨s,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 nu eq.symm
  obtain ⟨d,hd⟩ := a f hf
  rw [Facts.eval_smul hd,v _ hf,mul_zero]

def rangeIdeal (J : Ideal (R n)) : Submodule (R n) (Vec n one) where
  carrier := {v | v () ∈ J}
  zero_mem' := J.zero_mem
  add_mem' := fun h g => J.add_mem h g
  smul_mem' := fun _ _ h => J.smul_mem _ h

lemma seed (K : Set (HSpace n)) :
    ∃ b : Rows, ∃ D : Grid n one b, Graded D ∧ D.mulVecLin.range = rangeIdeal (ideal K) :=
  generate _ (fun x hx t => part_mem (homogeneous K) (f:=x ()) hx 0 t)

lemma seed_out {D : Grid n one a} (e : D.mulVecLin.range = rangeIdeal (ideal K))
    (k : ProjAlg n K) (nz : z ≠ 0) (h : projPt z ∉ K) :
    Split z J D ∧ (atP z D).rank = Fintype.card one.I := by
  obtain ⟨f,hf,t⟩ := out k nz h
  obtain ⟨v,hv⟩ : (fun _ : one.I => f) ∈ D.mulVecLin.range := by rw [e]; exact hf
  have ne : eval z ((D *ᵥ v) ()) ≠ 0 := by
    rw [show D *ᵥ v = _ from hv]
    exact t
  refine ⟨first_split v ne,?_⟩
  have eq : atP z D *ᵥ (eval z ∘ v) = fun _ => eval z f := by
    rw [← map_at,show D *ᵥ v = _ from hv]
    rfl
  have surj : Function.Surjective (atP z D).mulVecLin := by
    intro w
    refine ⟨(w () / eval z f) • (eval z ∘ v),?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_smul,eq]
    funext i
    cases i
    exact div_mul_cancel₀ _ t
  rw [Matrix.rank,LinearMap.range_eq_top_of_surjective _ surj,finrank_top,Module.finrank_pi]
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial Filter Topology Module
variable {n : ℕ} {a b c : Rows} {D : Grid n a b} {G : Grid n b c}
  {z : Pts n} {X K : Set (Pts n)}

lemma lower (D : Grid n a b) (z : Pts n) :
    ∀ᶠ y in 𝓝 z, (atP z D).rank ≤ (atP y D).rank := by
  let L := fun y => (atP y D).mulVecLin
  let B := Module.finBasis ℂ (L z).range
  choose v hv using fun i => (B i).property
  let f := fun y i => (L y) (v i)
  have e : f z = (L z).range.subtype ∘ B := funext hv
  have li : LinearIndependent ℂ (f z) := by
    rw [e]
    exact B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have t : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous fun y => ∑ l, eval y (D j l) * v i l
    exact continuous_finsetSum _ (fun _ _ => (MvPolynomial.continuous_eval _).mul continuous_const)
  filter_upwards [t.continuousAt.eventually li.eventually] with y hy
  let u := fun i => (⟨_,v i,rfl⟩ : (L y).range)
  have a : LinearIndependent ℂ u := LinearIndependent.of_comp (L y).range.subtype hy
  exact (Fintype.card_fin _).symm.le.trans a.fintype_card_le_finrank

lemma locally_fixed (ex : ∀ y ∈ X, Exact y D G) (hz : z ∈ X) :
    ∀ᶠ y in 𝓝[X] z, (atP z D).rank = (atP y D).rank := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lower D z),
    mem_nhdsWithin_of_mem_nhds (lower G z)] with y hy a b
  have t := exact_rank (ex z hz)
  have u := exact_rank (ex y hy)
  omega

lemma constant_by_density (ex : ∀ y ∈ X, Exact y D G)
    (dense : X ⊆ closure (X ∩ Kᶜ)) (r : ℕ)
    (eq : ∀ z ∈ X ∩ Kᶜ, (atP z D).rank = r) : ∀ z ∈ X, (atP z D).rank = r := by
  intro z hz
  obtain ⟨D',o,t,u⟩ := mem_nhdsWithin.mp (locally_fixed ex hz)
  obtain ⟨y,hy,m⟩ := mem_closure_iff.mp (dense hz) D' o t
  exact (show (atP z D).rank = (atP y D).rank from u ⟨hy,m.1⟩).trans (eq y m)
end FrameSyz
end
end

section
open OMA.S_wp_hodge_conjecture Matrix Module MvPolynomial PosForm
noncomputable section
namespace GradedImage

variable {n p s q r D : ℕ}

/-- A homogeneous presentation with columns of weight a and rows of weight b.
A negative degree can occur only for a zero entry. -/
structure Presentation (n p s : ℕ) where
  a : Fin s → ℕ
  b : Fin p → ℕ
  A : Pol n p s
  homogeneous : ∀ i j, A i j = 0 ∨ ∃ d, b i + d = a j ∧ (A i j).IsHomogeneous d

abbrev Slots (n s q : ℕ) := Fin s × Fin (n+1) ↪ Fin q

variable (P : Presentation n p s) (ι : Slots n s q)

def inflate (D : ℕ) : Pol n (p*(n+1)) q :=
  fun h c =>
    let i := (finProdFinEquiv.symm h).1
    let u := (finProdFinEquiv.symm h).2
    ∑ j, ∑ v : Fin (n+1), if ι (j,v) = c then
      X u ^ P.b i * P.A i j * X v ^ (D - P.a j) else 0

lemma homogeneous_inflate (hD : ∀ j, P.a j ≤ D) (h c) :
    (inflate P ι D h c).IsHomogeneous D := by
  let i : Fin p := (finProdFinEquiv.symm h).1
  let u : Fin (n+1) := (finProdFinEquiv.symm h).2
  change (∑ j, ∑ v : Fin (n+1), if ι (j,v) = c then
      X u ^ P.b i * P.A i j * X v ^ (D - P.a j) else 0).IsHomogeneous D
  refine IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.sum _ _ _ fun v _ => ?_
  split
  · rcases P.homogeneous i j with z | ⟨d,hd,hA⟩
    · rw [z,mul_zero,zero_mul]; exact isHomogeneous_zero _ _ _
    have h := (((isHomogeneous_X (R:=ℂ) u).pow (P.b i)).mul hA).mul
      ((isHomogeneous_X (R:=ℂ) v).pow (D - P.a j))
    have le := hD j
    rwa [one_mul,one_mul,show P.b i+d+(D-P.a j) = D by omega] at h
  · exact isHomogeneous_zero _ _ _

def expand (z : HChartSpace (n+1)) : HChartSpace p →ₗ[ℂ] HChartSpace (p*(n+1)) where
  toFun x h := z (finProdFinEquiv.symm h).2 ^ P.b (finProdFinEquiv.symm h).1 *
    x (finProdFinEquiv.symm h).1
  map_add' _ _ := by ext h; simp [mul_add]
  map_smul' _ _ := by ext h; simp [mul_left_comm]

theorem expand_injective {z : HChartSpace (n+1)} (hz : z ≠ 0) :
    Function.Injective (expand P z) := by
  obtain ⟨u,hu⟩ : ∃ u, z u ≠ 0 := Function.ne_iff.mp hz
  intro x y e
  ext i
  have ee := congrFun e (finProdFinEquiv (i,u))
  simp only [expand, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply] at ee
  exact mul_left_cancel₀ (pow_ne_zero (P.b i) hu) ee

def contract (D : ℕ) (z : HChartSpace (n+1)) : HChartSpace q →ₗ[ℂ] HChartSpace s where
  toFun x j := ∑ v, z v ^ (D - P.a j) * x (ι (j,v))
  map_add' _ _ := by ext h; simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by ext h; simp [Finset.mul_sum,mul_left_comm]

theorem contract_surjective (D : ℕ) {z : HChartSpace (n+1)} (hz : z ≠ 0) :
    Function.Surjective (contract P ι D z) := by
  obtain ⟨u,hu⟩ : ∃ u, z u ≠ 0 := Function.ne_iff.mp hz
  intro x
  let y : Fin s × Fin (n+1) → ℂ := fun a =>
    if a.2 = u then x a.1 / z u^(D - P.a a.1) else 0
  refine ⟨Function.extend ι y 0,?_⟩
  ext j
  simp [contract,ι.injective.extend_apply,y,mul_ite,mul_div_cancel₀ _ (pow_ne_zero _ hu)]

lemma factor (D : ℕ) (z : HChartSpace (n+1)) :
    (PosForm.A (inflate P ι D) z).mulVecLin =
      (expand P z).comp ((PosForm.A P.A z).mulVecLin.comp (contract P ι D z)) := by
  apply LinearMap.ext
  intro x
  ext h
  let i : Fin p := (finProdFinEquiv.symm h).1
  let u : Fin (n+1) := (finProdFinEquiv.symm h).2
  simp only [LinearMap.comp_apply,expand,contract,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,PosForm.A,Matrix.of_apply,inflate,
    map_sum,map_mul,map_pow,eval_X,apply_ite,map_zero,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  simp [Finset.mul_sum,mul_assoc]

theorem rank (D : ℕ) {z : HChartSpace (n+1)} (hz : z ≠ 0) :
    (PosForm.A (inflate P ι D) z).rank = (PosForm.A P.A z).rank := by
  unfold Matrix.rank
  rw [factor, LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (contract_surjective P ι D hz))]
  exact (Submodule.equivMapOfInjective _ (expand_injective P hz) _).finrank_eq.symm

end GradedImage

end
open OMA.S_wp_hodge_conjecture Matrix Module PosForm
noncomputable section
namespace GradedImage
variable {n p p' s s' q r D : ℕ} (P : Presentation n p s) (Q : Presentation n p' s')
  (ι : Slots n s q) (κ : Slots n s' q)

def IndependentColumns (M : Pol n p q) (B : Pol n p' q) : Prop :=
  ∀ z, z ≠ 0 →
    ∀ a ∈ (A M z).mulVecLin.range, ∀ b ∈ (A B z).mulVecLin.range,
    ∃ w : HChartSpace q, A M z *ᵥ w = a ∧ A B z *ᵥ w = b

lemma independent_inflate (sep : ∀ i j, ι i ≠ κ j) (D : ℕ) :
    IndependentColumns (inflate P ι D) (inflate Q κ D) := by
  intro z _ a ha b hb
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  classical
  let w : HChartSpace q := fun i => if ∃ h, ι h = i then x i else y i
  have ex : contract P ι D z w = contract P ι D z x := by
    ext i
    simp only [contract,LinearMap.coe_mk,AddHom.coe_mk]
    apply Finset.sum_congr rfl
    intro v _
    exact congrArg (_ * ·) (if_pos (show ∃ h, ι h = ι (i,v) from ⟨_,rfl⟩) :
      w (ι (i,v)) = x (ι (i,v)))
  have ey : contract Q κ D z w = contract Q κ D z y := by
    ext i
    simp only [contract,LinearMap.coe_mk,AddHom.coe_mk]
    apply Finset.sum_congr rfl
    intro v _
    have g : ¬∃ h, ι h = κ (i,v) := by rintro ⟨h,e⟩; exact sep h _ e
    exact congrArg (_ * ·) (if_neg g : w (κ (i,v)) = y (κ (i,v)))
  refine ⟨w,?_,?_⟩
  · rw [← Matrix.mulVecLin_apply,factor,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,LinearMap.comp_apply,ex]
  · rw [← Matrix.mulVecLin_apply,factor,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,LinearMap.comp_apply,ey]

theorem common_slots (n s s' : ℕ) :
    ∃ q, ∃ ι : Slots n s q, ∃ κ : Slots n s' q, ∀ i j, ι i ≠ κ j := by
  refine ⟨s*(n+1)+s'*(n+1),
    finProdFinEquiv.toEmbedding.trans (Fin.castAddEmb _),
    finProdFinEquiv.toEmbedding.trans (Fin.natAddEmb _),?_⟩
  intro i j e
  have he := congrArg Fin.val e
  change (finProdFinEquiv i).val = s*(n+1) + (finProdFinEquiv j).val at he
  omega

end GradedImage

end
open OMA.S_wp_hodge_conjecture Matrix Module PosForm
noncomputable section
namespace GradedImage
variable {n p p' q D r : ℕ}

def stack (x : HChartSpace p) (y : HChartSpace p') : HChartSpace (p+p') :=
  fun i => Sum.elim x y (finSumFinEquiv.symm i)

lemma stack_sq (x : HChartSpace p) (y : HChartSpace p') :
    ∑ i, ‖stack x y i‖ ^ 2 = (∑ i, ‖x i‖ ^ 2) + ∑ j, ‖y j‖ ^ 2 := by
  rw [← finSumFinEquiv.sum_comp (fun i => ‖stack x y i‖ ^ 2),Fintype.sum_sum_type]
  simp only [stack,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

def mix (a b c : ℂ) (T : HChartSpace p' →ₗ[ℂ] HChartSpace p)
    (L : HChartSpace q →ₗ[ℂ] HChartSpace p) (R : HChartSpace q →ₗ[ℂ] HChartSpace p') :
    HChartSpace q →ₗ[ℂ] HChartSpace (p+p') where
  toFun w := stack (a • L w + b • T (R w)) (c • R w)
  map_add' x y := by
    ext i
    simp only [stack,map_add,smul_add,Pi.add_apply]
    cases finSumFinEquiv.symm i <;> simp [add_assoc,add_left_comm]
  map_smul' k x := by
    ext i
    simp only [stack,map_smul,RingHom.id_apply,Pi.smul_apply]
    cases finSumFinEquiv.symm i <;> simp [mul_add,mul_left_comm]

lemma mix_zero_left (b c : ℂ) (T : HChartSpace p' →ₗ[ℂ] HChartSpace p)
    (L : HChartSpace q →ₗ[ℂ] HChartSpace p) (R : HChartSpace q →ₗ[ℂ] HChartSpace p') :
    mix 0 b c T L R = (mix 0 b c T (0 : HChartSpace p' →ₗ[ℂ] HChartSpace p)
      LinearMap.id).comp R := by
  apply LinearMap.ext
  intro w
  simp [mix]

lemma mix_zero_right (a b : ℂ) (T : HChartSpace p' →ₗ[ℂ] HChartSpace p)
    (L : HChartSpace q →ₗ[ℂ] HChartSpace p) (R : HChartSpace q →ₗ[ℂ] HChartSpace p') :
    mix a b 0 T L R = (mix 1 0 0 T LinearMap.id 0).comp (a • L + b • T.comp R) := by
  apply LinearMap.ext
  intro w
  simp [mix]

lemma range_mix (a b c : ℂ) (hac : a = 0 ∨ c = 0) (hsum : a+b+c = 1)
    (T : HChartSpace p' →ₗ[ℂ] HChartSpace p)
    (L : HChartSpace q →ₗ[ℂ] HChartSpace p) (R : HChartSpace q →ₗ[ℂ] HChartSpace p')
    (left : finrank ℂ L.range = r) (right : finrank ℂ R.range = r)
    (eq : (T.comp R).range = L.range)
    (sep : ∀ x ∈ L.range, ∀ y ∈ R.range, ∃ w, L w = x ∧ R w = y) :
    finrank ℂ (mix a b c T L R).range = r := by
  by_cases hc : c = 0
  · subst c
    rw [mix_zero_right, LinearMap.range_comp]
    have inj : Function.Injective (mix 1 0 0 T (LinearMap.id : HChartSpace p →ₗ[ℂ] _) 0) := by
      intro x y e
      ext i
      have h := congrFun e (finSumFinEquiv (Sum.inl i))
      simpa only [mix,LinearMap.coe_mk,AddHom.coe_mk,stack,Equiv.symm_apply_apply,Sum.elim_inl,
        LinearMap.id_apply,one_smul,zero_smul,add_zero] using h
    rw [← (Submodule.equivMapOfInjective _ inj _).finrank_eq]
    have rng : (a • L + b • T.comp R).range = L.range := by
      ext x
      constructor
      · rintro ⟨w,rfl⟩
        apply L.range.add_mem
        · exact L.range.smul_mem _ (LinearMap.mem_range_self L w)
        · exact L.range.smul_mem _ (eq ▸ LinearMap.mem_range_self (T.comp R) w)
      intro hx
      have hy := hx
      rw [← eq] at hy
      obtain ⟨w,hw⟩ := hy
      obtain ⟨v,hv,hu⟩ := sep _ hx _ (LinearMap.mem_range_self R w)
      refine ⟨v,?_⟩
      simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,hv,hu]
      change T (R w) = x at hw
      rw [hw,← add_smul,show a+b=1 from (add_zero _).symm.trans hsum,one_smul]
    rw [rng,left]
  · have ha := hac.resolve_right hc
    subst a
    rw [mix_zero_left,LinearMap.range_comp]
    have inj : Function.Injective (mix 0 b c T 0 (LinearMap.id : HChartSpace p' →ₗ[ℂ] _)) := by
      intro x y e
      ext i
      have h := congrFun e (finSumFinEquiv (Sum.inr i))
      simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,stack,Equiv.symm_apply_apply,Sum.elim_inr,
        LinearMap.id_apply, Pi.smul_apply,smul_eq_mul] at h
      exact mul_left_cancel₀ hc h
    rw [← (Submodule.equivMapOfInjective _ inj _).finrank_eq,right]

end GradedImage

end
open OMA.S_wp_hodge_conjecture Matrix Module PosForm MvPolynomial
noncomputable section
namespace GradedImage
variable {n p p' q D r : ℕ}
variable (M : Pol n p q) (B : Pol n p' q)
variable (T : HChartSpace p' →ₗ[ℂ] HChartSpace p) (a b c : ℂ)

def pencil : Pol n (p+p') q :=
  fun h j => Sum.elim
    (fun i => C a * M i j + C b * ∑ l, C (T (Pi.single l 1) i) * B l j)
    (fun i => C c * B i j) (finSumFinEquiv.symm h)

lemma pencil_degree (hm : ∀ i j, (M i j).IsHomogeneous D)
    (hb : ∀ i j, (B i j).IsHomogeneous D) (i j) :
    (pencil M B T a b c i j).IsHomogeneous D := by
  unfold pencil
  cases finSumFinEquiv.symm i with
  | inl k =>
    simp only [Sum.elim_inl]
    apply IsHomogeneous.add ((hm k j).C_mul a)
    apply IsHomogeneous.C_mul
    exact IsHomogeneous.sum _ _ _ fun l _ => (hb l j).C_mul _
  | inr k => exact (hb k j).C_mul _

lemma pencil_eval (z : HChartSpace (n+1)) :
    (A (pencil M B T a b c) z).mulVecLin =
      mix a b c T (A M z).mulVecLin (A B z).mulVecLin := by
  apply LinearMap.ext
  intro w
  ext i
  simp only [mix,stack,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mulVecLin_apply,A,Matrix.mulVec,
    dotProduct,Matrix.of_apply,pencil]
  cases finSumFinEquiv.symm i with
  | inl k =>
    simp only [Sum.elim_inl,map_add,map_mul,eval_C,map_sum,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib]
    congr 1
    · simp [Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum,mul_assoc]
    have aux (x : HChartSpace p') : T x k = ∑ l, T (Pi.single l 1) k * x l := by
      have hx : ∑ l, x l • (Pi.single l (1:ℂ) : HChartSpace p') = x := by
        ext i
        simp [Finset.sum_apply,Pi.single_apply]
      have e := congrArg (fun y => T y k) hx
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
      rw [← e]
      apply Finset.sum_congr rfl
      intro l _
      exact mul_comm _ _
    rw [aux]
    simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  | inr k => simp [Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum,mul_assoc]

lemma pencil_left :
    classify (pencil M B T 1 0 0) = classify M := by
  ext x v
  change form _ _ _ = form _ _ _
  unfold form
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mulVecLin_apply,pencil_eval]
  change ∑ j, ‖stack _ _ j‖ ^ 2 = _
  rw [stack_sq]
  simp

lemma pencil_right :
    classify (pencil M B T 0 0 1) = classify B := by
  ext x v
  change form _ _ _ = form _ _ _
  unfold form
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mulVecLin_apply,pencil_eval]
  change ∑ j, ‖stack _ _ j‖ ^ 2 = _
  rw [stack_sq]
  simp

end GradedImage

end
open OMA.S_wp_hodge_conjecture Matrix Module PosForm MvPolynomial
noncomputable section
namespace GradedImage
variable {n p p' q D r : ℕ}
variable {U : Type} [TopologicalSpace U]
variable (M : Pol n p q) (B : Pol n p' q)
variable (T : U → HChartSpace p' →ₗ[ℂ] HChartSpace p)
variable (e : C(U,HSpace n))

def α (t : unitInterval) : ℂ := ((max (1 - 2 * t.val) 0 : ℝ) : ℂ)
def γ (t : unitInterval) : ℂ := ((max (2 * t.val - 1) 0 : ℝ) : ℂ)
def β (t : unitInterval) : ℂ := 1 - α t - γ t

lemma exclusive (t : unitInterval) : α t = 0 ∨ γ t = 0 := by
  rcases le_total 1 (2 * t.val) with h | h
  · left
    simp only [α,max_eq_right (sub_nonpos.mpr h),Complex.ofReal_zero]
  · right
    simp only [γ,max_eq_right (sub_nonpos.mpr h),Complex.ofReal_zero]

def pathVal (x : unitInterval × U) :=
  classify (pencil M B (T x.2) (α x.1) (β x.1) (γ x.1)) (e x.2)

lemma path_continuous (hT : Continuous fun y : U × HChartSpace p' => T y.1 y.2) :
    Continuous (pathVal M B T e) := by
  apply continuous_pi
  intro v
  have hm : Continuous (A M) := continuous_matrix fun i j => MvPolynomial.continuous_eval _
  have hb : Continuous (A B) := continuous_matrix fun i j => MvPolynomial.continuous_eval _
  simp only [pathVal,classify,ContinuousMap.coe_mk,form]
  apply continuous_finsetSum
  intro j _
  simp only [← Matrix.mulVecLin_apply,pencil_eval,mix,LinearMap.coe_mk,AddHom.coe_mk,stack_sq]
  simp only [Matrix.mulVecLin_apply]
  have he : Continuous fun x : unitInterval × U => PosForm.col (e x.2) j := by unfold PosForm.col; fun_prop
  have hl := (hm.comp he).matrix_mulVec (v.continuous.comp he)
  have hr := (hb.comp he).matrix_mulVec (v.continuous.comp he)
  have ht := hT.comp (continuous_snd.prodMk hr)
  have hα : Continuous fun x : unitInterval × U => α x.1 := by unfold α; fun_prop
  have hβ : Continuous fun x : unitInterval × U => β x.1 := by unfold β α γ; fun_prop
  have hγ : Continuous fun x : unitInterval × U => γ x.1 := by unfold γ; fun_prop
  apply Continuous.add
  · apply continuous_finsetSum
    intro i _
    apply Continuous.pow
    apply Continuous.norm
    apply (continuous_apply i).comp
    exact (hα.smul hl).add (hβ.smul ht)
  · apply continuous_finsetSum
    intro i _
    apply Continuous.pow
    apply Continuous.norm
    apply (continuous_apply i).comp
    exact hγ.smul hr

def path (hT : Continuous fun y : U × HChartSpace p' => T y.1 y.2) :
    C(unitInterval × U,V n q → ℝ) := ⟨_,path_continuous M B T e hT⟩

lemma path_start (hT : Continuous fun y : U × HChartSpace p' => T y.1 y.2) :
    (path M B T e hT).curry 0 = (classify M).comp e := by
  ext u v
  change pathVal M B T e (0,u) v = classify M (e u) v
  norm_num [pathVal,α,β,γ,pencil_left]

lemma path_end (hT : Continuous fun y : U × HChartSpace p' => T y.1 y.2) :
    (path M B T e hT).curry 1 = (classify B).comp e := by
  ext u v
  change pathVal M B T e (1,u) v = classify B (e u) v
  norm_num [pathVal,α,β,γ,pencil_right]

theorem path_space (hT : Continuous fun y : U × HChartSpace p' => T y.1 y.2)
    (hm : ∀ i j, (M i j).IsHomogeneous (D+1))
    (hb : ∀ i j, (B i j).IsHomogeneous (D+1))
    (hi : IndependentColumns M B)
    (input : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = e u ∧
      (A M z).rank = r ∧ (A B z).rank = r ∧
      ((T u).comp (A B z).mulVecLin).range = (A M z).mulVecLin.range) :
    ∀ t u, path M B T e hT (t,u) ∈ space n q r := by
  intro t u
  obtain ⟨z,hz,eq,l,k,m⟩ := input u
  change classify (pencil M B (T u) (α t) (β t) (γ t)) (e u) ∈ _
  rw [← eq]
  apply classify_space _ (pencil_degree _ _ _ _ _ _ hm hb) hz
  unfold Matrix.rank
  rw [pencil_eval]
  exact range_mix _ _ _ (exclusive t) (by unfold β; ring) _ _ _ l k m (hi z hz)

end GradedImage

end
open OMA.S_wp_hodge_conjecture Matrix Module PosForm
open scoped ComplexOrder
noncomputable section
namespace GradedImage
variable {n p p' q D r : ℕ}

/-- Continuous generating system on projective points. -/
def allColumns (M : Pol n p q) (x : HSpace n) :
    Matrix (Fin p) (Fin (n+1) × Fin q) ℂ :=
  Matrix.of fun i a => A M (PosForm.col x a.1) i a.2

lemma allColumns_continuous (M : Pol n p q) : Continuous (allColumns M) := by
  apply continuous_matrix
  intro i a
  exact (MvPolynomial.continuous_eval (M i a.2)).comp
    (show Continuous fun x : HSpace n => PosForm.col x a.1 by unfold PosForm.col; fun_prop)

lemma allColumns_range (M : Pol n p q) (hm : ∀ i j, (M i j).IsHomogeneous D)
    {z : HChartSpace (n+1)} (hz : z ≠ 0) :
    (allColumns M (projPt z)).mulVecLin.range = (A M z).mulVecLin.range := by
  let b := fun j => star (z j) / ∑ i, z i * star (z i)
  have e (j) : PosForm.col (projPt z) j = b j • z := by
    ext i
    simp only [PosForm.col,projPt,b,Pi.smul_apply,smul_eq_mul]
    ring
  have f (u j) : (allColumns M (projPt z)).col (u,j) = (b u)^D • (A M z).col j := by
    ext i
    change MvPolynomial.eval (PosForm.col (projPt z) u) (M i j) =
      (b u)^D * MvPolynomial.eval z (M i j)
    rw [e,eval_smul (hm i j)]
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,j⟩,rfl⟩
    rw [f]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨u,hu⟩ : ∃ u, z u ≠ 0 := Function.ne_iff.mp hz
  have hb : b u ≠ 0 := div_ne_zero (star_ne_zero.mpr hu) (projPt_denom_ne_zero hz)
  have sub : (allColumns M (projPt z)).col (u,j) ∈
      Submodule.span ℂ (Set.range (allColumns M (projPt z)).col) := Submodule.subset_span ⟨_,rfl⟩
  rw [f] at sub
  exact (Submodule.smul_mem_iff _ (pow_ne_zero D hb)).mp sub

variable {ι : Type} [Fintype ι]
variable (G : Matrix (Fin p) ι ℂ)
variable (d : Matrix (Fin p) (Fin p') ℂ) (δ : Matrix (Fin p') (Fin p) ℂ)

def foldMap : Matrix (Fin p) (Fin p') ℂ := d + G * (δ * G)ᴴ

/-- Exactness is used only on the odd part. -/
theorem fold_inj {x : HChartSpace p'}
    (complex : δ *ᵥ (d *ᵥ x) = 0)
    (exactAt : d *ᵥ x = 0 → ∃ y ∈ G.mulVecLin.range, δ *ᵥ y = x)
    (kill : foldMap G d δ *ᵥ x = 0) : x = 0 := by
  rw [foldMap,Matrix.add_mulVec,← Matrix.mulVec_mulVec] at kill
  have z := congrArg (fun u => δ *ᵥ u) kill
  simp only [Matrix.mulVec_add,complex,zero_add,Matrix.mulVec_zero] at z
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.self_mul_conjTranspose_mulVec_eq_zero] at z
  rw [z,Matrix.mulVec_zero,add_zero] at kill
  obtain ⟨_,⟨v,rfl⟩,eq⟩ := exactAt kill
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec] at eq
  rw [← eq,Matrix.mulVec_mulVec,Matrix.conjTranspose_mul_self_mulVec_eq_zero] at z
  exact eq.symm.trans z

theorem fold_range (R : Matrix (Fin p') (Fin q) ℂ)
    (dim : R.rank = G.rank)
    (sub : ∀ x ∈ R.mulVecLin.range, d *ᵥ x ∈ G.mulVecLin.range)
    (complex : ∀ x ∈ R.mulVecLin.range, δ *ᵥ (d *ᵥ x) = 0)
    (exactAt : ∀ x ∈ R.mulVecLin.range, d *ᵥ x = 0 → ∃ y ∈ G.mulVecLin.range, δ *ᵥ y = x) :
    ((foldMap G d δ).mulVecLin.comp R.mulVecLin).range = G.mulVecLin.range := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨w,rfl⟩
    rw [LinearMap.comp_apply,Matrix.mulVecLin_apply,foldMap,Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec]
    exact G.mulVecLin.range.add_mem (sub _ (LinearMap.mem_range_self _ w))
      (LinearMap.mem_range_self _ _)
  let L := (foldMap G d δ).mulVecLin.comp R.mulVecLin
  have ker : L.ker = R.mulVecLin.ker := by
    ext w
    simp only [LinearMap.mem_ker,L,LinearMap.comp_apply]
    constructor
    · exact fold_inj G d δ (complex _ (LinearMap.mem_range_self _ w))
        (exactAt _ (LinearMap.mem_range_self _ w))
    · intro hw
      rw [hw,map_zero]
  change finrank ℂ L.range = _
  have rk := L.finrank_range_add_finrank_ker
  rw [ker,← R.mulVecLin.finrank_range_add_finrank_ker] at rk
  exact (Nat.add_right_cancel rk).trans dim

end GradedImage

end
open OMA.S_wp_hodge_conjecture Matrix Module PosForm MvPolynomial
noncomputable section
namespace GradedImage
variable {n p p' q s s' D : ℕ} (P : Presentation n p s) (Q : Presentation n p' s')

def Graded (d : Pol n p p') : Prop :=
  ∀ i j, d i j = 0 ∨ ∃ D, P.b i + D = Q.b j ∧ (d i j).IsHomogeneous D

def den (x : HSpace n) (t : ℕ) : ℂ := ∑ k, x (k,k) ^ t

theorem den_ne {z : HChartSpace (n+1)} (hz : z ≠ 0) (t : ℕ) :
    den (projPt z) t ≠ 0 := by
  let w := fun j => ‖z j‖ ^ 2 / ∑ i, ‖z i‖ ^ 2
  have hw : den (projPt z) t = ((∑ j, (w j)^t : ℝ) : ℂ) := by
    unfold den
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    unfold projPt w
    rw [projPt_denom_eq_ofReal,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  obtain ⟨u,hu⟩ : ∃ u, z u ≠ 0 := Function.ne_iff.mp hz
  have h := projPt_denom_pos hz
  rw [hw]
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  exact Finset.sum_pos' (fun _ _ => pow_nonneg (div_nonneg (sq_nonneg _) h.le) _)
    ⟨u,Finset.mem_univ _,pow_pos (div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)) h) _⟩

def lift (d : Pol n p p') (x : HSpace n) :
    Matrix (Fin (p*(n+1))) (Fin (p'*(n+1))) ℂ :=
  Matrix.of fun a b =>
    let i := (finProdFinEquiv.symm a).1
    let h := (finProdFinEquiv.symm a).2
    let j := (finProdFinEquiv.symm b).1
    let k := (finProdFinEquiv.symm b).2
    x (h,k)^P.b i * eval (PosForm.col x k) (d i j) / den x (Q.b j)

lemma lift_continuous {U : Type} [TopologicalSpace U] (d : Pol n p p')
    (e : C(U,HSpace n)) (he : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = e u) :
    Continuous fun u => lift P Q d (e u) := by
  apply continuous_matrix
  intro a b
  simp only [lift,Matrix.of_apply]
  apply Continuous.div
  · apply Continuous.mul
    · fun_prop
    apply (MvPolynomial.continuous_eval _).comp
    unfold PosForm.col
    fun_prop
  · unfold den
    fun_prop
  · intro u
    obtain ⟨z,hz,eq⟩ := he u
    rw [← eq]
    exact den_ne hz _

lemma entry_lift {d : Pol n p p'} (hd : Graded P Q d)
    (z : HChartSpace (n+1)) (i h j k) :
    lift P Q d (projPt z) (finProdFinEquiv (i,h)) (finProdFinEquiv (j,k)) *
      z k ^ Q.b j =
    (z h ^ P.b i * eval z (d i j)) *
      (projPt z (k,k)^Q.b j / den (projPt z) (Q.b j)) := by
  simp only [lift,Matrix.of_apply,Equiv.symm_apply_apply]
  rcases hd i j with e|⟨D,hD,hp⟩
  · simp [e]
  let b := star (z k) / ∑ l, z l * star (z l)
  have he (u) : projPt z (u,k) = b * z u := by
    simp only [projPt,b]
    ring
  have hh : PosForm.col (projPt z) k = b • z := by ext u; exact he u
  rw [hh,eval_smul hp,he,he,← hD,mul_pow,mul_pow,pow_add b]
  ring

theorem lift_expand {d : Pol n p p'} (hd : Graded P Q d)
    {z : HChartSpace (n+1)} (hz : z ≠ 0) (v : HChartSpace p') :
    lift P Q d (projPt z) *ᵥ expand Q z v = expand P z (A d z *ᵥ v) := by
  ext a
  obtain ⟨⟨i,h⟩,rfl⟩ := finProdFinEquiv.surjective a
  unfold Matrix.mulVec dotProduct
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [expand,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply,PosForm.A,Matrix.of_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ k, (z h ^ P.b i * eval z (d i j)) *
      (projPt z (k,k)^Q.b j / den (projPt z) (Q.b j)) * v j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← mul_assoc,entry_lift P Q hd]
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_div]
      change _ * (den (projPt z) (Q.b j) / den (projPt z) (Q.b j)) * v j = _
      rw [div_self (den_ne hz _),mul_one,mul_assoc]

end GradedImage

end
open OMA.S_wp_hodge_conjecture Matrix Module PosForm
noncomputable section
namespace GradedImage
variable {n p p' s s' q D r : ℕ}
variable (P : Presentation n p s) (Q : Presentation n p' s')
variable (ι : Slots n s q) (κ : Slots n s' q)
variable (d : Pol n p p') (δ : Pol n p' p)

def ExactAt (z : HChartSpace (n+1)) : Prop :=
  ∀ x ∈ (A Q.A z).mulVecLin.range,
  (A d z *ᵥ x) ∈ (A P.A z).mulVecLin.range ∧
  A δ z *ᵥ (A d z *ᵥ x) = 0 ∧
  (A d z *ᵥ x = 0 → ∃ y ∈ (A P.A z).mulVecLin.range, A δ z *ᵥ y = x)

lemma inflated_range {z : HChartSpace (n+1)} (hz : z ≠ 0) :
    (A (inflate P ι D) z).mulVecLin.range =
      (A P.A z).mulVecLin.range.map (expand P z) := by
  rw [factor,LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (contract_surjective P ι D hz))]

def parity (D : ℕ) (x : HSpace n) :=
  (foldMap (allColumns (inflate P ι D) x) (lift P Q d x) (lift Q P δ x)).mulVecLin

lemma parity_range (hD : ∀ j, P.a j ≤ D)
    (hd : Graded P Q d) (hδ : Graded Q P δ)
    {z : HChartSpace (n+1)} (hz : z ≠ 0) (hex : ExactAt P Q d δ z)
    (dim : (A Q.A z).rank = (A P.A z).rank) :
    ((parity P Q ι d δ D (projPt z)).comp (A (inflate Q κ D) z).mulVecLin).range =
      (A (inflate P ι D) z).mulVecLin.range := by
  let G := allColumns (inflate P ι D) (projPt z)
  have hg : G.mulVecLin.range = (A (inflate P ι D) z).mulVecLin.range :=
    allColumns_range _ (homogeneous_inflate P ι hD) hz
  have gp := hg.trans (inflated_range P ι hz)
  rw [← hg]
  apply fold_range
  · have h : G.rank = (A (inflate P ι D) z).rank := by unfold Matrix.rank; rw [hg]
    rw [h,rank _ _ _ hz,rank _ _ _ hz,dim]
  · intro x hx
    rw [inflated_range _ _ hz] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    rw [gp,lift_expand _ _ hd hz]
    exact ⟨_,(hex v hv).1,rfl⟩
  · intro x hx
    rw [inflated_range _ _ hz] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    rw [lift_expand _ _ hd hz,lift_expand _ _ hδ hz,(hex v hv).2.1,map_zero]
  · intro x hx h
    rw [inflated_range _ _ hz] at hx
    obtain ⟨v,hv,rfl⟩ := hx
    rw [lift_expand _ _ hd hz] at h
    have eq := expand_injective P hz (h.trans (map_zero _).symm)
    obtain ⟨w,hw,ew⟩ := (hex v hv).2.2 eq
    rw [gp]
    refine ⟨expand P z w,⟨w,hw,rfl⟩,?_⟩
    rw [lift_expand _ _ hδ hz,ew]

variable {U : Type} [TopologicalSpace U] (e : C(U,HSpace n))
lemma parity_continuous (D : ℕ) (he : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = e u) :
    Continuous fun y : U × HChartSpace (p'*(n+1)) => parity P Q ι d δ D (e y.1) y.2 := by
  have g := (allColumns_continuous (inflate P ι D)).comp e.continuous
  have h := lift_continuous P Q d e he
  have f := lift_continuous Q P δ e he
  have e₁ := h.add (g.matrix_mul (f.matrix_mul g).matrix_conjTranspose)
  exact (e₁.comp continuous_fst).matrix_mulVec continuous_snd

def clutchPath (D : ℕ) (he : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = e u) :
    C(unitInterval × U,V n q → ℝ) :=
  path (inflate P ι D) (inflate Q κ D) (fun u => parity P Q ι d δ D (e u)) e
    (parity_continuous P Q ι d δ e D he)

lemma clutchPath_start (D : ℕ) (he : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = e u) :
    (clutchPath P Q ι κ d δ e D he).curry 0 = (classify (inflate P ι D)).comp e :=
  path_start _ _ _ _ _

lemma clutchPath_end (D : ℕ) (he : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = e u) :
    (clutchPath P Q ι κ d δ e D he).curry 1 = (classify (inflate Q κ D)).comp e :=
  path_end _ _ _ _ _

theorem clutchPath_space (he : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = e u)
    (hD : ∀ j, P.a j ≤ D+1) (hD' : ∀ j, Q.a j ≤ D+1)
    (sep : ∀ i j, ι i ≠ κ j)
    (hd : Graded P Q d) (hδ : Graded Q P δ)
    (hex : ∀ u z, z ≠ 0 → projPt z = e u →
      ExactAt P Q d δ z ∧ (A P.A z).rank = r ∧ (A Q.A z).rank = r) :
    ∀ t u, clutchPath P Q ι κ d δ e (D+1) he (t,u) ∈ space n q r := by
  apply path_space _ _ _ _ _ (homogeneous_inflate P ι hD) (homogeneous_inflate Q κ hD')
    (independent_inflate _ _ _ _ sep _)
  intro u
  obtain ⟨z,hz,eq⟩ := he u
  obtain ⟨h,l,k⟩ := hex u z hz eq
  refine ⟨z,hz,eq,(rank P ι _ hz).trans l,(rank Q κ _ hz).trans k,?_⟩
  rw [← eq]
  exact parity_range P Q ι κ d δ hD hd hδ hz h (k.trans l.symm)

end GradedImage

end
open OMA.S_wp_hodge_conjecture Matrix Module PosForm LinkCap HodgeMove
noncomputable section
namespace GradedImage
variable {n p p' s s' q D r t j d k : ℕ} {X : Set (HSpace n)}
variable (P : Presentation n p s) (Q : Presentation n p' s')
variable (ι : Slots n s q) (κ : Slots n s' q)
variable (f : Pol n p p') (g : Pol n p' p)

lemma constantRank_of_presentation (hD : ∀ j, P.a j ≤ D+1)
    (hr : ∀ z, z ≠ 0 → projPt z ∈ X → (A P.A z).rank = r) :
    constantRank X r (inflate P ι (D+1)) :=
  ⟨⟨D, homogeneous_inflate P ι hD⟩,fun z hz hx => (rank P ι _ hz).trans (hr z hz hx)⟩

variable {U : Type} [TopologicalSpace U] (e : C(U,HSpace n))

theorem hit_of_graded (he : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = e u)
    (hD : ∀ j, P.a j ≤ D+1) (hD' : ∀ j, Q.a j ≤ D+1)
    (sep : ∀ i j, ι i ≠ κ j)
    (hf : Graded P Q f) (hg : Graded Q P g)
    (hx : ProjAlg n X)
    (hp : ∀ z, z ≠ 0 → projPt z ∈ X → (A P.A z).rank = r)
    (hq : ∀ z, z ≠ 0 → projPt z ∈ X → (A Q.A z).rank = r)
    (hi : Function.Injective e) (inX : ∀ u, e u ∈ X)
    (hex : ∀ u z, z ≠ 0 → projPt z = e u → ExactAt P Q f g z)
    (ht : 0 < t) (hr : r + k = d + t)
    {S : PosForm.Param n t q} (hs : Function.Injective S.flip)
    {z : Chain (j+1) (HSpace n)} {τ : Chain j U} (hz : boundary j z = act j e τ)
    {v : Chain (j+1) (HSpace n)} (zv : IsCycle v)
    {a : ℚ} (ha : a ≠ 0) {b : Chain (j+2) (HSpace n)} {u : Chain (j+1) U} (hbi : ChainIn X b)
    (rel : v = a • z + boundary (j+1) b + act (j+1) e u)
    (hn : clutch (classify (inflate P ι (D+1))) (classify (inflate Q κ (D+1)))
      (clutchPath P Q ι κ f g e (D+1) he) z τ ∉
      vanish (j+1) (space n q r) (space n q r ∩ regular S)) : hit d k X v := by
  refine hit_of_clutch hx (constantRank_of_presentation P ι hD hp)
    (constantRank_of_presentation Q κ hD' hq) ht hr hs hi
    (clutchPath_start P Q ι κ f g e (D+1) he) (clutchPath_end P Q ι κ f g e (D+1) he)
    (clutchPath_space P Q ι κ f g e he hD hD' sep hf hg ?_) hz zv ha hbi rel hn
  intro a w hw eq
  have h : projPt w ∈ X := eq.symm ▸ inX a
  exact ⟨hex a w hw eq,hp w hw h,hq w hw h⟩
end GradedImage

end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial Module PosForm
open OMA.S_wp_hodge_conjecture
variable {n : ℕ} {a b c e : Rows}

abbrev Rows.size (a : Rows) := Fintype.card a.I
def Rows.ord (a : Rows) : Fin a.size ≃ a.I := (Fintype.equivFin _).symm

def encode (D : Grid n a b) : Pol n a.size b.size :=
  fun i j => D (a.ord i) (b.ord j)

def asPres {D : Grid n a b} (g : Graded D) : GradedImage.Presentation n a.size b.size where
  a := b.w ∘ b.ord
  b := a.w ∘ a.ord
  A := encode D
  homogeneous := fun i j => g _ _

lemma as_rank {D : Grid n a b} (g : Graded D) (z : Pts n) :
    (A (asPres g).A z).rank = (atP z D).rank :=
  by
    have e : A (asPres g).A z = (atP z D).submatrix a.ord b.ord := Matrix.ext (fun _ _ => rfl)
    rw [e,Matrix.rank_submatrix]

lemma encode_mul (D : Grid n a b) (z : Pts n) (v : b.I → ℂ) :
    A (encode D) z *ᵥ (v ∘ b.ord) = (atP z D *ᵥ v) ∘ a.ord := by
  funext i
  exact Equiv.sum_comp b.ord (fun j => eval z (D (a.ord i) j) * v j)

lemma encode_rng {D : Grid n a b} (z : Pts n) (x : a.I → ℂ) :
    (x ∘ a.ord) ∈ (A (encode D) z).mulVecLin.range ↔ x ∈ (atP z D).mulVecLin.range := by
  constructor
  · rintro ⟨v,hv⟩
    let w := v ∘ b.ord.symm
    have eq : w ∘ b.ord = v := by simp [w,Function.comp_def]
    refine ⟨w,?_⟩
    have q := encode_mul D z w
    rw [eq] at q
    exact a.ord.surjective.injective_comp_right (q.symm.trans hv)
  rintro ⟨u,rfl⟩
  exact ⟨_,encode_mul D z u⟩

lemma as_grade {D : Grid n a b} (g : Graded D) {G : Grid n c e} (h : Graded G)
    {f : Grid n a c} (d : Graded f) :
    GradedImage.Graded (asPres g) (asPres h) (encode f) := fun _ _ => d _ _

def RawExact (D : Grid n a b) (G : Grid n c e) (f : Grid n a c) (g : Grid n c a) (z : Pts n) :=
  ∀ x ∈ (atP z G).mulVecLin.range,
    (atP z f *ᵥ x) ∈ (atP z D).mulVecLin.range ∧
    (atP z g *ᵥ (atP z f *ᵥ x)) = 0 ∧
    (atP z f *ᵥ x = 0 → ∃ y ∈ (atP z D).mulVecLin.range, atP z g *ᵥ y = x)

lemma as_exact {D : Grid n a b} (gd : Graded D) {G : Grid n c e} (gg : Graded G)
    {f : Grid n a c} {g : Grid n c a} {z : Pts n} (r : RawExact D G f g z) :
    GradedImage.ExactAt (asPres gd) (asPres gg) (encode f) (encode g) z := by
  intro v hv
  let w := v ∘ c.ord.symm
  have eq : w ∘ c.ord = v := by simp [w,Function.comp_def]
  obtain ⟨h,s,t⟩ := r w ((encode_rng (D:=G) z w).mp (by rw [eq]; exact hv))
  rw [← eq,encode_mul,encode_mul]
  refine ⟨(encode_rng (D:=D) _ _).mpr h,by rw [s]; rfl,?_⟩
  intro zero
  have a : atP z f *ᵥ w = 0 := a.ord.surjective.injective_comp_right zero
  obtain ⟨x,hx,e⟩ := t a
  exact ⟨_,(encode_rng _ _).mpr hx,by rw [encode_mul,e]⟩
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open OMA.S_wp_hodge_conjecture Set Matrix MvPolynomial Module SupportDimension
variable {n : ℕ} {X K : Set (HSpace n)} {z : Pts n} {L : Complex n}
  {m t : ℕ}

def LocallyRegular (X : Set (HSpace n)) (t : ℕ) :=
  ∀ z ∈ coneOf X, Flag z (ideal X) t

def Good (X K : Set (HSpace n)) (L : Complex n) :=
  Resolves (ideal X) L ∧ ∀ z ∈ coneOf X, projPt z ∉ K →
    (atP z (L.d 0)).rank = Fintype.card (L.row 0).I ∧ ∀ i, Exact z (L.d i) (L.d (i+1))

lemma from_ideal {a : Rows} {D : Grid n one a} (g : Graded D)
    (e : D.mulVecLin.range = rangeIdeal (ideal K)) (k : ProjAlg n K) (t : ℕ) :
    Good X K ((Data.mk one a D g).seqBig t (homogeneous X)) := by
  have r := (Data.mk one a D g).resolvesBig t (homogeneous X)
  refine ⟨r,?_⟩
  intro z hz o
  obtain ⟨q,p⟩ := seed_out (J:=ideal X) e k hz.1 o
  exact ⟨p,split_all r q (van hz)⟩

lemma terminal_rank (h : Good X K L) (a : LocallyRegular X t) (ht : t ≤ 2*m)
    (d : coneOf X ⊆ closure (coneOf X ∩ (coneOf K)ᶜ)) (hz : z ∈ coneOf X) :
    (atP z (L.d (2*m))).rank = (evenR L m).size - (lowerR L m).size := by
  have ex (y) (hy : y ∈ coneOf X) : Exact y (L.d (2*m)) (L.d (2*m+1)) :=
    high h.1 (a y hy) ht
  apply constant_by_density ex d _ _ z hz
  rintro y ⟨hy,no⟩
  obtain ⟨p,q⟩ := h.2 y hy (fun e => no ⟨hy.1,e⟩)
  exact (Nat.sub_eq_of_eq_add' (card_balance p q m)).symm

lemma terminal_balance (h : Good X K L) (a : LocallyRegular X t) (ht : t ≤ 2*m)
    (d : coneOf X ⊆ closure (coneOf X ∩ (coneOf K)ᶜ)) (hz : z ∈ coneOf X) :
    (atP z (lastGrid L m)).rank = (evenR L m).size := by
  obtain ⟨y,hy,o⟩ := (mem_closure_iff.mp (d hz) univ isOpen_univ trivial)
  obtain ⟨p,q⟩ := h.2 y o.1 (fun e => o.2 ⟨o.1.1,e⟩)
  change (atP z (block (lowerR L m) _ _ _)).rank = _
  rw [block_rank, terminal_rank h a ht d hz,← terminal_rank h a ht d o.1]
  exact (card_balance p q m).symm

lemma raw (h : Good X K L) (hz : z ∈ coneOf X) (o : projPt z ∉ K) :
    RawExact (std (evenR L m)) (lastGrid L m) (down L m) (up L m) z := by
  have every (v : (evenR L m).I → ℂ) : v ∈ (atP z (std (evenR L m))).mulVecLin.range :=
    ⟨v,std_mul _ _ _⟩
  intro x hx
  have last := (block_iff z (lowerR L m) _ _ (L.d (2*m)) x).mp hx
  refine ⟨every _,down_squares L m z h.1 (van hz) x last,?_⟩
  intro b
  obtain ⟨y,p⟩ := down_kernel L m z (h.2 z hz o).2 x b
  exact ⟨y,every y,p⟩

def evenP (L : Complex n) (m : ℕ) := asPres (std_graded (n:=n) (evenR L m))
def oddP (L : Complex n) (m : ℕ) := asPres (last_graded L m)

lemma even_rank (L : Complex n) (m : ℕ) (z : Pts n) :
    (PosForm.A (evenP L m).A z).rank = (evenR L m).size := by
  rw [evenP,as_rank,std_rank]

lemma odd_rank (h : Good X K L) (a : LocallyRegular X t) (ht : t ≤ 2*m)
    (d : coneOf X ⊆ closure (coneOf X ∩ (coneOf K)ᶜ)) (hz : z ∈ coneOf X) :
    (PosForm.A (oddP L m).A z).rank = (evenR L m).size :=
  (as_rank _ _).trans (terminal_balance h a ht d hz)

lemma exact_off (h : Good X K L) (hz : z ∈ coneOf X) (o : projPt z ∉ K) :
    GradedImage.ExactAt (evenP L m) (oddP L m) (encode (down L m)) (encode (up L m)) z :=
  as_exact _ _ (raw h hz o)
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open OMA.S_wp_hodge_conjecture Set MvPolynomial Module SupportDimension Filter Topology
variable {n k d : ℕ} {X : Set (HSpace n)} {z : Pts n} {J : Ideal (R n)}

lemma tan_comp {g : Param k → Pts n} {a : Param k} (e : g a = z)
    (d : AnalyticAt ℂ g a) (v : ∀ᶠ x in 𝓝 a, Van (g x) J) (x : Param k) :
    tangent z J (fderiv ℂ g a x) := by
  intro p hp
  have h : (fun u => eval (g u) p) =ᶠ[𝓝 a] (fun _ => 0) := v.mono fun _ hy => hy hp
  have r := (((dev (g a) p).comp a d.differentiableAt.hasFDerivAt).congr_of_eventuallyEq h.symm).unique
    (hasFDerivAt_const _ _)
  rw [e] at r
  exact DFunLike.congr_fun r x

def Trans (X : Set (HSpace n)) (d : ℕ) :=
  ∀ z ∈ coneOf X, ∃ D : HChartSpace (d+1) →L[ℂ] HChartSpace (n+1),
    Function.Injective D ∧ (∀ p ∈ ideal X, ∀ t, fderiv ℂ (fun y => eval y p) z (D t) = 0) ∧
    ∀ w, (∀ t, D t ≠ w) → ∃ p ∈ ideal X, fderiv ℂ (fun y => eval y p) z w ≠ 0

theorem regular (h : SmoothProj n d X) (a : Trans X d) : LocallyRegular X (d+1) := by
  intro z hz
  obtain ⟨g,x,e,dg,i,v,_⟩ := HolDisk.cone_chart h hz
  have ev := v.mono (fun _ hy => van hy)
  obtain ⟨D,j,_,s⟩ := a z hz
  have sub (w) (tw : tangent z (ideal X) w) : w ∈ LinearMap.range D.toLinearMap := by
    by_contra b
    obtain ⟨p,hp,u⟩ := s w (fun t h => b ⟨t,h⟩)
    exact u (tw p hp)
  have l : LinearMap.range (fderiv ℂ g x).toLinearMap ≤ LinearMap.range D.toLinearMap := by
    rintro _ ⟨u,rfl⟩
    exact sub _ (tan_comp e dg ev u)
  have eq := Submodule.eq_of_le_of_finrank_eq l
    ((LinearMap.finrank_range_of_inj (f:=(fderiv ℂ g x).toLinearMap) i).trans
      (LinearMap.finrank_range_of_inj (f:=D.toLinearMap) j).symm)
  obtain ⟨c⟩ := normalize e dg i ev (fun w tw => show w ∈ LinearMap.range (fderiv ℂ g x).toLinearMap by
    rw [eq]; exact sub _ tw)
  exact regular_of_chart c

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Filter Topology MvPolynomial Module
variable {n k d : ℕ} {z : Pts n} {J K : Ideal (R n)}

def headMap (h : k ≤ d) : Param d →L[ℂ] Param k :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Fin.castLE h i))
def inclMap (h : k ≤ d) : Param k →L[ℂ] Param d :=
  ContinuousLinearMap.pi (fun i => if q : i.val < k then
    ContinuousLinearMap.proj ⟨i.val,q⟩ else 0)

@[simp] lemma head_incl (h : k ≤ d) (x : Param k) : headMap h (inclMap h x) = x := by
  ext i
  simp [headMap,inclMap,Fin.castLE,i.isLt]

lemma match_inj {A B : Param k →L[ℂ] Param d} (a : Function.Injective A) (b : Function.Injective B) :
    ∃ E : Param d ≃L[ℂ] Param d, ∀ x, E (A x) = B x := by
  let f := LinearEquiv.ofInjective A.toLinearMap a
  let g := LinearEquiv.ofInjective B.toLinearMap b
  obtain ⟨e,h⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans g)
  refine ⟨e.toContinuousLinearEquiv,?_⟩
  intro x
  have t := h (f x)
  rw [LinearEquiv.trans_apply,f.symm_apply_apply] at t
  exact t.symm

namespace Chart
variable (p : Chart z J d) (q : Chart z K k)

def move (E : Param d ≃L[ℂ] Param d) : Chart z J d where
  S := p.S ∘ E.symm
  D := p.D.comp E.symm.toContinuousLinearMap
  L := E.toContinuousLinearMap.comp p.L
  base := by simp [p.base]
  analytic := (show AnalyticAt ℂ p.S (E.symm 0) by simpa using p.analytic).comp (E.symm.analyticAt _)
  der := (show HasFDerivAt p.S p.D (E.symm 0) by simpa using p.der).comp 0 E.symm.hasFDerivAt
  near := by
    have h : Tendsto E.symm (𝓝 0) (𝓝 0) := by simpa using (E.symm.continuous.tendsto 0)
    filter_upwards [h.eventually p.near] with x hx
    exact ⟨hx.1.comp E.symm.continuous.continuousAt,hx.2.1,by simp [hx.2.2]⟩
  left := by intro w hw; simp [p.left w hw]
  right := by intro v; simp [p.right]

lemma tan (u : Param d) : tangent z J (p.D u) := by
  rw [← p.der.fderiv]
  exact tan_comp p.base p.analytic (p.near.mono fun _ h => h.2.1) _

lemma inj : Function.Injective p.D := Function.LeftInverse.injective (show Function.LeftInverse p.L p.D from p.right)

include p q in
theorem align (h : J ≤ K) (e : k ≤ d) :
    ∃ (p' : Chart z J d) (q' : Chart z K k),
      q'.L = (headMap e).comp p'.L ∧ ∀ x, p'.D (inclMap e x) = q'.D x := by
  have l (x : Param k) : p.D (p.L (q.D x)) = q.D x :=
    p.left _ (fun f hf => q.tan x _ (h hf))
  have a : Function.Injective (p.L.comp q.D) := by
    intro x y t
    apply q.inj
    simpa only [ContinuousLinearMap.comp_apply,l] using congrArg p.D t
  have b : Function.Injective (inclMap e) :=
    Function.LeftInverse.injective (show Function.LeftInverse (headMap e) (inclMap e) from head_incl e)
  obtain ⟨E,g⟩ := match_inj a b
  let p' := p.move E
  have s (x) : p'.D (inclMap e x) = q.D x := by
    rw [← g]; simp [p',move,l]
  have t (w) (hw : tangent z K w) : ∃ x, fderiv ℂ q.S 0 x = w := ⟨q.L w,by rw [q.der.fderiv,q.left w hw]⟩
  obtain ⟨q',u,v⟩ := normalizeWith q.base q.analytic (by rw [q.der.fderiv]; exact q.inj)
    (q.near.mono fun _ h => h.2.1) t ((headMap e).comp p'.L)
    (by intro x; rw [q.der.fderiv,ContinuousLinearMap.comp_apply,← s,p'.right,head_incl])
  exact ⟨p',q',u,by rw [v,q.der.fderiv]; exact s⟩

end Chart
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial Module
variable {n : ℕ} {J K : Ideal (R n)} {z : Pts n} {a b c : Rows} {A : Grid n a b} {B : Grid n b c}
  {r : R n} {L : Complex n}

structure Cover (J K : Ideal (R n)) {a b : Rows} (A : Grid n a b) : Prop where
  sub : J ≤ K
  range : ∀ v, In K (A *ᵥ v)
  hit : ∀ u : Vec n a, In K u → ∃ v, In J (u - A *ᵥ v)

lemma cover_one (h : J ≤ K) {D : Grid n one b} (e : D.mulVecLin.range = rangeIdeal K) :
    Cover J K D := by
  refine ⟨h,?_,?_⟩
  · intro v i
    have a : D.mulVecLin v ∈ rangeIdeal K := e ▸ LinearMap.mem_range_self _ v
    cases i
    exact a
  · intro u hu
    obtain ⟨v,a⟩ : u ∈ D.mulVecLin.range := by rw [e]; exact hu ()
    refine ⟨v,?_⟩
    change D *ᵥ v = u at a
    rw [a,sub_self]
    exact fun _ => J.zero_mem

lemma Cover.more (h : Cover J K A) (r : R n) :
    Cover (J ⊔ Ideal.span {r}) (K ⊔ Ideal.span {r}) A := by
  refine ⟨sup_le_sup_right h.sub _,fun v => (h.range v).inc le_sup_left,?_⟩
  intro u hu
  obtain ⟨q,hq⟩ := hu.lift
  obtain ⟨v,hv⟩ := h.hit _ hq
  refine ⟨v,?_⟩
  have a := (hv.inc (show J ≤ J ⊔ Ideal.span {r} from le_sup_left)).add
    (In.new (J:=J) (r:=r) q)
  convert a using 1
  abel

lemma Cover.shift (h : Cover J K A) (rk : Reg z K r) (l : Lift z J A B) :
    Lift z (J ⊔ Ideal.span {r}) A B := by
  intro v hv
  obtain ⟨q,eq⟩ := hv.lift
  have f := (h.range v).sub (eq.inc h.sub)
  rw [sub_sub_cancel] at f
  obtain ⟨t,nt,qt⟩ := clear (z:=z) (x:=q) (fun i => rk _ (f i))
  obtain ⟨w,ew⟩ := h.hit _ qt
  have g := (eq.scale t).add (ew.scale r)
  rw [smul_sub,smul_sub,smul_comm t r,sub_add_sub_cancel,
    ← Matrix.mulVec_smul,← Matrix.mulVec_smul,← Matrix.mulVec_sub] at g
  obtain ⟨c',nc,u,eu⟩ := l _ g
  refine ⟨c'*t,by simp only [map_mul]; exact mul_ne_zero nc nt,u,?_⟩
  have done' := (eu.inc (show J ≤ J ⊔ Ideal.span {r} from le_sup_left)).add
    (In.new (J:=J) (r:=r) (c' • w))
  rw [smul_sub,smul_comm c' r,smul_smul] at done'
  convert done' using 1
  abel

structure Approx (z : Pts n) (J K : Ideal (R n)) (L : Complex n) : Prop where
  head : Cover J K (L.d 0)
  sq : ∀ i, Squares J (L.d i) (L.d (i+1))
  lifts : ∀ i, Lift z J (L.d i) (L.d (i+1))

lemma approx (r : Resolves J L) (c : Cover J K (L.d 0)) : Approx z J K L :=
  ⟨c,fun i => syz_sq (r i),fun i => syz_lift (r i)⟩

lemma Approx.step (h : Approx z J K L) (rj : Reg z J r) (rk : Reg z K r) :
    Approx z (J ⊔ Ideal.span {r}) (K ⊔ Ideal.span {r}) L where
  head := h.head.more r
  sq := fun i u => (h.sq i u).inc le_sup_left
  lifts := by
    rintro (_|i)
    · exact h.head.shift rk (h.lifts 0)
    exact shift rj (h.sq i) (h.lifts i) (h.lifts (i+1))

lemma Approx.high (h : Approx z J K L) {k : ℕ} (f : Flag z J k) {i : ℕ} (e : k ≤ i) :
    Exact z (L.d i) (L.d (i+1)) :=
  shift_many f h.sq 0 (fun j _ => h.lifts j) i (by omega)

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Filter Topology MvPolynomial Module
variable {n k d : ℕ} {z : Pts n} {J K : Ideal (R n)} {L : Complex n}

lemma common_cut (p : Chart z J d) (q : Chart z K k) (e : k ≤ d)
    (l : q.L = (headMap e).comp p.L) (a : Approx z J K L) (I : Finset (Fin k)) :
    Approx z (p.cut (I.image (Fin.castLE e))) (q.cut I) L := by
  induction I using Finset.induction_on with
  | empty => simpa using a
  | @insert i I hi ih =>
    have no : Fin.castLE e i ∉ I.image (Fin.castLE e) := by
      simpa [Finset.mem_image,Fin.castLE_injective e |>.eq_iff] using hi
    have eq : q.coord i = p.coord (Fin.castLE e i) := by
      apply MvPolynomial.funext
      intro y
      simp [Chart.coord,l,headMap]
    rw [Finset.image_insert,p.cut_more,q.cut_more,eq]
    have rq := q.reg hi
    rw [eq] at rq
    exact ih.step (p.reg no) rq

theorem concentrated (p : Chart z J d) (q : Chart z K k) (e : k ≤ d)
    (a : Resolves J L) (c : Cover J K (L.d 0)) {i : ℕ} (h : d-k ≤ i) :
    Exact z (L.d i) (L.d (i+1)) := by
  obtain ⟨p',q',l,_⟩ := p.align q c.sub e
  apply (common_cut p' q' e l (approx a c) Finset.univ).high (p'.flag _)
  rwa [Finset.card_image_of_injective _ (Fin.castLE_injective e),
    Finset.card_univ,Fintype.card_fin]

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open scoped Classical
open Set Matrix MvPolynomial Module
variable {n : ℕ} {z : Pts n} {J K : Ideal (R n)} {L : Complex n} {a b c : Rows}

def empty : Rows := ⟨Empty,inferInstance,fun _ => 0⟩
def Complex.pad (L : Complex n) : Complex n where
  row
    | 0 => empty
    | i+1 => L.row i
  d
    | 0 => 0
    | i+1 => L.d i
  grade
    | 0 => fun _ _ => Or.inl rfl
    | i+1 => L.grade i

lemma pad_sq (h : Resolves J L) : ∀ i, Squares J (L.pad.d i) (L.pad.d (i+1))
  | 0 => fun _ e => nomatch e
  | i+1 => syz_sq (h i)

abbrev Back (L : Complex n) (i : ℕ) := Grid n (L.row (i+1)) (L.row i)
def IsZero (J : Ideal (R n)) {a b : Rows} (T : Grid n a b) := ∀ i j, T i j ∈ J
def Cont (J : Ideal (R n)) (p : R n) (L : Complex n) (i : ℕ)
    (A : Back L i) (B : Back L (i+1)) :=
  IsZero J (p • (1 : Grid n (L.row (i+1)) (L.row (i+1))) - A * L.d i - L.d (i+1) * B)

lemma IsZero.mul {T : Grid n a b} (h : IsZero J T) (u : Vec n b) :
    In J (T *ᵥ u) := by
  intro i
  exact J.sum_mem fun j _ => J.mul_mem_right _ (h i j)

lemma null_start {D : Grid n a b} (h : Cover J K D) {p} (hp : p ∈ K) :
    ∃ A : Grid n b a, IsZero J (p • (1 : Grid n a a) - D*A) := by
  classical
  have q (j : a.I) : In K (p • (Pi.single j 1 : Vec n a)) :=
    fun i => K.mul_mem_right _ hp
  choose v hv using fun j => h.hit _ (q j)
  refine ⟨Matrix.of (fun i j => v j i),?_⟩
  intro i j
  have e := hv j i
  simpa [Matrix.sub_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,
    Matrix.one_apply,Pi.single_apply,eq_comm] using e

lemma null_next {A : Grid n b a} {B : Grid n a b} {C : Grid n b c}
    {p : R n} (r : LinearMap.range C.mulVecLin = syz J B)
    (e : ∀ v, In J (B *ᵥ (p • v - A *ᵥ (B *ᵥ v)))) :
    ∃ T : Grid n c b, IsZero J (p • (1 : Grid n b b) - A * B - C * T) := by
  classical
  obtain ⟨T,s⟩ := solve_cols r (p • (1 : Grid n b b) - A * B) (by
    intro v
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec]
    exact e v)
  exact ⟨T,by rw [s,sub_self]; exact fun _ _ => J.zero_mem⟩

lemma null_extend (r : Resolves J L) {p : R n} {i : ℕ} {A : Back L.pad i} {B : Back L.pad (i+1)}
    (e : Cont J p L.pad i A B) :
    ∃ T : Back L.pad (i+2), Cont J p L.pad (i+1) B T := by
  apply null_next (r i)
  intro v
  have t := (IsZero.mul e (L.pad.d (i+1) *ᵥ v)).add (((pad_sq r i) v).mul A)
  rw [Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec _ A,← Matrix.mulVec_mulVec _ _ B,sub_right_comm,sub_add_cancel] at t
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul]
  exact t

theorem nullhom (r : Resolves J L) (u : Cover J K (L.d 0)) {p : R n} (hp : p ∈ K) :
    ∃ H : ∀ i, Back L.pad i, ∀ i, Cont J p L.pad i (H i) (H (i+1)) := by
  obtain ⟨A,a⟩ := null_start u hp
  have b : Cont J p L.pad 0 0 A := by
    unfold Cont
    rw [Matrix.zero_mul,sub_zero]
    exact a
  let Z := fun i => {v : Back L.pad i × Back L.pad (i+1) //
    Cont J p L.pad i v.1 v.2}
  let t : ∀ i, Z i → Z (i+1) := fun _ v =>
    ⟨(v.1.2,(null_extend r v.2).choose),(null_extend r v.2).choose_spec⟩
  let g : ∀ i, Z i := Nat.rec (motive:=Z) ⟨(0,A),b⟩ t
  exact ⟨fun i => (g i).1.1,fun i => (g i).2⟩

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open scoped Classical
open Set Matrix MvPolynomial Module
variable {n : ℕ} {z w : Pts n} {J K : Ideal (R n)} {L : Complex n} {a b c : Rows}

def del (z w : Pts n) : R n →+ ℂ where
  toFun p := df z p w
  map_zero' := by simp [df]
  map_add' p q := by simp [df_add]

lemma del_mul (z w : Pts n) (f g : R n) :
    del z w (f*g) = eval z f * del z w g + del z w f * eval z g := by
  simp [del,df_mul,mul_comm]

def jac (z w : Pts n) (A : Grid n a b) : Matrix a.I b.I ℂ := A.map (del z w)

@[simp] lemma jac_mul (z w : Pts n) (A : Grid n a b) (B : Grid n b c) :
    jac z w (A * B) = atP z A * jac z w B + jac z w A * atP z B := by
  ext i j
  simp [jac,atP,Matrix.mul_apply,map_sum,del_mul,Finset.sum_add_distrib]

@[simp] lemma jac_sub (z w : Pts n) (A B : Grid n a b) :
    jac z w (A - B) = jac z w A - jac z w B := by
  ext i j
  simp [jac]

@[simp] lemma jac_id (z w : Pts n) (p : R n) (a : Rows) [DecidableEq a.I] :
    jac z w (p • (1 : Grid n a a)) = del z w p • (1 : Matrix a.I a.I ℂ) := by
  ext i j
  by_cases e : i=j <;> simp [jac,Matrix.one_apply,e]

lemma IsZero.jac_zero {A : Grid n a b} (h : IsZero J A) (t : tangent z J w) :
    jac z w A = 0 := Matrix.ext (fun i j => t _ (h i j))

lemma IsZero.at_zero {A : Grid n a b} (h : IsZero J A) (v : Van z J) :
    atP z A = 0 := Matrix.ext (fun i j => v (h i j))

lemma IsZero.sq {A : Grid n a b} {B : Grid n b c} (h : Squares J A B) :
    IsZero J (A*B) := by
  classical
  intro i j
  have a := h (Pi.single j 1)
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_single_one] at a
  exact a i

@[simp] lemma at_mul (z : Pts n) (A : Grid n a b) (B : Grid n b c) :
    atP z (A*B) = atP z A * atP z B := by
  ext i j
  simp [atP,Matrix.mul_apply,map_sum]

@[simp] lemma at_sub (z : Pts n) (A B : Grid n a b) :
    atP z (A-B) = atP z A - atP z B := by
  ext i j
  simp [atP]

@[simp] lemma at_id (z : Pts n) (p : R n) (a : Rows) [DecidableEq a.I] :
    atP z (p • (1 : Grid n a a)) = eval z p • (1 : Matrix a.I a.I ℂ) := by
  ext i j
  by_cases e : i=j <;> simp [atP,Matrix.one_apply,e]

lemma jac_sq {A : Grid n a b} {B : Grid n b c} (h : Squares J A B) (t : tangent z J w) :
    atP z A * jac z w B + jac z w A * atP z B = 0 := by
  rw [← jac_mul]; exact (IsZero.sq h).jac_zero t

variable {p : R n} {i : ℕ} {A : Back L i} {B : Back L (i+1)}
lemma hom_sq (h : Cont J p L i A B) (v : Van z J) (e : eval z p = 0) :
    atP z A * atP z (L.d i) + atP z (L.d (i+1)) * atP z B = 0 := by
  have a := IsZero.at_zero h v
  rw [at_sub,at_sub,at_id,e,zero_smul,at_mul,at_mul,sub_sub,zero_sub,neg_eq_zero] at a
  exact a

lemma jac_hom (h : Cont J p L i A B) (t : tangent z J w) :
    (atP z A * jac z w (L.d i) + jac z w A * atP z (L.d i)) +
    (atP z (L.d (i+1)) * jac z w B + jac z w (L.d (i+1)) * atP z B) =
      del z w p • (1 : Matrix (L.row (i+1)).I (L.row (i+1)).I ℂ) := by
  have a := IsZero.jac_zero h t
  rw [jac_sub,jac_sub,jac_id,jac_mul,jac_mul,sub_sub,sub_eq_zero] at a
  exact a.symm

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial Module
variable {n : ℕ} {z w : Pts n} {J K : Ideal (R n)} {L : Complex n}

lemma section_exists {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (f : V →ₗ[ℂ] W) : ∃ g : W →ₗ[ℂ] V, ∀ v, f (g (f v)) = f v := by
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨a,ha⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨u.comp a,?_⟩
  intro v
  have i : a (f v) = f.rangeRestrict v := DFunLike.congr_fun ha (f.rangeRestrict v)
  rw [LinearMap.comp_apply,i]
  exact congrArg Subtype.val (DFunLike.congr_fun hu (f.rangeRestrict v))

abbrev V (L : Complex n) (i : ℕ) := (L.pad.row i).I → ℂ
abbrev bd (L : Complex n) (z : Pts n) (i : ℕ) : V L (i+1) →ₗ[ℂ] V L i :=
  (atP z (L.pad.d i)).mulVecLin

def sectionD (L : Complex n) (z : Pts n) (i : ℕ) : V L i →ₗ[ℂ] V L (i+1) :=
  (section_exists (bd L z i)).choose

lemma rightD (L : Complex n) (z : Pts n) (i : ℕ) (v : V L (i+1)) :
    bd L z i (sectionD L z i (bd L z i v)) = bd L z i v :=
  (section_exists (bd L z i)).choose_spec v

def project (L : Complex n) (z : Pts n) : ∀ i, V L i →ₗ[ℂ] V L i
  | 0 => 0
  | i+1 => (LinearMap.id - (bd L z (i+1)).comp (sectionD L z (i+1))).comp
      (LinearMap.id - (sectionD L z i).comp (bd L z i))

abbrev Harm (L : Complex n) (z : Pts n) (i : ℕ) := LinearMap.range (project L z i)
abbrev pr (L : Complex n) (z : Pts n) (i : ℕ) := (project L z i).rangeRestrict

structure Square (L : Complex n) (z : Pts n) : Prop where
  sq : ∀ i v, bd L z i (bd L z (i+1) v) = 0

lemma square (r : Resolves J L) (v : Van z J) : Square L z :=
  ⟨fun i x => squares_at v (pad_sq r i) x⟩

instance V_zero : Subsingleton (V L 0) := ⟨fun f g => funext fun i => nomatch i⟩
instance Harm_zero : Subsingleton (Harm L z 0) := ⟨fun f g => Subtype.ext (Subsingleton.elim _ _)⟩

namespace Square
variable (s : Square L z)
include s

lemma cycle (i : ℕ) (x : Harm L z (i+1)) : bd L z i x.val = 0 := by
  obtain ⟨v,e⟩ := x.property
  rw [← e]
  simp only [project,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    map_sub,s.sq,rightD,sub_self]

lemma bdy (i : ℕ) (v : V L (i+1)) : pr L z i (bd L z i v) = 0 := by
  apply Subtype.ext
  change project L z i _ = 0
  cases i
  · rfl
  simp only [project,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,s.sq,map_zero,sub_zero,rightD,sub_self]

lemma diff (i : ℕ) (x : V L (i+1)) (h : bd L z i x = 0) :
    (pr L z (i+1) x).val = x - bd L z (i+1) (sectionD L z (i+1) x) := by
  change project L z (i+1) x = _
  simp [project,h]

lemma fixes (i : ℕ) (x : Harm L z i) : pr L z i x.val = x := by
  cases i with
  | zero => exact Subsingleton.elim _ _
  | succ i =>
    obtain ⟨v,e⟩ := x.property
    rw [← e]
    have h : project L z (i+1) v =
        v - sectionD L z i (bd L z i v) -
          bd L z (i+1) (sectionD L z (i+1) (v - sectionD L z i (bd L z i v))) := rfl
    rw [h,map_sub,s.bdy,sub_zero]
    apply Subtype.ext
    rw [s.diff _ _ (by rw [map_sub,rightD,sub_self])]
    exact e
end Square

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Matrix MvPolynomial Module
open scoped Classical
variable {n : ℕ} {z w : Pts n} {J K : Ideal (R n)} {L : Complex n} {p : R n}
abbrev chainJ (L : Complex n) (z w : Pts n) (i : ℕ) : V L (i+1) →ₗ[ℂ] V L i :=
  (jac z w (L.pad.d i)).mulVecLin
abbrev chainH (L : Complex n) (z : Pts n) (H : ∀ i, Back L.pad i) (i : ℕ) :
    V L i →ₗ[ℂ] V L (i+1) := (atP z (H i)).mulVecLin

def beta (L : Complex n) (z w : Pts n) (i : ℕ) : Harm L z (i+1) →ₗ[ℂ] Harm L z i :=
  (pr L z i).comp ((chainJ L z w i).comp (Harm L z (i+1)).subtype)

def eta (L : Complex n) (z : Pts n) (H : ∀ i, Back L.pad i) (i : ℕ) :
    Harm L z i →ₗ[ℂ] Harm L z (i+1) :=
  (pr L z (i+1)).comp ((chainH L z H i).comp (Harm L z i).subtype)

lemma chainJ_comm (r : Resolves J L) (t : tangent z J w) (i : ℕ) (x : V L (i+2)) :
    bd L z i (chainJ L z w (i+1) x) + chainJ L z w i (bd L z (i+1) x) = 0 := by
  have e := congrArg (fun M => M *ᵥ x) (jac_sq (pad_sq r i) t)
  rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.zero_mulVec] at e
  exact e

variable {H : ∀ i, Back L.pad i}
lemma chainH_comm (h : ∀ i, Cont J p L.pad i (H i) (H (i+1))) (v : Van z J) (e : eval z p = 0)
    (i : ℕ) (x : V L (i+1)) :
    chainH L z H i (bd L z i x) + bd L z (i+1) (chainH L z H (i+1) x) = 0 := by
  have b := congrArg (fun M => M *ᵥ x) (hom_sq (h i) v e)
  rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.zero_mulVec] at b
  exact b

lemma commute_β (r : Resolves J L) (v : Van z J) (t : tangent z J w)
    (i : ℕ) (x : V L (i+2)) : pr L z i (chainJ L z w i (bd L z (i+1) x)) = 0 := by
  have e := congrArg (pr L z i) (chainJ_comm r t i x)
  rwa [map_add,(square r v).bdy,zero_add,map_zero] at e

lemma commute_η (r : Resolves J L) (h : ∀ i, Cont J p L.pad i (H i) (H (i+1)))
    (v : Van z J) (e : eval z p = 0) (i : ℕ) (x : V L (i+1)) :
    pr L z (i+1) (chainH L z H i (bd L z i x)) = 0 := by
  have a := congrArg (pr L z (i+1)) (chainH_comm h v e i x)
  rwa [map_add,(square r v).bdy,add_zero,map_zero] at a

lemma eta_beta (r : Resolves J L) (h : ∀ i, Cont J p L.pad i (H i) (H (i+1)))
    (v : Van z J) (e : eval z p = 0) (t : tangent z J w)
    (i : ℕ) (x : Harm L z (i+1)) :
    eta L z H i (beta L z w i x) = pr L z (i+1) (chainH L z H i (chainJ L z w i x.val)) := by
  change pr L z (i+1) (chainH L z H i (pr L z i (chainJ L z w i x.val)).val) = _
  cases i with
  | zero => rw [Subsingleton.elim (pr L z 0 _).val (chainJ L z w 0 x.val)]
  | succ i =>
    have a := chainJ_comm r t i x.val
    rw [(square r v).cycle,map_zero,add_zero] at a
    rw [(square r v).diff _ _ a,map_sub,map_sub,commute_η r h v e,sub_zero]

lemma beta_eta (r : Resolves J L) (h : ∀ i, Cont J p L.pad i (H i) (H (i+1)))
    (v : Van z J) (e : eval z p = 0) (t : tangent z J w)
    (i : ℕ) (x : Harm L z (i+1)) :
    beta L z w (i+1) (eta L z H (i+1) x) =
      pr L z (i+1) (chainJ L z w (i+1) (chainH L z H (i+1) x.val)) := by
  change pr L z (i+1) (chainJ L z w (i+1) (pr L z (i+2) (chainH L z H (i+1) x.val)).val) = _
  have a := chainH_comm h v e i x.val
  rw [(square r v).cycle,map_zero,zero_add] at a
  rw [(square r v).diff _ _ a,map_sub,map_sub,commute_β r v t,sub_zero]

lemma mixed_relation (r : Resolves J L) (h : ∀ i, Cont J p L.pad i (H i) (H (i+1)))
    (v : Van z J) (e : eval z p = 0) (t : tangent z J w)
    (i : ℕ) (x : Harm L z (i+1)) :
    eta L z H i (beta L z w i x) + beta L z w (i+1) (eta L z H (i+1) x) =
      del z w p • x := by
  rw [eta_beta r h v e t,beta_eta r h v e t]
  have a := congrArg (fun M => M *ᵥ x.val) (jac_hom (h i) t)
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec] at a
  have s := square r v
  have b := congrArg (pr L z (i+1)) a
  simp only [map_add,map_smul,s.fixes] at b
  have c : atP z (L.pad.d i) *ᵥ x.val = 0 := s.cycle i x
  rw [c,Matrix.mulVec_zero,map_zero,add_zero,
    show pr L z (i+1) (atP z (L.pad.d (i+1)) *ᵥ _) = 0 from s.bdy _ _,zero_add] at b
  exact b

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open FrameRank Matrix Set
variable {n c : ℕ} {I : Type} [Fintype I]

abbrev Ev (L : Complex n) (m : ℕ) := (evenR L m).I → ℂ
abbrev Od (L : Complex n) (m : ℕ) := (oddR L m).I → ℂ
abbrev Domain (L : Complex n) (m : ℕ) (z : Pts n) :=
  LinearMap.range (atP z (lastGrid L m)).mulVecLin

structure Link (L : Complex n) (m : ℕ) (z : Pts n) (N : Param c →L[ℂ] Pts n) (B : Bott I c) where
  pe : Ev L m →ₗ[ℂ] (I → ℂ)
  po : Od L m →ₗ[ℂ] (I → ℂ)
  se : (I → ℂ) →ₗ[ℂ] Ev L m
  so : (I → ℂ) →ₗ[ℂ] Od L m
  rE : ∀ v, pe (se v) = v
  rO : ∀ v, po (so v) = v
  image : ∀ v, so v ∈ Domain L m z
  sE : ∀ v, atP z (up L m) *ᵥ se v = 0
  sO : ∀ v, atP z (down L m) *ᵥ so v = 0
  pE : ∀ v ∈ Domain L m z, pe (atP z (down L m) *ᵥ v) = 0
  pO : ∀ v, po (atP z (up L m) *ᵥ v) = 0
  kerE : ∀ v, atP z (up L m) *ᵥ v = 0 → pe v = 0 →
    ∃ u ∈ Domain L m z, atP z (down L m) *ᵥ u = v
  kerO : ∀ v ∈ Domain L m z, atP z (down L m) *ᵥ v = 0 → po v = 0 →
    ∃ u, atP z (up L m) *ᵥ u = v
  dE : ∀ y v, po (jac z (N y) (up L m) *ᵥ se v) = B.U (y,0) *ᵥ v
  dO : ∀ y v, pe (jac z (N y) (down L m) *ᵥ so v) = B.W (y,0) *ᵥ v

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Matrix Set Module
variable {n m : ℕ} {L : Complex n} {z : Pts n}

abbrev HEs (L : Complex n) (z : Pts n) (m : ℕ) := ∀ i : Fin (m+1), ↥(Harm L z (2*i.val+1))
abbrev HOs (L : Complex n) (z : Pts n) (m : ℕ) := ∀ i : Fin m, ↥(Harm L z (2*i.val+2))

def pE (L : Complex n) (z : Pts n) (m : ℕ) : Ev L m →ₗ[ℂ] HEs L z m :=
  LinearMap.pi fun i => (pr L z (2*i.val+1)).comp
    (LinearMap.pi (fun j => LinearMap.proj (E L m i j)))
def pO (L : Complex n) (z : Pts n) (m : ℕ) : Od L m →ₗ[ℂ] HOs L z m :=
  LinearMap.pi fun i => (pr L z (2*i.val+2)).comp
    (LinearMap.pi (fun j => LinearMap.proj (oddCol L m i j)))
def sE (L : Complex n) (z : Pts n) (m : ℕ) : HEs L z m →ₗ[ℂ] Ev L m :=
  LinearMap.pi (fun i => (LinearMap.proj i.2).comp
    ((Harm L z (2*i.1.val+1)).subtype.comp (LinearMap.proj i.1)))
def sO (L : Complex n) (z : Pts n) (m : ℕ) : HOs L z m →ₗ[ℂ] Od L m :=
  LinearMap.pi (Sum.elim (fun i : (lowerR L m).I => (LinearMap.proj i.2).comp
    ((Harm L z (2*i.1.val+2)).subtype.comp (LinearMap.proj i.1))) (fun _ => 0))

lemma domain (v : Od L m) : v ∈ Domain L m z ↔
    v ∘ Sum.inr ∈ (atP z (L.d (2*m))).mulVecLin.range :=
  block_iff z (lowerR L m) _ _ (L.d (2*m)) v

lemma sO_image (v : HOs L z m) : sO L z m v ∈ Domain L m z :=
  (domain _).mpr (Submodule.zero_mem _)

namespace Square
variable (s : Square L z)
include s
lemma rightE (v : HEs L z m) : pE L z m (sE L z m v) = v :=
  funext fun i => s.fixes _ (v i)
lemma rightO (v : HOs L z m) : pO L z m (sO L z m v) = v :=
  funext fun i => s.fixes _ (v i)

lemma upS (v : HEs L z m) : atP z (up L m) *ᵥ sE L z m v = 0 := by
  funext j
  cases j with
  | inr i => exact up_last _ _ _ _ i
  | inl p =>
    obtain ⟨i,k⟩ := p
    have e := up_low L m z (sE L z m v) i
    exact congrFun (e.trans (s.cycle (2*i.val+2) (v i.succ))) k

lemma downS (v : HOs L z m) : atP z (down L m) *ᵥ sO L z m v = 0 := by
  funext j
  obtain ⟨i,k⟩ := j
  induction i using Fin.lastCases with
  | last => exact congrFun (down_last L m z (sO L z m v)) k
  | cast i =>
    have e := down_low L m z (sO L z m v) i
    exact congrFun (e.trans (s.cycle _ (v i))) k

lemma pDown {v : Od L m} (h : v ∈ Domain L m z) :
    pE L z m (atP z (down L m) *ᵥ v) = 0 := by
  funext i
  change pr L z (2*i.val+1) ((atP z (down L m) *ᵥ v) ∘ E L m i) = 0
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨u,e⟩ := (domain _).mp h
    exact (congrArg (pr L z (2*m+1)) ((down_last L m z v).trans e.symm)).trans (s.bdy _ u)
  | cast i =>
    exact (congrArg (pr L z (2*i.val+1)) (down_low L m z v i)).trans (s.bdy _ (v ∘ oddCol L m i))

lemma pUp (v : Ev L m) : pO L z m (atP z (up L m) *ᵥ v) = 0 := by
  funext i
  change pr L z (2*i.val+2) ((atP z (up L m) *ᵥ v) ∘ oddCol L m i) = 0
  exact (congrArg (pr L z (2*i.val+2)) (up_low L m z v i)).trans (s.bdy _ (v ∘ E L m i.succ))
end Square
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz.Square
open Matrix Set Module
variable {n m : ℕ} {L : Complex n} {z : Pts n} (s : Square L z)
include s

lemma pre {i : ℕ} (x : V L (i+1)) (a : bd L z i x = 0) (h : pr L z (i+1) x = 0) :
    ∃ y, atP z (L.d i) *ᵥ y = x := by
  refine ⟨sectionD L z (i+1) x,?_⟩
  have u := s.diff i x a
  rw [h] at u
  exact (sub_eq_zero.mp u.symm).symm

lemma kerO (x : Od L m) (b : atP z (down L m) *ᵥ x = 0) (p : pO L z m x = 0) :
    ∃ y, atP z (up L m) *ᵥ y = x := by
  have last := down_last L m z x
  rw [b] at last
  have eq (i : Fin m) : ∃ y, atP z (L.d (2*i.val+1)) *ᵥ y = x ∘ oddCol L m i := by
    apply s.pre (i:=2*i.val+1) _ _ (congrFun p i)
    change atP z (L.d (2*i.val)) *ᵥ (x ∘ oddCol L m i) = 0
    rw [← down_low L m z x i,b]
    rfl
  choose y hy using eq
  let g : (i : Fin (m+1)) → ((L.row (2*i.val)).I → ℂ) :=
    Fin.cases (motive:=fun i => (L.row (2*i.val)).I → ℂ) 0 y
  let G : (evenR L m).I → ℂ := fun k => g k.1 k.2
  have mid (i : Fin m) : G ∘ E L m i.succ = y i := by
    change g i.succ = y i
    exact Fin.cases_succ _
  refine ⟨G,?_⟩
  funext q
  cases q with
  | inr j => exact (up_last L m z G j).trans (congrFun last j)
  | inl k =>
    obtain ⟨i,j⟩ := k
    have h := up_low L m z G i
    rw [mid,hy] at h
    exact congrFun h j

lemma kerE (x : Ev L m) (b : atP z (up L m) *ᵥ x = 0) (p : pE L z m x = 0) :
    ∃ y ∈ Domain L m z, atP z (down L m) *ᵥ y = x := by
  have eq (i : Fin (m+1)) : ∃ y, atP z (L.d (2*i.val)) *ᵥ y = x ∘ E L m i := by
    apply s.pre (i:=2*i.val) _ _ (congrFun p i)
    cases i using Fin.cases with
    | zero => exact funext (fun e => nomatch e)
    | succ i =>
      change atP z (L.d (2*i.val+1)) *ᵥ (x ∘ E L m i.succ) = 0
      rw [← up_low L m z x i,b]
      rfl
  choose y hy using eq
  let G : Od L m := Sum.elim (fun j : (lowerR L m).I => y j.1.castSucc j.2)
    (x ∘ E L m (Fin.last m))
  refine ⟨G,(domain _).mpr ⟨_,hy (Fin.last m)⟩,?_⟩
  funext q
  obtain ⟨i,j⟩ := q
  induction i using Fin.lastCases with
  | last => exact congrFun (down_last L m z G) j
  | cast i => exact congrFun ((down_low L m z G i).trans (hy i.castSucc)) j

end FrameSyz.Square
end
end

section
noncomputable section
namespace FrameSyz
open Filter Set Topology MvPolynomial Module
variable {n k c : ℕ} {z : Pts n} {J K : Ideal (R n)}

structure Slice (z : Pts n) (J K : Ideal (R n)) (c : ℕ) where
  g : Param c → Pts n
  N : Param c →L[ℂ] Pts n
  f : Fin c → R n
  base : g 0 = z
  analytic : AnalyticAt ℂ g 0
  der : HasFDerivAt g N 0
  maps : ∀ᶠ y in 𝓝 0, Van (g y) J
  van : Van z K
  mem : ∀ i, f i ∈ K
  eq : ∀ i y, df z (f i) (N y) = y i

def tailIncl (k c : ℕ) : Param c →L[ℂ] Param (k+c) :=
  ContinuousLinearMap.pi fun i => if h : i.val < k then 0 else
    ContinuousLinearMap.proj ⟨i.val-k,by omega⟩

lemma tail_coord (y : Param c) (i : Fin c) : tailIncl k c y (Fin.natAdd k i) = y i := by
  simp [tailIncl,Fin.natAdd]

lemma reach (q : Chart z K k) (l : Pts n →L[ℂ] ℂ) (e : ∀ u, l (q.D u) = 0) :
    ∃ f ∈ K, df z f = l := by
  have a : l.toLinearMap ∈ cot z K := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=cot z K),
      Submodule.mem_dualAnnihilator]
    intro w hw
    rw [Submodule.mem_dualCoannihilator] at hw
    have t : tangent z K w := fun f hf => hw _ ⟨f,hf,rfl⟩
    change l w = 0
    exact (congrArg l (q.left _ t).symm).trans (e _)
  obtain ⟨f,hf,b⟩ := a
  exact ⟨f,hf,ContinuousLinearMap.ext (fun x => DFunLike.congr_fun b x)⟩

theorem normal {d : ℕ} (p : Chart z J d) (q : Chart z K k)
    (h : J ≤ K) (e : k+c=d) : Nonempty (Slice z J K c) := by
  subst d
  obtain ⟨a,b,_,l⟩ := p.align q h (Nat.le_add_right k c)
  let coord := fun i : Fin c => (ContinuousLinearMap.proj (Fin.natAdd k i)).comp a.L
  have t (i : Fin c) (x : Param k) : coord i (b.D x) = 0 := by
    rw [← l]
    simp [coord,a.right,inclMap,Fin.natAdd]
  choose f df eq using fun i => reach b (coord i) (t i)
  let M := tailIncl k c
  have v : Van z K := by simpa only [b.base] using b.near.self_of_nhds.2.1
  refine ⟨a.S ∘ M,a.D.comp M,f,by simp [a.base],?_,?_,?_,v,df,?_⟩
  · exact (show AnalyticAt ℂ a.S (M 0) by simpa using a.analytic).comp (M.analyticAt _)
  · exact (show HasFDerivAt a.S a.D (M 0) by simpa using a.der).comp 0 M.hasFDerivAt
  · have t' : Tendsto M (𝓝 0) (𝓝 0) := by simpa using M.continuous.tendsto 0
    exact (t'.eventually a.near).mono fun _ x => x.2.1
  · intro i y
    rw [eq]
    change a.L (a.D (M y)) (Fin.natAdd k i) = _
    rw [a.right,tail_coord]

namespace Slice
variable (s : Slice z J K c)
def dir (i : Fin c) := s.N (Pi.single i 1)
lemma tangentN (y : Param c) : tangent z J (s.N y) := by
  rw [← s.der.fderiv]
  exact tan_comp s.base s.analytic s.maps y
lemma tangentD (i : Fin c) : tangent z J (s.dir i) := s.tangentN _
lemma del_eq (i k : Fin c) : del z (s.dir k) (s.f i) = if i=k then 1 else 0 := by
  change df z (s.f i) (s.N _) = _
  simp [s.eq, Pi.single_apply]
end Slice
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Filter Set Topology MvPolynomial Module Matrix
variable {n k c : ℕ} {z : Pts n} {J K : Ideal (R n)} {L : Complex n}

lemma harm_high (r : Resolves J L) (v : Van z J) {i : ℕ}
    (a : Exact z (L.d i) (L.d (i+1))) (x : Harm L z (i+2)) : x = 0 := by
  have s := square r v
  obtain ⟨u,e⟩ := (a x.val).mp (s.cycle _ x)
  have t := s.bdy (i+2) u
  change bd L z (i+2) u = x.val at e
  rwa [e,s.fixes] at t

lemma harm_base (h : Cover J K (L.d 0)) (v : Van z K) :
    finrank ℂ (Harm L z 1) = Fintype.card (L.row 0).I := by
  have b (x : V L 1) : bd L z 0 x = 0 := Subsingleton.elim _ _
  have q (x : V L 2) : bd L z 1 x = 0 := by
    exact (at_const z (L.d 0) x).symm.trans (vanish v (h.range _))
  have t : Harm L z 1 = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    refine ⟨x,?_⟩
    simp only [project,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,b,q,map_zero,sub_zero]
  rw [t,finrank_top]
  exact Module.finrank_pi _

theorem action {d : ℕ} (a : Chart z J d) (b : Chart z K k) (e : k+c=d)
    (r : Resolves J L) (h : Cover J K (L.d 0)) (s : Slice z J K c) :
    ∃ P : Fock c (fun i => ↥(Harm L z i)), ∀ i j, P.b i j = beta L z (s.dir i) j := by
  choose H m using fun i => nullhom r h (s.mem i)
  have v : Van z J := h.sub.trans s.van
  refine ⟨⟨fun i => beta L z (s.dir i),fun i => eta L z (H i),?_,
    fun _ => Subsingleton.elim _ _,?_⟩,fun _ _ => rfl⟩
  · intro i j u x
    rw [mixed_relation r (m i) v (s.van (s.mem i)) (s.tangentD j),s.del_eq]
    split <;> simp
  · rintro (_|j) hj x
    · omega
    exact harm_high r v (concentrated a b (by omega) r h (by omega)) x

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Matrix Set Module MvPolynomial
variable {n c : ℕ} {I J : Type} [Fintype I] [Fintype J] (L : Complex n) (m : ℕ) (z w : Pts n)

lemma row_diff (e : I → J) (v : I → R n) (y : J → ℂ) :
    (∑ j, del z w (row e v j) * y j) = ∑ i, del z w (v i) * y (e i) := by
  classical
  simp only [row,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro j _ ne
    simp [Ne.symm ne]
  · simp

lemma up_jac (x : (evenR L m).I → ℂ) (i : Fin m) :
    (jac z w (up L m) *ᵥ x) ∘ oddCol L m i =
    jac z w (L.d (2*i.val+1)) *ᵥ (x ∘ E L m i.succ) := by
  funext j
  exact row_diff z w (evenCol L m i) (L.d (2*i.val+1) j) x

lemma down_jac (x : (oddR L m).I → ℂ) (i : Fin m) :
    (jac z w (down L m) *ᵥ x) ∘ E L m i.castSucc =
    jac z w (L.d (2*i.val)) *ᵥ (x ∘ oddCol L m i) := by
  funext j
  change (∑ y,del z w (downAt L m i.castSucc j y)*x y) = _
  rw [downAt,Fin.lastCases_castSucc]
  exact row_diff z w (oddCol L m i) (L.d (2*i.val) j) x

lemma down_jac_last (x : (oddR L m).I → ℂ) :
    (jac z w (down L m) *ᵥ x) ∘ E L m (Fin.last m)  = 0 := by
  funext j
  change (∑ y,del z w (downAt L m (Fin.last m) j y)*x y) = _
  rw [downAt,Fin.lastCases_last]
  classical
  refine (row_diff z w Sum.inr (std (n:=n) (L.row (2*m)) j) x).trans ?_
  apply Finset.sum_eq_zero
  intro i _
  change (L.row (2*m)).I at j
  by_cases e : j = i <;> simp [std,Matrix.one_apply,e,del,df]

variable {A B : Rows} {J' K : Ideal (R n)} {z}

lemma jac_dir (s : Slice z J' K c) (y : Param c) (D : Grid n A B) :
    jac z (s.N y) D = ∑ i, y i • jac z (s.dir i) D := by
  have h : ∑ i, y i • (Pi.single i 1 : Param c) = y := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  ext j k
  calc
    _ = df z (D j k) (s.N (∑ i, y i • (Pi.single i 1 : Param c))) := by rw [h]; rfl
    _ = _ := by simp [map_sum,jac,Matrix.sum_apply,Slice.dir,del]

lemma beta_dir (s : Slice z J' K c) (y : Param c) (j : ℕ) :
    beta L z (s.N y) j = ∑ i, y i • beta L z (s.dir i) j := by
  apply LinearMap.ext
  intro x
  change pr L z j (jac z (s.N y) (L.pad.d j) *ᵥ x.val) = _
  rw [jac_dir,Matrix.sum_mulVec]
  simp only [map_sum,Matrix.smul_mulVec,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Matrix Set Module FrameRank
variable {n m c : ℕ} {L : Complex n} {z : Pts n} {I : Type} [Fintype I]
  {N : Param c →L[ℂ] Pts n} {B : Bott I c}

def foldLink (s : Square L z) (a : (I → ℂ) ≃ₗ[ℂ] HEs L z m)
    (b : (I → ℂ) ≃ₗ[ℂ] HOs L z m)
    (d : ∀ y v (i : Fin m), b (B.U (y,0) *ᵥ v) i = beta L z (N y) (2*i.val+2) (a v i.succ))
    (u : ∀ y v (i : Fin m), a (B.W (y,0) *ᵥ v) i.castSucc = beta L z (N y) (2*i.val+1) (b v i))
    (t : ∀ y v, a (B.W (y,0) *ᵥ v) (Fin.last m) = 0) :
    Link L m z N B where
  pe := a.symm.toLinearMap.comp (pE L z m)
  po := b.symm.toLinearMap.comp (pO L z m)
  se := (sE L z m).comp a.toLinearMap
  so := (sO L z m).comp b.toLinearMap
  rE := by intro v; change a.symm (pE L z m (sE L z m (a v))) = _; rw [s.rightE,a.symm_apply_apply]
  rO := by intro v; change b.symm (pO L z m (sO L z m (b v))) = _; rw [s.rightO,b.symm_apply_apply]
  image := fun v => sO_image (b v)
  sE := fun v => s.upS (a v)
  sO := fun v => s.downS (b v)
  pE := fun v h => (congrArg a.symm (s.pDown h)).trans (map_zero _)
  pO := fun v => (congrArg b.symm (s.pUp v)).trans (map_zero _)
  kerE := fun v h e => s.kerE v h ((map_eq_zero_iff _ a.symm.injective).mp e)
  kerO := fun v _ h e => s.kerO v h ((map_eq_zero_iff _ b.symm.injective).mp e)
  dE := by
    intro y v
    apply b.symm_apply_eq.mpr
    funext i
    rw [d]
    exact congrArg (pr L z (2*i.val+2)) (up_jac L m z (N y) (sE L z m (a v)) i)
  dO := by
    intro y v
    apply a.symm_apply_eq.mpr
    funext i
    induction i using Fin.lastCases with
    | last =>
      rw [t]
      exact (congrArg (pr L z (2*m+1)) (down_jac_last L m z (N y) (sO L z m (b v)))).trans (map_zero _)
    | cast i =>
      rw [u]
      exact congrArg (pr L z (2*i.val+1)) (down_jac L m z (N y) (sO L z m (b v)) i)
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open FrameRank Matrix Module
variable {n m c : ℕ} {L : Complex n} {z : Pts n} {I : Type} [Fintype I]
  {J K : Ideal (R n)} {B : Bott I c}

def symbols (s : Slice z J K c) (q : Square L z)
    (P : Fock c (fun i => ↥(Harm L z i))) (t : ∀ i j, P.b i j = beta L z (s.dir i) j)
    (A : Fock.Side (fun i => ↥(Harm L z i)) c 1 I)
    (D : Fock.Side (fun i => ↥(Harm L z i)) c (-1) I)
    (u : ∀ x v, D.enc (B.U x *ᵥ v) = P.act x (A.enc v))
    (w : ∀ x v, A.enc (B.W x *ᵥ v) = P.act x (D.enc v))
    (h : c ≤ 2*m) : Link L m z s.N B := by
  have eff (y : Param c) (v : ∀ j, ↥(Harm L z j)) (j : ℕ) :
      P.act (y,0) v (j+1) = beta L z (s.N y) (j+1) (v (j+2)) := by
    rw [P.act_succ,beta_dir L s]
    have a : P.up 0 j = 0 := by simp [Fock.up]
    rw [a,LinearMap.zero_apply,add_zero]
    simp only [Fock.dn,t]
  refine foldLink q (Fock.evenEquiv P A h) (Fock.oddEquiv P D h) ?_ ?_ ?_
  · intro y v i
    exact (congrFun (u (y,0) v) (2*i.val+2)).trans (eff _ _ (2*i.val+1))
  · intro y v i
    exact (congrFun (w (y,0) v) (2*i.val+1)).trans (eff _ _ (2*i.val))
  · intro y v
    have r := (congrFun (w (y,0) v) (2*m+1)).trans (eff _ _ (2*m))
    rw [P.high (2*m+1) (by omega) (D.enc v (2*m+2)),map_zero] at r
    exact r
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Matrix Set MvPolynomial Filter Topology
variable {n c : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def AN (F : Param c → Matrix A B ℂ) := ∀ i j, AnalyticAt ℂ (fun x => F x i j) 0

def Jx (F : Param c → Matrix A B ℂ) (v : Param c) : Matrix A B ℂ :=
  Matrix.of fun i j => fderiv ℂ (fun x => F x i j) 0 v

lemma ana (z : Pts n) (p : R n) : AnalyticAt ℂ (fun x => eval x p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simp; exact analyticAt_const
  | add p q h k => simp only [map_add]; exact h.add k
  | mul_X p i h =>
    simp only [map_mul,eval_X]
    exact h.mul ((ContinuousLinearMap.proj i : Pts n →L[ℂ] ℂ).analyticAt z)

variable {F : Param c → Matrix A B ℂ} {G : Param c → Matrix B C ℂ}

lemma AN.mul (h : AN F) (k : AN G) : AN (fun x => F x * G x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ (fun a _ => (h i a).mul (k a j))

lemma AN.const (M : Matrix A B ℂ) : AN (fun _ : Param c => M) := fun _ _ => analyticAt_const

lemma AN.near (h : AN F) : ∀ᶠ x in 𝓝 0, ContinuousAt F x := by
  have a : ∀ᶠ x in 𝓝 0, ∀ i j, ContinuousAt (fun y => F y i j) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (h i j).eventually_analyticAt.mono (fun _ e => e.continuousAt)
  filter_upwards [a] with x hx
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr (hx i)

lemma AN.det [DecidableEq A] {P : Param c → Matrix A A ℂ} (h : AN P) :
    AnalyticAt ℂ (fun x => (P x).det) 0 := by
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact AnalyticAt.mul analyticAt_const (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

lemma AN.inv [DecidableEq A] {P : Param c → Matrix A A ℂ} (h : AN P) (u : P 0 = 1) :
    AN (fun x => (P x)⁻¹) := by
  have t : (P 0).det ≠ 0 := by simp [u]
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  apply (h.det.inv t).mul
  apply AN.det
  intro a b
  by_cases k : a = j
  · simp [k]; exact analyticAt_const
  · simp [k]; exact h a b

lemma Jx_mul (h : AN F) (k : AN G) (v : Param c) :
    Jx (fun x => F x * G x) v = F 0 * Jx G v + Jx F v * G 0 := by
  ext i j
  simp only [Matrix.add_apply,Jx,Matrix.of_apply,Matrix.mul_apply]
  rw [fderiv_fun_sum]
  · rw [ContinuousLinearMap.sum_apply,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [((h i a).differentiableAt.hasFDerivAt.fun_mul (k a j).differentiableAt.hasFDerivAt).fderiv]
    simp [mul_comm]
  · intro a _
    exact (h i a).differentiableAt.mul (k a j).differentiableAt

@[simp] lemma Jx_const (M : Matrix A B ℂ) (v : Param c) : Jx (fun _ => M) v = 0 := by
  ext; simp [Jx]

lemma Jx_eq {P : Param c → Matrix A B ℂ} (h : P =ᶠ[𝓝 0] F) (v : Param c) : Jx P v = Jx F v := by
  ext i j
  have t : (fun x => P x i j) =ᶠ[𝓝 0] (fun x => F x i j) := h.mono fun _ h => congrArg (fun M => M i j) h
  simp [Jx,t.fderiv_eq]

lemma Jx_vec (h : AN F) (x : B → ℂ) (v : Param c)
    (e : ∀ᶠ y in 𝓝 0, F y *ᵥ x = F 0 *ᵥ x) : Jx F v *ᵥ x = 0 := by
  let D : Matrix B Unit ℂ := Matrix.of fun i _ => x i
  have t : (fun y => F y * D) =ᶠ[𝓝 0] (fun _ => F 0 * D) := by
    filter_upwards [e] with y hy
    exact Matrix.ext fun i _ => congrFun hy i
  have a := Jx_eq t v
  rw [Jx_mul h (AN.const D),Jx_const,Jx_const,Matrix.mul_zero,zero_add] at a
  exact funext fun i => congrArg (fun M : Matrix A Unit ℂ => M i ()) a

end FrameSyz
end
noncomputable section
namespace FrameSyz
open Matrix Set Filter Topology Module
open scoped Classical
variable {n c : ℕ} {A B T : Type} [Fintype A] [Fintype B] [Fintype T]

lemma splittings (T : Type) [Fintype T] (P : Matrix A B ℂ) (e : P.rank = Fintype.card T) :
    ∃ (M : Matrix T A ℂ) (D : Matrix B T ℂ), M * P * D = 1 := by
  have u : finrank ℂ (T → ℂ) = finrank ℂ (LinearMap.range P.mulVecLin) :=
    (Module.finrank_pi _).trans e.symm
  obtain ⟨E⟩ := FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq.mpr u
  obtain ⟨R,h⟩ := P.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    P.mulVecLin.range_rangeRestrict
  let dom := (LinearMap.range P.mulVecLin)
  obtain ⟨S,k⟩ := dom.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨LinearMap.toMatrix' (E.symm.toLinearMap.comp S),LinearMap.toMatrix' (R.comp E.toLinearMap),?_⟩
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.one_mulVec,LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearMap.comp_apply]
  have t : P *ᵥ R (E v) = dom.subtype (E v) := congrArg Subtype.val (DFunLike.congr_fun h (E v))
  have a : S (dom.subtype (E v)) = E v := DFunLike.congr_fun k (E v)
  change E.symm (S (P *ᵥ R (E v))) = _
  rw [t,a,E.symm_apply_apply]

structure LocalFrame (P : Matrix A B ℂ) (M : Matrix T A ℂ) (D : Matrix A T ℂ) : Prop where
  left : ∀ v, M *ᵥ (D *ᵥ v) = v
  sub : ∀ v, D *ᵥ v ∈ P.mulVecLin.range
  right : ∀ x ∈ P.mulVecLin.range, D *ᵥ (M *ᵥ x) = x

lemma normalize_frame (P : Matrix A B ℂ) (M : Matrix T A ℂ) (D : Matrix B T ℂ)
    (e : P.rank = Fintype.card T) (u : IsUnit (M * P * D).det) :
    LocalFrame P M (P * D * (M * P * D)⁻¹) := by
  let Q := P * D * (M * P * D)⁻¹
  have q : M * Q = 1 := by
    unfold Q; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ u]
  have l (v) : M *ᵥ (Q *ᵥ v) = v := by rw [Matrix.mulVec_mulVec,q,Matrix.one_mulVec]
  have b (v) : Q *ᵥ v ∈ P.mulVecLin.range := by
    unfold Q
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact ⟨_,rfl⟩
  have i : Function.Injective Q.mulVecLin := Function.LeftInverse.injective
    (show Function.LeftInverse M.mulVecLin Q.mulVecLin from l)
  have s : Q.mulVecLin.range ≤ P.mulVecLin.range := by rintro _ ⟨v,rfl⟩; exact b v
  have a := Submodule.eq_of_le_of_finrank_eq s
    ((LinearMap.finrank_range_of_inj i).trans ((Module.finrank_pi _).trans e.symm))
  refine ⟨l,b,?_⟩
  intro x hx
  rw [← a] at hx
  obtain ⟨v,rfl⟩ := hx
  change Q *ᵥ (M *ᵥ (Q *ᵥ v)) = _
  rw [l]; rfl

lemma basis_at (T : Type) [Fintype T] {F : Param c → Matrix A B ℂ}
    (h : AN F) (rank : ∀ᶠ y in 𝓝 0, (F y).rank = Fintype.card T) :
    ∃ (M : Matrix T A ℂ) (D : Param c → Matrix A T ℂ), AN D ∧
      ∀ᶠ y in 𝓝 0, LocalFrame (F y) M (D y) := by
  obtain ⟨M,D,u⟩ := splittings T _ rank.self_of_nhds
  have k := ((AN.const M).mul h).mul (AN.const D)
  refine ⟨M,_,(h.mul (AN.const D)).mul (k.inv u),?_⟩
  filter_upwards [rank,k.det.continuousAt.eventually_ne (by simp [u] :
    (M * F 0 * D).det ≠ 0)] with y r a
  exact normalize_frame _ _ _ r (isUnit_iff_ne_zero.mpr a)

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Matrix Set Module
variable {n m : ℕ} {L : Complex n} {z : Pts n} {J : Ideal (R n)}

lemma up_domain (L : Complex n) (m : ℕ) (z : Pts n) (x : Ev L m) :
    atP z (up L m) *ᵥ x ∈ Domain L m z := by
  rw [domain,show (atP z (up L m) *ᵥ x) ∘ Sum.inr = 0 from funext (up_last L m z x)]
  exact Submodule.zero_mem _

lemma up_down (r : Resolves J L) (v : Van z J) (x : Ev L m) :
    atP z (down L m) *ᵥ (atP z (up L m) *ᵥ x) = 0 := by
  funext j
  obtain ⟨i,a⟩ := j
  induction i using Fin.lastCases with
  | last => exact (congrFun (down_last L m z (atP z (up L m) *ᵥ x)) a).trans (up_last L m z x a)
  | cast i =>
    have e := down_low L m z (atP z (up L m) *ᵥ x) i
    rw [up_low] at e
    exact congrFun (e.trans (squares_at v (syz_sq (r (2*i.val))) (x ∘ E L m i.succ))) a

lemma down_up (r : Resolves J L) (v : Van z J) {x : Od L m} (h : x ∈ Domain L m z) :
    atP z (up L m) *ᵥ (atP z (down L m) *ᵥ x) = 0 :=
  down_squares L m z r v x ((domain x).mp h)
end FrameSyz
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage
noncomputable section
namespace FrameRank
variable {I T : Type} [Fintype I] [Fintype T] {n p p' s s' l : ℕ}

structure Flat (T : Type) [Fintype T] (P : Presentation n p s) (z : Cn l → Cn (n+1))
    (O : Set (Cn l)) where
  j : Cn l → Matrix (Fin p) T ℂ
  c : Cn l → Matrix T (Fin s) ℂ
  cj : ContinuousOn j O
  cc : ContinuousOn c O
  inj : ∀ x ∈ O, Function.Injective (j x).mulVec
  sur : ∀ x ∈ O, Function.Surjective (c x).mulVec
  fac : ∀ x ∈ O, A P.A (z x) = j x * c x

structure Symbols (P : Bott I l) (F G : Cn l → Matrix T T ℂ) where
  πE : (T → ℂ) →ₗ[ℂ] (I → ℂ)
  πO : (T → ℂ) →ₗ[ℂ] (I → ℂ)
  sE : (I → ℂ) →ₗ[ℂ] (T → ℂ)
  sO : (I → ℂ) →ₗ[ℂ] (T → ℂ)
  pE : ∀ x, πE (sE x) = x
  pO : ∀ x, πO (sO x) = x
  cE : ∀ x, G 0 *ᵥ sE x = 0
  cO : ∀ x, F 0 *ᵥ sO x = 0
  bE : ∀ x, πE (F 0 *ᵥ x) = 0
  bO : ∀ x, πO (G 0 *ᵥ x) = 0
  sqE : ∀ x, G 0 *ᵥ (F 0 *ᵥ x) = 0
  sqO : ∀ x, F 0 *ᵥ (G 0 *ᵥ x) = 0
  exE : ∀ x, G 0 *ᵥ x = 0 → πE x = 0 → ∃ y, F 0 *ᵥ y = x
  exO : ∀ x, F 0 *ᵥ x = 0 → πO x = 0 → ∃ y, G 0 *ᵥ y = x
  dF : Cn l → Matrix T T ℂ
  dG : Cn l → Matrix T T ℂ
  diffF : ∀ i j, DifferentiableAt ℂ (fun x => F x i j) 0
  diffG : ∀ i j, DifferentiableAt ℂ (fun x => G x i j) 0
  jacF : ∀ v i j, fderiv ℂ (fun x => F x i j) 0 v = dF v i j
  jacG : ∀ v i j, fderiv ℂ (fun x => G x i j) 0 v = dG v i j
  symbolF : ∀ v x, πE (dF v *ᵥ sO x) = P.W (v,0) *ᵥ x
  symbolG : ∀ v x, πO (dG v *ᵥ sE x) = P.U (v,0) *ᵥ x

structure ChartData (T : Type) [Fintype T] (B : Bott I l)
    (P : Presentation n p s) (Q : Presentation n p' s')
    (d : Pol n p p') (δ : Pol n p' p) (z : Cn l → Cn (n+1)) (O : Set (Cn l)) where
  even : Flat T P z O
  odd : Flat T Q z O
  F : Cn l → Matrix T T ℂ
  G : Cn l → Matrix T T ℂ
  cf : ContinuousOn F O
  cg : ContinuousOn G O
  down : ∀ x ∈ O, A d (z x) * odd.j x = even.j x * F x
  up : ∀ x ∈ O, A δ (z x) * even.j x = odd.j x * G x
  symbol : Symbols B F G
end FrameRank
end
end

section
noncomputable section
namespace FrameSyz
open FrameRank Matrix Set Filter Topology Module
variable {n m c : ℕ} {L : Complex n} {z : Pts n} {I : Type} [Fintype I] {a b : Rows}
  {J K : Ideal (R n)} {B : Bott I c}

lemma atAN (s : Slice z J K c) (A : Grid n a b) : AN (fun x => atP (s.g x) A) :=
  fun i j => (ana _ (A i j)).comp s.analytic

lemma atJx (s : Slice z J K c) (A : Grid n a b) (v : Param c) :
    Jx (fun x => atP (s.g x) A) v = jac z (s.N v) A := by
  ext i j
  have h := (dev (s.g 0) (A i j)).comp 0 s.der
  rw [s.base] at h
  exact DFunLike.congr_fun h.fderiv v

abbrev LiftMat (L : Complex n) (m : ℕ) := Matrix (oddR L m).I (evenR L m).I ℂ
abbrev DropMat (L : Complex n) (m : ℕ) := Matrix (evenR L m).I (oddR L m).I ℂ
abbrev EndMat (L : Complex n) (m : ℕ) := Matrix (evenR L m).I (evenR L m).I ℂ

structure Packet (L : Complex n) (m : ℕ) (s : Slice z J K c) where
  M : DropMat L m
  D : Param c → LiftMat L m
  an : AN D
  near : ∀ᶠ x in 𝓝 0, LocalFrame (atP (s.g x) (lastGrid L m)) M (D x)

namespace Packet
variable {s : Slice z J K c} (p : Packet L m s)
def F (x : Param c) : EndMat L m := atP (s.g x) (down L m) * p.D x
def G (x : Param c) : EndMat L m := p.M * atP (s.g x) (up L m)
lemma fAN : AN p.F := (atAN s (down L m)).mul p.an
lemma gAN : AN p.G := (AN.const p.M).mul (atAN s (up L m))
lemma zero : LocalFrame (atP z (lastGrid L m)) p.M (p.D 0) := by
  simpa only [s.base] using p.near.self_of_nhds

lemma f0 (v : Ev L m) : p.F 0 *ᵥ v = atP z (down L m) *ᵥ (p.D 0 *ᵥ v) := by
  unfold F; rw [s.base,Matrix.mulVec_mulVec]
lemma g0 (v : Ev L m) : p.G 0 *ᵥ v = p.M *ᵥ (atP z (up L m) *ᵥ v) := by
  unfold G; rw [s.base,Matrix.mulVec_mulVec]
lemma dg0 (v : Ev L m) : p.D 0 *ᵥ (p.G 0 *ᵥ v) = atP z (up L m) *ᵥ v := by
  rw [p.g0]
  exact p.zero.right _ (up_domain L m z v)

lemma const_on {v : Od L m} (h : ∀ w, v ∈ Domain L m w) (x : Param c) :
    Jx p.D x *ᵥ (p.M *ᵥ v) = 0 := by
  apply Jx_vec p.an
  filter_upwards [p.near] with y hy
  exact (hy.right _ (h (s.g y))).trans (p.zero.right _ (h z)).symm

lemma fDer {v : Od L m} (h : ∀ w, v ∈ Domain L m w) (x : Param c) :
    Jx p.F x *ᵥ (p.M *ᵥ v) = jac z (s.N x) (down L m) *ᵥ v := by
  unfold F
  rw [Jx_mul (atAN s (down L m)) p.an,atJx,Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,p.const_on h,
    Matrix.mulVec_zero,zero_add,p.zero.right _ (h z)]

lemma gDer (v : Ev L m) (x : Param c) :
    p.D 0 *ᵥ (Jx p.G x *ᵥ v) = jac z (s.N x) (up L m) *ᵥ v := by
  unfold G
  rw [Jx_mul (AN.const p.M) (atAN s (up L m)),atJx,Jx_const,
    Matrix.zero_mul,add_zero,← Matrix.mulVec_mulVec]
  apply p.zero.right
  apply (domain _).mpr
  have a : (jac z (s.N x) (up L m) *ᵥ v) ∘ Sum.inr = 0 := by
    funext i
    change (∑ j, del z (s.N x) 0 * v j) = 0
    simp
  rw [a]
  exact Submodule.zero_mem _

def symbols (r : Resolves J L) (a : Link L m z s.N B) (stable : ∀ w v, a.so v ∈ Domain L m w) :
    FrameRank.Symbols B p.F p.G where
  πE := a.pe
  πO := a.po.comp (p.D 0).mulVecLin
  sE := a.se
  sO := p.M.mulVecLin.comp a.so
  pE := a.rE
  pO := fun x => (congrArg a.po (p.zero.right _ (a.image x))).trans (a.rO x)
  cE := by intro x; rw [p.g0,a.sE,Matrix.mulVec_zero]
  cO := by
    intro x
    rw [p.f0]
    change atP z (down L m) *ᵥ (p.D 0 *ᵥ (p.M *ᵥ a.so x)) = 0
    rw [p.zero.right _ (a.image x),a.sO]
  bE := by intro x; rw [p.f0]; exact a.pE _ (p.zero.sub _)
  bO := fun x => (congrArg a.po (p.dg0 x)).trans (a.pO x)
  sqE := by
    intro x
    have v : Van z J := by simpa only [s.base] using s.maps.self_of_nhds
    rw [p.g0,p.f0,down_up r v (p.zero.sub x),Matrix.mulVec_zero]
  sqO := by
    intro x
    have v : Van z J := by simpa only [s.base] using s.maps.self_of_nhds
    rw [p.f0,p.dg0,up_down r v]
  exE := by
    intro v g q
    have t := p.dg0 v
    rw [g,Matrix.mulVec_zero] at t
    obtain ⟨w,h,e⟩ := a.kerE v t.symm q
    exact ⟨p.M *ᵥ w,by rw [p.f0,p.zero.right _ h,e]⟩
  exO := by
    intro v g q
    rw [p.f0] at g
    obtain ⟨w,e⟩ := a.kerO _ (p.zero.sub v) g q
    exact ⟨w,by rw [p.g0,e,p.zero.left]⟩
  dF := Jx p.F
  dG := Jx p.G
  diffF := fun i j => (p.fAN i j).differentiableAt
  diffG := fun i j => (p.gAN i j).differentiableAt
  jacF := fun _ _ _ => rfl
  jacG := fun _ _ _ => rfl
  symbolF := fun v x => (congrArg a.pe (p.fDer (fun w => stable w x) v)).trans (a.dO v x)
  symbolG := fun v x => (congrArg a.po (p.gDer (a.se x) v)).trans (a.dE v x)
end Packet
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open FrameRank Matrix Set Filter Topology Module
variable {n c : ℕ} {A B C : Rows} {I T : Type} [Fintype I] [Fintype T]

def front (A : Rows) (F : Matrix A.I T ℂ) : Matrix (Fin A.size) T ℂ :=
  F.submatrix A.ord id
def rear (A : Rows) (F : Matrix T A.I ℂ) : Matrix T (Fin A.size) ℂ :=
  F.submatrix id A.ord

lemma front_mul (A : Rows) (F : Matrix A.I T ℂ) (v : T → ℂ) :
    front A F *ᵥ v = (F *ᵥ v) ∘ A.ord := rfl

lemma rear_mul (A : Rows) (F : Matrix T A.I ℂ) (v : A.I → ℂ) :
    rear A F *ᵥ (v ∘ A.ord) = F *ᵥ v := by
  funext i
  exact Equiv.sum_comp A.ord (fun j => F i j * v j)

lemma front_cont {F : Param c → Matrix A.I T ℂ} {O : Set (Param c)}
    (h : ContinuousOn F O) : ContinuousOn (fun x => front A (F x)) O :=
  (show Continuous (front A (T:=T)) from continuous_matrix fun i j => by
    exact (continuous_apply j).comp (continuous_apply (A.ord i))).comp_continuousOn h

lemma rear_cont {F : Param c → Matrix T A.I ℂ} {O : Set (Param c)}
    (h : ContinuousOn F O) : ContinuousOn (fun x => rear A (F x)) O :=
  (show Continuous (rear A (T:=T)) from continuous_matrix fun i j => by
    exact (continuous_apply (A.ord j)).comp (continuous_apply i)).comp_continuousOn h

lemma front_inj {F : Matrix A.I T ℂ} (h : Function.Injective F.mulVec) :
    Function.Injective (front A F).mulVec := by
  intro v w e
  apply h
  funext i
  obtain ⟨j,rfl⟩ := A.ord.surjective i
  exact congrFun e j

lemma rear_sur {F : Matrix T A.I ℂ} (h : Function.Surjective F.mulVec) :
    Function.Surjective (rear A F).mulVec := by
  intro v
  obtain ⟨w,rfl⟩ := h v
  exact ⟨w ∘ A.ord,rear_mul _ _ _⟩

lemma flat_product (D : Grid n A B) (z : Pts n) (F : Matrix A.I T ℂ) (G : Matrix T B.I ℂ)
    (h : ∀ v, F *ᵥ (G *ᵥ v) = atP z D *ᵥ v) :
    PosForm.A (encode D) z = front A F * rear B G := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let u := v ∘ B.ord.symm
  have e : v = u ∘ B.ord := by simp [u,Function.comp_def]
  rw [e,encode_mul,← Matrix.mulVec_mulVec,rear_mul,front_mul,h]

lemma flat_chain (D : Grid n A B) (z : Pts n) (F : Matrix B.I T ℂ) (G : Matrix A.I T ℂ)
    (M : Matrix T T ℂ) (h : ∀ v, atP z D *ᵥ (F *ᵥ v) = G *ᵥ (M *ᵥ v)) :
    PosForm.A (encode D) z * front B F = front A G * M := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,front_mul,front_mul,encode_mul,h]

end FrameSyz
end
noncomputable section
namespace FrameSyz
open Matrix Set Filter Topology Module FrameRank
open scoped Classical
variable {n m c : ℕ} {L : Complex n} {z : Pts n} {I : Type} [Fintype I]
  {J K : Ideal (R n)} {B : Bott I c} {s : Slice z J K c}

lemma one_at (a : Rows) (z : Pts n) : atP z (std a) = 1 :=
  Matrix.ext fun i j => by by_cases h : i = j <;> simp [std,atP,Matrix.one_apply,h]

def evenFlat (L : Complex n) (m : ℕ) (g : Param c → Pts n) (U : Set (Param c)) :
    Flat (evenR L m).I (evenP L m) g U where
  j := fun _ => front (evenR L m) 1
  c := fun _ => rear (evenR L m) 1
  cj := continuousOn_const
  cc := continuousOn_const
  inj := fun _ _ => front_inj (by intro x y h; simpa using h)
  sur := fun _ _ => rear_sur (fun x => ⟨x,Matrix.one_mulVec _⟩)
  fac := fun x _ => flat_product (std _) (g x) _ _ (by
    intro v; rw [one_at,Matrix.one_mulVec,Matrix.one_mulVec])

namespace Packet
variable (p : Packet L m s)

def C (x : Param c) := p.M * atP (s.g x) (lastGrid L m)
lemma cAN : AN p.C := (AN.const p.M).mul (atAN s (lastGrid L m))

def Good (x : Param c) :=
  LocalFrame (atP (s.g x) (lastGrid L m)) p.M (p.D x) ∧
    ContinuousAt p.D x ∧ ContinuousAt p.C x ∧ ContinuousAt p.F x ∧ ContinuousAt p.G x

lemma good : ∀ᶠ x in 𝓝 0, p.Good x :=
  p.near.and <| p.an.near.and <| p.cAN.near.and <| p.fAN.near.and p.gAN.near

def oddFlat (U : Set (Param c)) (h : ∀ x ∈ U, p.Good x) :
    Flat (evenR L m).I (oddP L m) s.g U where
  j := fun x => front (oddR L m) (p.D x)
  c := fun x => rear (oddC L m) (p.C x)
  cj := front_cont (fun x hx => (h x hx).2.1.continuousWithinAt)
  cc := rear_cont (fun x hx => (h x hx).2.2.1.continuousWithinAt)
  inj := fun x hx => front_inj (Function.LeftInverse.injective
    (show Function.LeftInverse p.M.mulVec (p.D x).mulVec from (h x hx).1.left))
  sur := by
    intro x hx
    apply rear_sur
    intro v
    obtain ⟨t,e⟩ := (h x hx).1.sub v
    refine ⟨t,?_⟩
    change atP (s.g x) (lastGrid L m) *ᵥ t = _ at e
    rw [C,← Matrix.mulVec_mulVec,e,(h x hx).1.left]
  fac := by
    intro x hx
    apply flat_product
    intro v
    rw [C,← Matrix.mulVec_mulVec]
    exact (h x hx).1.right _ ⟨v,rfl⟩

def chart (r : Resolves J L) (a : Link L m z s.N B) (stable : ∀ w v, a.so v ∈ Domain L m w)
    (U : Set (Param c)) (h : ∀ x ∈ U, p.Good x) :
    ChartData (evenR L m).I B (evenP L m) (oddP L m) (encode (down L m))
      (encode (up L m)) s.g U where
  even := evenFlat L m _ U
  odd := p.oddFlat U h
  F := p.F
  G := p.G
  cf := fun x hx => (h x hx).2.2.2.1.continuousWithinAt
  cg := fun x hx => (h x hx).2.2.2.2.continuousWithinAt
  down := by
    intro x hx
    refine flat_chain (down L m) _ (p.D x) 1 _ ?_
    intro v
    rw [F,Matrix.one_mulVec,Matrix.mulVec_mulVec]
  up := by
    intro x hx
    refine flat_chain (up L m) _ 1 (p.D x) _ ?_
    intro v
    rw [G,Matrix.one_mulVec,← Matrix.mulVec_mulVec]
    exact ((h x hx).1.right _ (up_domain L m _ v)).symm
  symbol := p.symbols r a stable
end Packet
end FrameSyz
end
end

section
noncomputable section
-- Credit: @Baseball6438 and @William7743 for the matrix patch null-set argument in #400606.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400606
namespace ProjectCone
open OMA.S_wp_hodge_conjecture SupportDimension Set Filter MeasureTheory
open scoped Topology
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
variable {d n : ℕ} {X : Set (HSpace n)}
abbrev V (d : ℕ) := HChartSpace d
abbrev Mat (n d : ℕ) := Fin (d+1) → Fin (n+1) → ℂ

def app (M : Mat n d) : V (n+1) →L[ℂ] V (d+1) :=
  ContinuousLinearMap.pi fun j => ∑ i, M j i • ContinuousLinearMap.proj i

lemma app_apply (M : Mat n d) (u : V (n+1)) (j) : app M u j = ∑ i, M j i * u i := by
  simp [app,ContinuousLinearMap.sum_apply]

lemma typical {U : Set (V d)} {g : V d → V (n+1)} (op : IsOpen U)
    (dg : DifferentiableOn ℝ g U) :
    ∀ᵐ M : Mat n d ∂Measure.addHaar, ∀ u ∈ U, g u ≠ 0 → app M (g u) ≠ 0 := by
  have ev (i : Fin (n+1)) : ∀ᵐ M : Mat n d ∂Measure.addHaar,
      ∀ u ∈ U, g u i ≠ 0 → app M (g u) ≠ 0 := by
    apply ae_iff.mpr
    apply measure_mono_null _ (patch_image_null op dg i)
    intro M h
    change ¬∀ u ∈ U, g u i ≠ 0 → app M (g u) ≠ 0 at h
    push Not at h
    obtain ⟨u,hu,nu,eq⟩ := h
    exact row_in_patch hu i nu M fun j => (app_apply M _ j).symm.trans (congrFun eq j)
  filter_upwards [ae_all_iff.mpr ev] with M hm u hu nu
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
  exact hm i u hu hi

lemma typical_cone (sm : SmoothProj n d X) (z : V (n+1)) :
    ∀ᵐ M : Mat n (d+1) ∂Measure.addHaar, ∀ y ∈ coneOf X, y ≠ z → app M (y-z) ≠ 0 := by
  classical
  obtain ⟨_, _, hCharts⟩ := sm
  choose U W g h hu hw hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable W hw
  let tail := fun v : V (d+1) => fun i : Fin d => v i.succ
  have dt : Differentiable ℂ tail := by unfold tail; fun_prop
  let G := fun x (v : V (d+1)) => v 0 • g x (tail v) - z
  have ev (x : T) : ∀ᵐ M : Mat n (d+1) ∂Measure.addHaar,
      ∀ v ∈ tail ⁻¹' U x, G x v ≠ 0 → app M (G x v) ≠ 0 := by
    apply typical ((hu x).1.preimage dt.continuous)
    exact ((((differentiable_apply 0).differentiableOn).smul ((hu x).2.1.comp dt.differentiableOn
      (mapsTo_preimage _ _))).sub_const z).restrictScalars ℝ
  letI : Countable T := hT.to_subtype
  filter_upwards [ae_all_iff.mpr ev] with M hm y hy ny
  have hall : projPt y ∈ ⋃ x, W x := mem_iUnion.mpr ⟨⟨_,hy.2⟩,hxV ⟨_,hy.2⟩⟩
  rw [← hcov] at hall
  obtain ⟨x,hx,mem⟩ := mem_iUnion₂.mp hall
  obtain ⟨u,huu,he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt y := by
    have hz' : projPt y ∈ X ∩ W x := ⟨hy.2,mem⟩
    rw [← himg x] at hz'
    exact hz'
  obtain ⟨c,_,e⟩ := Facts.exists_smul_of_projPt_eq hy.1 ((hu x).2.2 _ huu).1 he.symm
  have t : tail (Fin.cons c u) = u := by ext i; simp [tail]
  have eq : G x (Fin.cons c u) = y-z := by simp [G,t,← e]
  rw [← eq]
  exact hm ⟨x,hx⟩ _ (show tail (Fin.cons c u) ∈ U x by rwa [t]) (by rw [eq]; exact sub_ne_zero.mpr ny)
end ProjectCone
end
end

section
noncomputable section
namespace ProjectCone
open OMA.S_wp_hodge_conjecture SupportDimension Set Filter MeasureTheory Module
open scoped Topology
variable {d n : ℕ} {X : Set (HSpace n)}

theorem choose (sm : SmoothProj n d X) (z w : V (n+1))
    (D : V (d+1) →L[ℂ] V (n+1)) (di : Function.Injective D) (nw : ∀ t, D t ≠ w) :
    ∃ R : V (n+1) →L[ℂ] V (d+1) × ℂ,
      (∀ y ∈ coneOf X, R y ≠ 0) ∧ (∀ y ∈ coneOf X, R y = R z → y = z) ∧
      (∀ u, R (D u) = (u,0)) ∧ R w = (0,1) := by
  have a := typical_cone sm 0
  have b := typical_cone sm z
  have c := typical (g := D) isOpen_univ ((D.restrictScalars ℝ).differentiable).differentiableOn
  have e := typical (g := fun t => D t - w) isOpen_univ
    (((D.restrictScalars ℝ).differentiable).sub_const w).differentiableOn
  obtain ⟨M,ha,hb,hc,he⟩ := (a.and (b.and (c.and e))).exists
  let U : V (d+1) × ℂ →ₗ[ℂ] V (n+1) :=
    D.toLinearMap.coprod (LinearMap.toSpanSingleton ℂ _ w)
  let L := (app M).toLinearMap.comp U
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨t,r⟩ h
    change app M (D t + r • w) = 0 at h
    by_cases hr : r = 0
    · rw [hr,zero_smul,add_zero] at h
      have ht : D t = 0 := Classical.byContradiction fun nt => hc t trivial nt h
      rw [hr,di (ht.trans D.map_zero.symm)]
      rfl
    exfalso
    apply he ((-r⁻¹) • t) trivial (sub_ne_zero.mpr (nw _))
    have eq : D (-r⁻¹ • t) - w = (-r⁻¹) • (D t + r • w) := by
      rw [map_smul,smul_add,neg_smul r⁻¹ (r • w),inv_smul_smul₀ hr,sub_eq_add_neg]
    rw [eq,map_smul,h,smul_zero]
  have same : finrank ℂ (V (d+1) × ℂ) = finrank ℂ (V (d+2)) := by
    simp [V,HChartSpace,finrank_prod]
  let iso := LinearEquiv.ofBijective L
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mp inj⟩
  let R := iso.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (app M)
  have back (v) : R (U v) = v := iso.symm_apply_apply v
  refine ⟨R,?_,?_,?_,?_⟩
  · intro y hy eq
    apply ha y hy hy.1
    rw [sub_zero]
    exact iso.symm.injective (eq.trans iso.symm.map_zero.symm)
  · intro y hy eq
    by_contra ne
    exact hb y hy ne (by rw [map_sub,sub_eq_zero]; exact iso.symm.injective eq)
  · intro t
    simpa [U] using back (t,0)
  · simpa [U] using back (0,1)
end ProjectCone
end
end

section
noncomputable section
namespace ProjectCone
open OMA.S_wp_hodge_conjecture SupportDimension SupportLiftBase Set Filter Metric
open scoped Topology
variable {d n : ℕ} {X : Set (HSpace n)} {z : HChartSpace (n+1)}

lemma compact (hx : ProjAlg n X) :
    IsCompact (sphere (0 : HChartSpace (n+1)) 1 ∩ coneOf X) := by
  let K := {v : HChartSpace (n+1) | ∀ p ∈ FrameSyz.ideal X, MvPolynomial.eval v p = 0}
  have cl : IsClosed K := by
    simp only [K,setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  suffices e : sphere (0 : HChartSpace (n+1)) 1 ∩ coneOf X = sphere 0 1 ∩ K by
    rw [e]; exact (isCompact_sphere _ _).inter_right cl
  ext v
  constructor
  · exact fun h => ⟨h.1,fun p hp => FrameSyz.van h.2 hp⟩
  · rintro ⟨h,k⟩
    have nz : v ≠ 0 := by intro e; simp [e] at h
    refine ⟨h,nz,?_⟩
    by_contra no
    obtain ⟨p,hp,ne⟩ := FrameSyz.out hx nz no
    exact ne (k p hp)

lemma proper_at (hz : z ∈ coneOf X) (hx : ProjAlg n X)
    (R : HChartSpace (n+1) →L[ℂ] HChartSpace d × ℂ)
    (avoids : ∀ y ∈ coneOf X, R y ≠ 0) (uniq : ∀ y ∈ coneOf X, R y = R z → y = z)
    {U : Set (HChartSpace (n+1))} (hu : U ∈ 𝓝[coneOf X] z) :
    ∀ᶠ t in 𝓝 (R z), ∀ y ∈ coneOf X, R y = t → y ∈ U := by
  obtain ⟨W,hw,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  let K := sphere (0 : HChartSpace (n+1)) 1 ∩ coneOf X
  let lift := fun (t : HChartSpace d × ℂ) (v : HChartSpace (n+1)) =>
    ((‖t‖ / ‖R v‖ : ℝ) : ℂ) • v
  let A := {p : (HChartSpace d × ℂ) × HChartSpace (n+1) |
    R (lift p.1 p.2) ≠ p.1 ∨ lift p.1 p.2 ∈ W}
  have good : {R z} ×ˢ K ⊆ interior A := by
    rintro ⟨_,v⟩ ⟨rfl : _ = R z,hv⟩
    have nz := avoids v hv.2
    have c : ContinuousAt (fun p : (HChartSpace d × ℂ) × HChartSpace (n+1) =>
        lift p.1 p.2) (R z,v) := by
      unfold lift
      have nv : ‖R v‖ ≠ 0 := norm_ne_zero_iff.mpr nz
      fun_prop (disch := exact nv)
    apply mem_interior_iff_mem_nhds.mpr
    by_cases eq : R (lift (R z) v) = R z
    · have rz := avoids _ hz
      have nc : ((‖R z‖ / ‖R v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero (norm_ne_zero_iff.mpr rz) (norm_ne_zero_iff.mpr nz)
      have mem : lift (R z) v ∈ coneOf X :=
        ⟨smul_ne_zero nc hv.2.1,by unfold lift; rw [projPt_smul _ nc]; exact hv.2.2⟩
      have wh : W ∈ 𝓝 (lift (R z) v) := by rw [uniq _ mem eq]; exact hw
      filter_upwards [c.eventually wh] with p hp
      exact Or.inr hp
    · filter_upwards [((R.continuous.continuousAt.comp c).sub continuousAt_fst).eventually_ne
        (sub_ne_zero.mpr eq)] with p hp
      exact Or.inl (sub_ne_zero.mp hp)
  obtain ⟨B,C,ob,_,bz,kc,ok⟩ := generalized_tube_lemma isCompact_singleton
    (compact hx) isOpen_interior good
  filter_upwards [ob.mem_nhds (bz (mem_singleton (R z)))] with t ht y hy eq
  let a : ℂ := ((‖y‖⁻¹ : ℝ) : ℂ)
  have ny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy.1
  have na : a ≠ 0 := by unfold a; exact_mod_cast inv_ne_zero ny
  have kv : a • y ∈ K := by
    refine ⟨?_,smul_ne_zero na hy.1,by rw [projPt_smul _ na]; exact hy.2⟩
    simp [K,mem_sphere,a,norm_smul,inv_mul_cancel₀ ny]
  have l : lift t (a • y) = y := by
    have nt : ‖R y‖ ≠ 0 := norm_ne_zero_iff.mpr (avoids _ hy)
    unfold lift
    rw [← eq,map_smul,norm_smul,smul_smul]
    have ha : ‖a‖ = ‖y‖⁻¹ := by simp [a]
    rw [ha]
    have scale : ‖R y‖ / (‖y‖⁻¹ * ‖R y‖) = ‖y‖ := by field_simp
    rw [scale]
    simp [a,ny]
  have g : R (lift t (a • y)) ≠ t ∨ lift t (a • y) ∈ W :=
    @interior_subset _ _ A (t,a • y) (ok ⟨ht,kc kv⟩)
  rw [l] at g
  exact sub ⟨g.resolve_left (not_not.mpr eq),hy⟩
end ProjectCone
end
end

section
noncomputable section
namespace GraphTest
open Polynomial Filter Set Metric
open scoped Topology
variable {d : ℕ}
abbrev E (d : ℕ) := Fin d → ℂ
abbrev Poly (d : ℕ) := Polynomial (MvPolynomial (Fin d) ℂ)
def F (P : Poly d) (x : E d) (t : ℂ) := eval₂ (MvPolynomial.eval x) t P

set_option maxHeartbeats 700000 in
lemma division (P : Poly d) :
    Continuous (fun v : E d × ℂ => F P v.1 v.2) ∧
    ∃ D : E d → ℂ → ℂ → ℂ,
      Continuous (fun v : E d × ℂ × ℂ => D v.1 v.2.1 v.2.2) ∧
      (∀ a b, Differentiable ℂ (D a b)) ∧
      (∀ a b, D a b b = F (derivative P) a b) ∧
      ∀ a b c, F P a c - F P a b = D a b c * (c - b) := by
  induction P using Polynomial.induction_on with
  | C a =>
    refine ⟨?_,fun _ _ _ => 0,continuous_const,fun _ _ => differentiable_const _,?_,?_⟩
    · simpa only [F,eval₂_C,Function.comp_def] using (MvPolynomial.continuous_eval a).comp
        (continuous_fst (X := E d) (Y := ℂ))
    · simp [F]
    · simp [F]
  | add P Q hp hq =>
    obtain ⟨p,D,c,i,s,t⟩ := hp
    obtain ⟨q,D',c',i',s',t'⟩ := hq
    refine ⟨?_,fun a b z => D a b z + D' a b z,c.add c',
      fun a b => (i a b).add (i' a b),?_,?_⟩
    · simpa only [F,eval₂_add,Pi.add_def] using p.add q
    · intro a b
      dsimp only
      rw [s,s']
      simp [F]
    · intro a b z
      rw [add_mul,← t,← t']
      simp only [F,eval₂_add]
      ring
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    obtain ⟨p,D,c,i,s,t⟩ := ih
    refine ⟨?_,fun x b z => D x b z * z + F (C a * X ^ n) x b,?_,
      fun x b => ((i x b).mul differentiable_id).add (differentiable_const _),?_,?_⟩
    · simpa only [F,eval₂_mul,eval₂_X,Pi.mul_def] using p.mul continuous_snd
    · have k : Continuous (fun v : E d × ℂ × ℂ => (v.1,v.2.1)) := by fun_prop
      exact (c.mul continuous_snd.snd).add (p.comp k)
    · intro x b
      dsimp only
      rw [s]
      simp only [F,derivative_mul,derivative_X,mul_one,eval₂_add,eval₂_mul,eval₂_X]
    · intro x b z
      have h := t x b z
      simp only [F,eval₂_mul,eval₂_X] at h ⊢
      linear_combination z * h
end GraphTest
end
end

section
noncomputable section
namespace GraphTest
open OMA.S_wp_hodge_conjecture SupportDimension SupportLiftBase Set Filter Polynomial
open scoped Topology
variable {d n : ℕ} {X : Set (HSpace n)}

abbrev T (d : ℕ) := E d × ℂ
abbrev L (d : ℕ) := T d →ₗ[ℂ] ℂ
def Sym (g : T d → ℂ) := ∃ p : Poly d, ∀ y, F p y.1 y.2 = g y

theorem Sym.const (a : ℂ) : Sym (d := d) (fun _ => a) :=
  ⟨C (MvPolynomial.C a),by simp [F]⟩

theorem Sym.add {g h : T d → ℂ} (u : Sym g) (v : Sym h) : Sym (fun y => g y + h y) := by
  obtain ⟨p,hp⟩ := u
  obtain ⟨q,hq⟩ := v
  refine ⟨p+q,fun y => ?_⟩
  dsimp only
  rw [← hp,← hq]
  exact eval₂_add _ _

theorem Sym.mul {g h : T d → ℂ} (u : Sym g) (v : Sym h) : Sym (fun y => g y * h y) := by
  obtain ⟨p,hp⟩ := u
  obtain ⟨q,hq⟩ := v
  refine ⟨p*q,fun y => ?_⟩
  dsimp only
  rw [← hp,← hq]
  exact eval₂_mul _ _

lemma expansion (f : E n →ₗ[ℂ] ℂ) (u : E n) :
    ∑ i, f (Pi.single i 1) * u i = f u := by
  have h : (∑ i, u i • (Pi.single i (1 : ℂ) : E n)) = u := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg f h

lemma linear (f : L d) : Sym f := by
  let l := f.comp (LinearMap.inl ℂ (E d) ℂ)
  refine ⟨C (∑ i, MvPolynomial.C (l (Pi.single i 1)) * MvPolynomial.X i)
    + Polynomial.X * C (MvPolynomial.C (f (0,1))),?_⟩
  rintro ⟨x,z⟩
  unfold F
  rw [eval₂_add,eval₂_C,eval₂_mul,eval₂_X,eval₂_C]
  simp only [map_sum,map_mul,
    MvPolynomial.eval_C,MvPolynomial.eval_X,expansion]
  change f (x,0) + z * f (0,1) = _
  rw [← smul_eq_mul,← map_smul,← map_add]
  simp

lemma sym_eval {ι : Type} {g : T d → ι → ℂ} (h : ∀ i, Sym fun y => g y i)
    (p : MvPolynomial ι ℂ) : Sym (fun y => MvPolynomial.eval (g y) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact Sym.const c
  | add P Q i j => simp only [map_add]; exact i.add j
  | mul_X P k i => simp only [map_mul,MvPolynomial.eval_X]; exact i.mul (h k)

variable (R : E (n+1) →ₗ[ℂ] T d) (e : L d)

def cut (y : T d) (j : L d) : E (n+1) →ₗ[ℂ] ℂ :=
  e y • (j.comp R) - j y • (e.comp R)

def entries (y : T d) (i : L d × Fin (n+1)) := cut R e y i.1 (Pi.single i.2 1)

lemma coeff (i : L d × Fin (n+1)) : Sym fun y => entries R e y i := by
  let u : E (n+1) := Pi.single i.2 1
  have a := (linear e).mul (Sym.const (i.1 (R u)))
  have b := (linear i.1).mul (Sym.const (-(e (R u))))
  simpa [entries,cut,u,sub_eq_add_neg] using a.add b

lemma separate (alg : ProjAlg n X) (avoids : ∀ z ∈ coneOf X, R z ≠ 0)
    {y : T d} (hy : e y ≠ 0) (miss : y ∉ R '' coneOf X) :
    ∃ P : Poly d, F P y.1 y.2 ≠ 0 ∧ ∀ z ∈ coneOf X, F P (R z).1 (R z).2 = 0 := by
  have avoid : ∀ z ∈ coneOf X, ∃ j, (∑ i, entries R e y (j,i) * z i) ≠ 0 := by
    intro z hz
    by_contra! ha
    have test (j : L d) : j (e y • R z - e (R z) • y) = 0 := by
      rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (e (R z))]
      exact (expansion (cut R e y j) z).symm.trans (ha j)
    have eq : e y • R z = e (R z) • y := by
      by_contra ne
      obtain ⟨j,hj⟩ := Module.Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr ne)
      exact zero_ne_one ((test j).symm.trans hj)
    have nz : e (R z) ≠ 0 := fun he => smul_ne_zero hy (avoids _ hz)
      (eq.trans (by rw [he,zero_smul]))
    let c := (e (R z))⁻¹ * e y
    have nc : c ≠ 0 := mul_ne_zero (inv_ne_zero nz) hy
    apply miss
    refine ⟨c • z,⟨smul_ne_zero nc hz.1,by rw [projPt_smul _ nc]; exact hz.2⟩,?_⟩
    rw [map_smul]
    unfold c
    rw [mul_smul,eq,inv_smul_smul₀ nz]
  obtain ⟨p,hp,g⟩ := cone_row_opens alg (L d) (entries R e y) avoid
  obtain ⟨P,hP⟩ := sym_eval (g := entries R e) (coeff R e) p
  refine ⟨P,by rw [hP]; exact ne_of_eq_of_ne hp one_ne_zero,?_⟩
  intro z hz
  rw [hP]
  by_contra ne
  obtain ⟨j,n⟩ := g _ ne z hz
  apply n
  rw [show (∑ i, entries R e (R z) (j,i) * z i) = _ from expansion (cut R e (R z) j) z]
  simp [cut,mul_comm]

end GraphTest
end
end

section
noncomputable section
namespace ProjectCone
open OMA.S_wp_hodge_conjecture SupportDimension Set Filter GraphTest
open scoped Topology
variable {d n : ℕ} {X : Set (HSpace n)} {z : V (n+1)} {a : V d} {g : V d → V (n+1)}

lemma projected (alg : ProjAlg n X)
    (ga : g a = z) (an : AnalyticAt ℂ g a)
    (maps : ∀ᶠ y in 𝓝 a, g y ∈ coneOf X)
    (onto : ∀ U ∈ 𝓝 a, g '' U ∈ 𝓝[coneOf X] z)
    (R : V (n+1) →L[ℂ] V d × ℂ)
    (avoids : ∀ y ∈ coneOf X, R y ≠ 0) (uniq : ∀ y ∈ coneOf X, R y = R z → y = z)
    (left : ∀ u, R (fderiv ℂ g a u) = (u,0)) :
    ∃ f : V d → ℂ, f (R z).1 = (R z).2 ∧ (∀ᶠ x in 𝓝 (R z).1, ContinuousAt f x) ∧
      ∀ᶠ p in 𝓝 (R z), p ∈ R '' coneOf X ↔ p.2 = f p.1 := by
  subst z
  let π := (ContinuousLinearMap.fst ℂ (V d) ℂ).comp R
  let H := π ∘ g
  let I := ContinuousLinearEquiv.refl ℂ (V d)
  have der : HasStrictFDerivAt H (I : V d →L[ℂ] V d) a := by
    have e : π.comp (fderiv ℂ g a) = (I : V d →L[ℂ] V d) :=
      ContinuousLinearMap.ext fun t => congrArg Prod.fst (left t)
    rw [← e]
    exact π.hasStrictFDerivAt.comp a an.hasStrictFDerivAt
  let h := der.localInverse H I a
  have tend : Tendsto h (𝓝 (H a)) (𝓝 a) := der.localInverse_tendsto
  have inv : ∀ᶠ t in 𝓝 (H a), ContinuousAt h t := by
    let e := der.toOpenPartialHomeomorph H
    filter_upwards [e.open_target.mem_nhds der.image_mem_toOpenPartialHomeomorph_target] with t ht
    exact e.continuousAt_symm ht
  let f := fun t => (R (g (h t))).2
  have ha : h (H a) = a := der.localInverse_apply_image
  refine ⟨f,?_,?_,?_⟩
  · change (R (g (h (H a)))).2 = _
    rw [ha]
  · change ∀ᶠ t in 𝓝 (H a), ContinuousAt f t
    filter_upwards [inv,tend.eventually an.eventually_analyticAt] with t ht hg
    exact (R.continuous.continuousAt.comp (hg.continuousAt.comp ht)).snd
  have pre : g '' {u | h (H u) = u} ∈ 𝓝[coneOf X] (g a) :=
    onto _ der.eventually_left_inverse
  have back : ∀ᶠ t in 𝓝 (H a), H (h t) = t ∧ g (h t) ∈ coneOf X :=
    der.eventually_right_inverse.and (tend.eventually maps)
  filter_upwards [proper_at maps.self_of_nhds alg R avoids uniq pre,
      (show Tendsto Prod.fst (𝓝 (R (g a))) (𝓝 (H a)) from continuousAt_fst).eventually back] with p hp hq
  constructor
  · rintro ⟨y,hy,eq⟩
    obtain ⟨u,hu,rfl⟩ := hp y hy eq
    rw [← eq]
    change (R (g u)).2 = (R (g (h (H u)))).2
    rw [show h (H u) = u from hu]
  · exact fun e => ⟨g (h p.1),hq.2,Prod.ext hq.1 e.symm⟩
end ProjectCone
end
end

section
noncomputable section
namespace GraphTest
open Polynomial Filter Set Metric
open scoped Topology
variable {d : ℕ} {x : E d}
lemma uniform_tube {A : Type} [TopologicalSpace A] {x : A} {K : Set ℂ} (hK : IsCompact K) {P : A → ℂ → Prop}
    (h : ∀ z ∈ K, ∀ᶠ w : A × ℂ in 𝓝 (x,z), P w.1 w.2) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ K, P y z := by
  obtain ⟨S,B,oa,_,ax,b,ab⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    hK (isOpen_interior (s := {w : A × ℂ | P w.1 w.2})) (by
      rintro ⟨u,z⟩ ⟨rfl : u = x,hz⟩
      exact mem_interior_iff_mem_nhds.mpr (h z hz))
  filter_upwards [oa.mem_nhds (ax (mem_singleton x))] with y hy
  exact fun z hz => @interior_subset (A × ℂ) _ {w | P w.1 w.2} (y,z) (ab (show (y,z) ∈ S ×ˢ B from ⟨hy,b hz⟩))

lemma stable_root {A : Type} [TopologicalSpace A] {x : A} {b : ℂ}
    {D : A → ℂ → ℂ} (hc : ∀ z, ContinuousAt (fun p : A × ℂ => D p.1 p.2) (x,z))
    (hd : ∀ y, Differentiable ℂ (D y)) (hz : D x b = 0)
    {r : ℝ} (hr : 0 < r) (ne : ∀ z ∈ sphere b r, D x z ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∃ w ∈ closedBall b r, D y w = 0 := by
  have bigger : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere b r, ‖D y b‖ < ‖D y z‖ := by
    apply uniform_tube (isCompact_sphere _ _)
    intro z h
    have l : ContinuousAt (fun p : A × ℂ => D p.1 b) (x,z) :=
      (hc b).comp (x := (x,z)) (g := fun p : A × ℂ => D p.1 p.2) (f := fun p : A × ℂ => (p.1,b)) (continuousAt_fst.prodMk continuousAt_const)
    exact l.norm.eventually_lt (hc z).norm (by
      change ‖D x b‖ < ‖D x z‖
      rw [hz,norm_zero]; exact norm_pos_iff.mpr (ne z h))
  filter_upwards [bigger] with y hb
  by_contra! no
  have di : DifferentiableOn ℂ (fun z => (D y z)⁻¹) (closedBall b r) :=
    (hd y).differentiableOn.inv no
  have dc : DiffContOnCl ℂ (fun z => (D y z)⁻¹) (ball b r) :=
    ⟨di.mono ball_subset_closedBall,di.continuousOn.mono closure_ball_subset_closedBall⟩
  obtain ⟨z,hz',h⟩ := Complex.exists_mem_frontier_isMaxOn_norm (isBounded_ball (x := b) (r := r))
    ⟨b,mem_ball_self hr⟩ dc
  have low := h (show b ∈ closure (ball b r) from subset_closure (mem_ball_self hr))
  have high := hb z (frontier_ball_subset_sphere hz')
  exact (not_le.mpr (one_div_lt_one_div_of_lt
    (norm_pos_iff.mpr (no b (mem_closedBall_self hr.le))) high))
    (by simpa [Function.comp_def,one_div] using low)

set_option maxHeartbeats 800000 in
theorem simple {f : E d → ℂ} {P : Poly d} (hc : ContinuousAt f x)
    (hp : ∀ᶠ p in 𝓝 (x,f x), F P p.1 p.2 = 0 ↔ p.2 = f p.1)
    (fr : ∃ᶠ y in 𝓝 x, F (derivative P) y (f y) ≠ 0) :
    F (derivative P) x (f x) ≠ 0 := by
  intro h
  obtain ⟨_,D,cd,dd,diag,diff⟩ := division P
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨r,hr,rv⟩ := nhds_basis_closedBall.mem_iff.mp hV
  let G := fun y => D y (f y)
  have cv : ∀ z, ContinuousAt (fun p : E d × ℂ => G p.1 p.2) (x,z) := by
    intro z
    exact cd.continuousAt.comp (f := fun p : E d × ℂ => (p.1,f p.1,p.2)) (continuousAt_fst.prodMk
      ((hc.comp (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd))
  have iff (y) (hy : y ∈ U) (z) (hz : z ∈ V) : F P y z = 0 ↔ z = f y :=
    sub (show (y,z) ∈ U ×ˢ V from ⟨hy,hz⟩)
  have zero : ∀ y ∈ U, f y ∈ V → ∀ z ∈ V, G y z = 0 → z = f y := by
    intro y hy hv z hz e
    apply (iff y hy z hz).mp
    have := diff y (f y) z
    rw [(iff y hy _ hv).mpr rfl,sub_zero,show D y (f y) z = 0 from e,zero_mul] at this
    exact this
  have ne : ∀ z ∈ sphere (f x) r, G x z ≠ 0 := by
    intro z hz he
    have eq := zero x (mem_of_mem_nhds hU) (mem_of_mem_nhds hV) z
      (rv (sphere_subset_closedBall hz)) he
    rw [mem_sphere,eq,dist_self] at hz
    exact hr.ne hz
  have ev := stable_root (D := G) cv (fun y => dd y (f y)) ((diag _ _).trans h) hr ne
  apply fr
  filter_upwards [hU,hc.eventually hV,ev] with y hy fy hit
  obtain ⟨z,hz,e⟩ := hit
  rw [zero y hy fy z (rv hz) e] at e
  exact fun hn => hn ((diag y (f y)).symm.trans e)
end GraphTest
end
end

section
noncomputable section
namespace GraphTest
open Polynomial
variable {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

theorem principal {P : Polynomial R} (prim : P.IsPrimitive)
    (I : Ideal (Polynomial R)) (hp : P ∈ I)
    (min : ∀ Q ∈ I, Q ≠ 0 → P.natDegree ≤ Q.natDegree) :
    ∀ Q ∈ I, P ∣ Q := by
  have hn := prim.ne_zero
  have lc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have cop : IsRelPrime P (C P.leadingCoeff) := by
    intro z hz hc
    have le := natDegree_le_of_dvd hc (C_ne_zero.mpr lc)
    rw [natDegree_C] at le
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero le)
    rw [eq] at hz ⊢
    exact (isPrimitive_iff_isUnit_of_C_dvd.mp prim _ hz).map C
  intro Q
  induction Q using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h Q ih =>
    intro hQ
    by_cases hq : Q = 0
    · rw [hq]; exact dvd_zero _
    have le := min Q hQ hq
    let a := C P.leadingCoeff * Q
    let b := C Q.leadingCoeff * P * X^(Q.natDegree - P.natDegree)
    have lq := leadingCoeff_ne_zero.mpr hq
    have ha : a ≠ 0 := mul_ne_zero (C_ne_zero.mpr lc) hq
    have hb : b ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr lq) hn) (pow_ne_zero _ X_ne_zero)
    have da : a.natDegree = Q.natDegree := natDegree_C_mul lc
    have db : b.natDegree = Q.natDegree := by
      unfold b
      rw [natDegree_mul_X_pow _ (mul_ne_zero (C_ne_zero.mpr lq) hn),natDegree_C_mul lq]
      omega
    have drop : (a - b).degree < a.degree := by
      refine degree_sub_lt_left ?_ ha ?_
      · rw [degree_eq_natDegree ha,degree_eq_natDegree hb,da,db]
      · simp [a,b,mul_comm]
    have ib : b ∈ I := Ideal.mul_mem_right _ _ (I.mul_mem_left _ hp)
    have dvd : P ∣ a - b := by
      by_cases hz : a - b = 0
      · rw [hz]; exact dvd_zero _
      exact ih (a-b) (show (a-b).natDegree < Q.natDegree from
        (natDegree_lt_natDegree hz drop).trans_eq da)
        (I.sub_mem (I.mul_mem_left _ hQ) ib)
    have d : P ∣ b := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact cop.dvd_of_dvd_mul_left ((dvd_sub_left d).mp dvd)
end GraphTest
end
end

section
noncomputable section
namespace GraphTest
open Polynomial Filter Set Metric
open scoped Topology
variable {d : ℕ} {x : E d} {f : E d → ℂ}

lemma rigid (p : MvPolynomial (Fin d) ℂ) (h : ∀ᶠ y in 𝓝 x, MvPolynomial.eval y p = 0) :
    p = 0 := by
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  let g := fun t : ℂ => x + t • (y - x)
  have der : Differentiable ℂ fun t => MvPolynomial.eval (g t) p := by
    clear h
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.eval_C]; exact differentiable_const _
    | add P Q i j => simp only [map_add]; exact i.add j
    | mul_X P k i =>
      simp only [map_mul,MvPolynomial.eval_X]
      exact i.mul (by unfold g; simp only [Pi.add_apply,Pi.smul_apply]; fun_prop)
  have cg : Continuous g := by unfold g; fun_prop
  have tend : Tendsto g (𝓝 0) (𝓝 x) := by simpa [g] using cg.tendsto 0
  have eq : (fun t => MvPolynomial.eval (g t) p) = (fun _ => (0 : ℂ)) :=
    AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun t _ => der.analyticAt t)
      analyticOnNhd_const (z₀ := 0) (tend.eventually h)
  simpa [g] using congrFun eq 1

def germ (x : E d) (f : E d → ℂ) : Ideal (Poly d) where
  carrier := {P | ∀ᶠ y in 𝓝 x, F P y (f y) = 0}
  zero_mem' := by change ∀ᶠ y in 𝓝 x, F 0 y (f y) = 0; simp [F]
  add_mem' := by
    intro P Q hp hq
    filter_upwards [hp,hq] with y a b
    exact (eval₂_add _ _).trans (by unfold F at a b; rw [a,b,zero_add])
  smul_mem' := by
    intro P Q hq
    filter_upwards [hq] with y a
    exact (eval₂_mul _ _).trans (by unfold F at a; rw [a,mul_zero])

local instance ngcd : NormalizedGCDMonoid (MvPolynomial (Fin d) ℂ) := Nonempty.some inferInstance

set_option maxHeartbeats 800000 in
lemma primitive_mem (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    {P : Poly d} (hp : P ∈ germ x f) (nz : P ≠ 0) :
    P.primPart ∈ germ x f := by
  have hn := content_eq_zero_iff.not.mpr nz
  change ∀ᶠ y in 𝓝 x, F P y (f y) = 0 at hp
  change ∀ᶠ y in 𝓝 x, F P.primPart y (f y) = 0
  filter_upwards [hf,eventually_eventually_nhds.mpr hp] with y cy hy
  by_contra ne
  have c : ContinuousAt (fun t => F P.primPart t (f t)) y :=
    (division P.primPart).1.continuousAt.comp (f := fun z => (z,f z)) (continuousAt_id.prodMk cy)
  apply hn
  apply rigid (x := y)
  filter_upwards [hy,c.eventually_ne ne] with z a b
  unfold F at a b
  rw [P.eq_C_content_mul_primPart,eval₂_mul,eval₂_C] at a
  exact (mul_eq_zero.mp a).resolve_right b

set_option maxHeartbeats 800000 in
lemma choose_equation (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (exists_rel : ∃ P ∈ germ x f, P ≠ 0) :
    ∃ P ∈ germ x f, (∀ Q ∈ germ x f, P ∣ Q) ∧
      ∃ᶠ y in 𝓝 x, F (derivative P) y (f y) ≠ 0 := by
  classical
  let pred := fun n => ∃ P ∈ germ x f, P ≠ 0 ∧ P.natDegree = n
  have e : ∃ n, pred n := by
    obtain ⟨P,hp,ne⟩ := exists_rel
    exact ⟨_,P,hp,ne,rfl⟩
  obtain ⟨p,hp,ne,deg⟩ := Nat.find_spec e
  let P := p.primPart
  have smallest : ∀ Q ∈ germ x f, Q ≠ 0 → P.natDegree ≤ Q.natDegree := by
    intro Q hQ nQ
    rw [show P.natDegree = Nat.find e from p.natDegree_primPart.trans deg]
    exact Nat.find_min' e ⟨Q,hQ,nQ,rfl⟩
  have h : P ∈ germ x f := primitive_mem hf hp ne
  refine ⟨P,h,principal p.isPrimitive_primPart _ h smallest,?_⟩
  have pos : P.natDegree ≠ 0 := by
    intro z
    have eq := eq_C_of_natDegree_eq_zero z
    change ∀ᶠ y in 𝓝 x, F P y (f y) = 0 at h
    rw [eq] at h
    simp only [F,eval₂_C] at h
    exact p.primPart_ne_zero (eq.trans (by rw [rigid _ h,map_zero]))
  intro bad
  have hm : derivative P ∈ germ x f := by
    change ∀ᶠ y in 𝓝 x, F (derivative P) y (f y) = 0
    simpa only [not_not] using bad
  exact (natDegree_derivative_lt pos).not_ge
    (smallest _ hm (derivative_eq_zero.not.mpr pos))
end GraphTest
end
noncomputable section
namespace GraphTest
open Polynomial Filter Set Metric
open scoped Topology
variable {d : ℕ} {x : E d} {f : E d → ℂ}

theorem regular_graph (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (eqns : Set (Poly d))
    (hg : ∀ᶠ p in 𝓝 (x,f x), (∀ Q ∈ eqns, F Q p.1 p.2 = 0) ↔ p.2 = f p.1) :
    ∃ P : Poly d, (∀ Q ∈ eqns, P ∣ Q) ∧
      (∀ᶠ p in 𝓝 (x,f x), F P p.1 p.2 = 0 ↔ p.2 = f p.1) ∧
      F (derivative P) x (f x) ≠ 0 := by
  have cf := hf.self_of_nhds
  have mem : ∀ Q ∈ eqns, Q ∈ germ x f := by
    intro Q hQ
    change ∀ᶠ y in 𝓝 x, F Q y (f y) = 0
    filter_upwards [(continuousAt_id.prodMk cf).eventually hg] with y h
    exact h.mpr rfl Q hQ
  have rel : ∃ P ∈ germ x f, P ≠ 0 := by
    by_contra! no
    have ev : ∀ᶠ z in 𝓝[≠] f x, z = f x := by
      filter_upwards [((show ContinuousAt (fun _ : ℂ => x) (f x) from continuousAt_const).prodMk continuousAt_id).eventually
        hg |>.filter_mono nhdsWithin_le_nhds] with z h
      apply h.mp
      intro Q hQ
      rw [no Q (mem Q hQ)]
      simp [F]
    obtain ⟨z,e,n⟩ := (ev.and self_mem_nhdsWithin).exists
    exact n e
  obtain ⟨P,hP,dvd,fr⟩ := choose_equation hf rel
  have ha : ∀ Q ∈ eqns, P ∣ Q := fun Q hQ => dvd Q (mem Q hQ)
  have iff : ∀ᶠ p in 𝓝 (x,f x), F P p.1 p.2 = 0 ↔ p.2 = f p.1 := by
    change ∀ᶠ y in 𝓝 x, F P y (f y) = 0 at hP
    filter_upwards [hg,continuousAt_fst.eventually hP] with p h e
    constructor
    · intro z
      apply h.mp
      intro Q hQ
      obtain ⟨b,rfl⟩ := ha Q hQ
      unfold F at z ⊢
      rw [eval₂_mul,z,zero_mul]
    · intro a
      rw [a]
      exact e
  exact ⟨P,ha,iff,simple cf iff fr⟩
end GraphTest
end
end

section
noncomputable section
namespace ProjectCone
open OMA.S_wp_hodge_conjecture SupportDimension Set Filter GraphTest
open scoped Topology
variable {d n : ℕ} {X : Set (HSpace n)} {z : V (n+1)} {a : V d} {g : V d → V (n+1)}

lemma equation (alg : ProjAlg n X) (hz : z ∈ coneOf X)
    (ga : g a = z) (an : AnalyticAt ℂ g a)
    (maps : ∀ᶠ y in 𝓝 a, g y ∈ coneOf X)
    (onto : ∀ U ∈ 𝓝 a, g '' U ∈ 𝓝[coneOf X] z)
    (R : V (n+1) →L[ℂ] V d × ℂ)
    (avoids : ∀ y ∈ coneOf X, R y ≠ 0) (uniq : ∀ y ∈ coneOf X, R y = R z → y = z)
    (left : ∀ u, R (fderiv ℂ g a u) = (u,0)) :
    ∃ P : Poly d, (∀ᶠ y in 𝓝[coneOf X] z, F P (R y).1 (R y).2 = 0) ∧
        F (Polynomial.derivative P) (R z).1 (R z).2 ≠ 0 := by
  obtain ⟨f,hf,cf,proj⟩ := projected alg ga an maps onto R avoids uniq left
  let S := {P : Poly d | ∀ y ∈ coneOf X, F P (R y).1 (R y).2 = 0}
  obtain ⟨e,he⟩ := Module.Projective.exists_dual_eq_one ℂ (avoids z hz)
  have gen : ∀ᶠ p in 𝓝 ((R z).1,f (R z).1),
      (∀ Q ∈ S, F Q p.1 p.2 = 0) ↔ p.2 = f p.1 := by
    rw [hf]
    have c : ContinuousAt e (R z) := e.continuous_of_finiteDimensional.continuousAt
    filter_upwards [proj,c.eventually_ne (ne_of_eq_of_ne he one_ne_zero)] with p h ne
    rw [← h]
    constructor
    · intro test
      by_contra no
      obtain ⟨Q,nq,q⟩ := separate R.toLinearMap e alg avoids ne no
      exact nq (test Q q)
    · rintro ⟨y,hy,rfl⟩ P hP
      exact hP y hy
  obtain ⟨P,_,zero,nz⟩ := regular_graph cf S gen
  rw [hf] at nz zero
  refine ⟨P,?_,nz⟩
  filter_upwards [self_mem_nhdsWithin,
    R.continuous.continuousWithinAt.eventually (zero.and proj)] with y hy h
  exact h.1.mpr (h.2.mp ⟨y,hy,rfl⟩)
end ProjectCone
end
end

section
noncomputable section
namespace GraphTest
open Polynomial
variable {n d : ℕ}

def realized (f : E n → ℂ) := ∃ p : MvPolynomial (Fin n) ℂ, ∀ y, MvPolynomial.eval y p = f y

lemma realized.linear (f : E n →ₗ[ℂ] ℂ) : realized f := by
  refine ⟨∑ i, MvPolynomial.C (f (Pi.single i 1)) * MvPolynomial.X i,fun y => ?_⟩
  simp only [map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,expansion]

lemma realized.add {f g : E n → ℂ} (a : realized f) (b : realized g) :
    realized (fun y => f y + g y) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p+q,fun y => by rw [map_add,hp,hq]⟩

lemma realized.mul {f g : E n → ℂ} (a : realized f) (b : realized g) :
    realized (fun y => f y * g y) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p*q,fun y => by rw [map_mul,hp,hq]⟩

lemma pull (R : E n →ₗ[ℂ] T d) (P : Poly d) :
    realized fun y => F P (R y).1 (R y).2 := by
  induction P using Polynomial.induction_on with
  | C p =>
    simp only [F,eval₂_C]
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨MvPolynomial.C c,fun _ => by simp⟩
    | add p q i j => simp only [map_add]; exact i.add j
    | mul_X p k i =>
      simp only [map_mul,MvPolynomial.eval_X]
      exact i.mul (realized.linear ((LinearMap.proj k).comp ((LinearMap.fst ℂ _ _).comp R)))
  | add P Q i j =>
    simp only [F,eval₂_add]
    exact i.add j
  | monomial k p i =>
    rw [pow_succ,← mul_assoc]
    have e (y : E n) : F (C p * X ^ k * X) (R y).1 (R y).2 =
        F (C p * X ^ k) (R y).1 (R y).2 * (R y).2 := by simp [F]
    simp only [e]
    exact i.mul (realized.linear ((LinearMap.snd ℂ _ _).comp R))

lemma vertical (R : E n →ₗ[ℂ] T d) (P : Poly d) (z w : E n) (hw : R w = (0,1)) :
    lineDeriv ℂ (fun y => F P (R y).1 (R y).2) z w =
      F (derivative P) (R z).1 (R z).2 := by
  let Q := P.map (MvPolynomial.eval (R z).1)
  have e : (fun t : ℂ => F P (R (z+t • w)).1 (R (z+t • w)).2) =
      (fun t => Q.eval ((R z).2 + t)) := by
    ext t
    simp [Q,F,map_add,map_smul,hw,Polynomial.eval_map]
  have a : HasDerivAt (fun t : ℂ => (R z).2 + t) 1 0 := (hasDerivAt_id' _).const_add _
  have b := (Q.hasDerivAt _).comp (h := fun t : ℂ => (R z).2 + t) 0 a
  change deriv (fun t : ℂ => F P (R (z+t • w)).1 (R (z+t • w)).2) 0 = _
  rw [e]
  simpa [Function.comp_def,Q,F,derivative_map,eval_map] using b.deriv
end GraphTest
end
end

section
noncomputable section
-- Credit: @William7743, analytic continuation on projective charts and decomposition on lines.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400606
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
namespace ProjectCone
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter MvPolynomial
open scoped Topology
variable {d n : ℕ} {X : Set (HSpace n)} {z : HChartSpace (n+1)}
def line (z : HChartSpace (n+1)) (p : MvPolynomial (Fin (n+1)) ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (p.totalDegree+1),
    Polynomial.monomial i (eval z (homogeneousComponent i p))

lemma line_eval (z : HChartSpace (n+1)) (p : MvPolynomial (Fin (n+1)) ℂ) (c : ℂ) :
    (line z p).eval c = eval (c • z) p := by
  rw [line,Polynomial.eval_finsetSum]
  refine Eq.trans ?_ (congrArg (eval (c • z)) (sum_homogeneousComponent p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_monomial,Facts.eval_smul (homogeneousComponent_isHomogeneous _ _),mul_comm]

lemma line_coeff (z : HChartSpace (n+1)) (p : MvPolynomial (Fin (n+1)) ℂ) (i : ℕ) :
    (line z p).coeff i = eval z (homogeneousComponent i p) := by
  rw [line,Polynomial.finsetSum_coeff]
  by_cases h : i < p.totalDegree+1
  · simp [Polynomial.coeff_monomial,h]
  have lt : p.totalDegree < i := by omega
  simp [Polynomial.coeff_monomial,h,homogeneousComponent_eq_zero i p lt]

lemma vanish_line {c : ℂ} {v : HChartSpace (n+1)} {p : MvPolynomial (Fin (n+1)) ℂ}
    (zero : (fun t : ℂ => eval (t • v) p) =ᶠ[𝓝 c] 0) (a : ℂ) : eval (a • v) p = 0 := by
  have der : DifferentiableOn ℂ (fun t : ℂ => t • v) univ :=
    (show Differentiable ℂ (fun t : ℂ => t • v) by fun_prop).differentiableOn
  exact line_identity (f := fun t : ℂ => eval (t • v) p) isOpen_univ convex_univ
    (differentiable_eval der p) (mem_univ c) zero (mem_univ a)

lemma of_vanishing (p : MvPolynomial (Fin (n+1)) ℂ)
    (all : ∀ y ∈ coneOf X, eval y p = 0) : p ∈ FrameSyz.ideal X := by
  suffices h : (∑ i ∈ Finset.range (p.totalDegree+1), homogeneousComponent i p) ∈ FrameSyz.ideal X by
    rwa [sum_homogeneousComponent p] at h
  apply Ideal.sum_mem
  intro i _
  apply Ideal.subset_span
  refine ⟨⟨i,homogeneousComponent_isHomogeneous _ _⟩,fun y hy => ?_⟩
  have h : line y p = 0 := by
    apply mul_right_cancel₀ (Polynomial.X_ne_zero (R := ℂ))
    apply Polynomial.funext
    intro c
    rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero]
    by_cases ne : c = 0
    · rw [ne,mul_zero,mul_zero]
    rw [line_eval,all _ ⟨smul_ne_zero ne hy.1,by rw [projPt_smul _ ne]; exact hy.2⟩]
  rw [← line_coeff,h,Polynomial.coeff_zero]
set_option maxHeartbeats 1800000 in
theorem local_ideal (sm : SmoothProj n d X) (hz : z ∈ coneOf X)
    (p : MvPolynomial (Fin (n+1)) ℂ) (loc : ∀ᶠ y in 𝓝[coneOf X] z, eval y p = 0) :
    p ∈ FrameSyz.ideal X := by
  have all : ∀ y ∈ coneOf X, eval y p = 0 := by
    apply lift_propagate sm p
    obtain ⟨U,V,g,h,hg,ov,vx,ran,hc,ret,_⟩ := sm.2.2 _ hz.2
    obtain ⟨u,hu,eu⟩ : ∃ u ∈ U, projPt (g u) = projPt z := by
      change projPt z ∈ (fun t => projPt (g t)) '' U
      rw [ran]
      exact ⟨hz.2,vx⟩
    obtain ⟨c,nc,e⟩ := Facts.exists_smul_of_projPt_eq hz.1 (hg.2.2 _ hu).1 eu.symm
    have cg : ContinuousAt (fun v : ℂ × HChartSpace d => v.1 • g v.2) (c,u) :=
      continuousAt_fst.smul ((hg.2.1.continuousOn.continuousAt (hg.1.mem_nhds hu)).comp
        (x := (c,u)) (f := Prod.snd) continuousAt_snd)
    have tend : Tendsto (fun v : ℂ × HChartSpace d => v.1 • g v.2)
        (𝓝 (c,u)) (𝓝[coneOf X] z) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by rw [e]; exact cg,?_⟩
      filter_upwards [continuousAt_snd.eventually (hg.1.eventually_mem hu),
        continuousAt_fst.eventually_ne nc] with v hv nv
      exact ⟨smul_ne_zero nv (hg.2.2 _ hv).1,by rw [projPt_smul _ nv]; exact (hg.2.2 _ hv).2⟩
    have near : {v : ℂ × HChartSpace d | eval (v.1 • g v.2) p = 0} ∈ 𝓝 (c,u) := tend.eventually loc
    obtain ⟨A,ha,B,hb,sub⟩ := mem_nhds_prod_iff.mp near
    obtain ⟨W,ws,ow,uw⟩ := mem_nhds_iff.mp (inter_mem hb (hg.1.mem_nhds hu))
    obtain ⟨D,op,im⟩ := relative_open_image ov ran hc ret ow (fun _ h => (ws h).2)
    have q : projPt z ∈ X ∩ D := by rw [← im]; exact ⟨_,uw,eu⟩
    refine ⟨D,op,⟨_,q⟩,?_⟩
    rintro y hy w nw ew
    rw [← im] at hy
    obtain ⟨v,hv,rfl⟩ := hy
    obtain ⟨a,_,rfl⟩ := Facts.exists_smul_of_projPt_eq nw (hg.2.2 _ (ws hv).2).1 ew
    have zero : (fun t : ℂ => eval (t • g v) p) =ᶠ[𝓝 c] 0 :=
      eventually_of_mem ha fun t ht => @sub (t,v) ⟨ht,(ws hv).1⟩
    exact vanish_line (v := g v) (p := p) zero a
  exact of_vanishing p all
end ProjectCone
end
end

section
noncomputable section
namespace ProjectCone
open OMA.S_wp_hodge_conjecture SupportDimension Set Filter GraphTest MvPolynomial
open scoped Topology
variable {d n : ℕ} {X : Set (HSpace n)} {z : HChartSpace (n+1)}

lemma deval (p : MvPolynomial (Fin (n+1)) ℂ) (y : HChartSpace (n+1)) :
    DifferentiableAt ℂ (fun x => eval x p) y :=
  (differentiable_eval (g := id) (U := univ) differentiableOn_id p).differentiableAt
    (univ_mem)

set_option maxHeartbeats 800000 in
theorem transverse (h : SmoothProj n d X) (hz : z ∈ coneOf X) :
    ∃ D : HChartSpace (d+1) →L[ℂ] HChartSpace (n+1), Function.Injective D ∧
      (∀ p ∈ FrameSyz.ideal X, ∀ t, fderiv ℂ (fun y => MvPolynomial.eval y p) z (D t) = 0) ∧
      ∀ w, (∀ t, D t ≠ w) → ∃ p ∈ FrameSyz.ideal X,
        fderiv ℂ (fun y => MvPolynomial.eval y p) z w ≠ 0 := by
  obtain ⟨g,a,e,an,inj,maps,onto⟩ := HolDisk.cone_chart h hz
  refine ⟨_,inj,?_,?_⟩
  · intro p hp t
    have der := (deval p (g a)).hasFDerivAt.comp a an.differentiableAt.hasFDerivAt
    have constant : HasFDerivAt ((fun y => eval y p) ∘ g)
        (0 : HChartSpace (d+1) →L[ℂ] ℂ) a := by
      refine (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) a).congr_of_eventuallyEq ?_
      filter_upwards [maps] with y hy
      exact FrameSyz.van hy hp
    have eq := der.unique constant
    rw [e] at eq
    exact DFunLike.congr_fun eq t
  intro w nw
  obtain ⟨R,avoid,uniq,left,vert⟩ := ProjectCone.choose h z w _ inj nw
  obtain ⟨P,loc,ne⟩ := equation h.1 hz e an maps onto R avoid uniq left
  obtain ⟨p,hp⟩ := pull R.toLinearMap P
  have localzero : ∀ᶠ y in 𝓝[coneOf X] z, eval y p = 0 := by
    filter_upwards [loc] with y hy
    exact (hp y).trans hy
  refine ⟨p,local_ideal h hz p localzero,?_⟩
  rw [← (deval p z).lineDeriv_eq_fderiv]
  have eq : (fun y => eval y p) = fun y => F P (R y).1 (R y).2 := funext hp
  rw [eq]
  exact ne_of_eq_of_ne (vertical R.toLinearMap P z w vert) ne
end ProjectCone
end
end

section
noncomputable section
namespace ProjectCone
open OMA.S_wp_hodge_conjecture SupportDimension Set Filter MeasureTheory Module
open scoped Topology
variable {d n m : ℕ} {Z : Set (HSpace m)} {f : C(HSpace m,HSpace n)}

lemma typical_image (sm : SmoothProj m d Z) (proj : DiskThin.Projections Z f) (z : V (n+1)) :
    ∀ᵐ M : Mat n (d+1) ∂Measure.addHaar, ∀ y ∈ coneOf (f '' Z), y ≠ z → app M (y-z) ≠ 0 := by
  classical
  obtain ⟨S,s⟩ := proj
  obtain ⟨_, _, hCharts⟩ := sm
  choose U W g h hu hw hxV himg hrest using fun x : Z => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable W hw
  let tail := fun v : V (d+1) => fun i : Fin d => v i.succ
  have dt : Differentiable ℂ tail := by unfold tail; fun_prop
  let G := fun x (l : Fin (n+1) → Fin (m+1)) (v : V (d+1)) => v 0 • (g x (tail v) ∘ l) - z
  have ev (x : T) (l : Fin (n+1) → Fin (m+1)) : ∀ᵐ M : Mat n (d+1) ∂Measure.addHaar,
      ∀ v ∈ tail ⁻¹' U x, G x l v ≠ 0 → app M (G x l v) ≠ 0 := by
    apply typical ((hu x).1.preimage dt.continuous)
    have dd : DifferentiableOn ℂ (fun u => g x u ∘ l) (U x) := by
      intro u h
      apply DifferentiableAt.differentiableWithinAt
      exact differentiableAt_pi.mpr fun i =>
        (differentiableAt_apply _ _).comp _ ((hu x).2.1.differentiableAt ((hu x).1.mem_nhds h))
    exact ((((differentiable_apply 0).differentiableOn).smul (dd.comp dt.differentiableOn
      (mapsTo_preimage _ _))).sub_const z).restrictScalars ℝ
  letI : Countable T := hT.to_subtype
  filter_upwards [ae_all_iff.mpr (fun x => ae_all_iff.mpr (ev x))] with M hm y hy ny
  obtain ⟨b,hb,be⟩ := hy.2
  have hall : b ∈ ⋃ x, W x := mem_iUnion.mpr ⟨⟨_,hb⟩,hxV ⟨_,hb⟩⟩
  rw [← hcov] at hall
  obtain ⟨x,hx,mem⟩ := mem_iUnion₂.mp hall
  obtain ⟨u,huu,he⟩ : ∃ u ∈ U x, projPt (g x u) = b := by
    have hz' : b ∈ Z ∩ W x := ⟨hb,mem⟩
    rw [← himg x] at hz'
    exact hz'
  obtain ⟨⟨l,hl,nl⟩,eq0⟩ := s _ ((hu x).2.2 _ huu).1 ((hu x).2.2 _ huu).2
  obtain ⟨c,_,e⟩ := Facts.exists_smul_of_projPt_eq hy.1 nl
    ((eq0 l hl nl).trans ((congrArg f he).trans be)).symm
  have t : tail (Fin.cons c u) = u := by ext i; simp [tail]
  have eq : G x l (Fin.cons c u) = y-z := by simp [G,t,← e]
  rw [← eq]
  exact hm ⟨x,hx⟩ l _ (show tail (Fin.cons c u) ∈ U x by rwa [t]) (by rw [eq]; exact sub_ne_zero.mpr ny)

theorem choose_image (sm : SmoothProj m d Z) (proj : DiskThin.Projections Z f) (z w : V (n+1))
    (D : V (d+1) →L[ℂ] V (n+1)) (di : Function.Injective D) (nw : ∀ t, D t ≠ w) :
    ∃ R : V (n+1) →L[ℂ] V (d+1) × ℂ,
      (∀ y ∈ coneOf (f '' Z), R y ≠ 0) ∧ (∀ y ∈ coneOf (f '' Z), R y = R z → y = z) ∧
      (∀ u, R (D u) = (u,0)) ∧ R w = (0,1) := by
  have a := typical_image sm proj 0
  have b := typical_image sm proj z
  have c := typical (g := D) isOpen_univ ((D.restrictScalars ℝ).differentiable).differentiableOn
  have e := typical (g := fun t => D t - w) isOpen_univ
    (((D.restrictScalars ℝ).differentiable).sub_const w).differentiableOn
  obtain ⟨M,ha,hb,hc,he⟩ := (a.and (b.and (c.and e))).exists
  let U : V (d+1) × ℂ →ₗ[ℂ] V (n+1) :=
    D.toLinearMap.coprod (LinearMap.toSpanSingleton ℂ _ w)
  let L := (app M).toLinearMap.comp U
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨t,r⟩ h
    change app M (D t + r • w) = 0 at h
    by_cases hr : r = 0
    · rw [hr,zero_smul,add_zero] at h
      have ht : D t = 0 := Classical.byContradiction fun nt => hc t trivial nt h
      rw [hr,di (ht.trans D.map_zero.symm)]
      rfl
    exfalso
    apply he ((-r⁻¹) • t) trivial (sub_ne_zero.mpr (nw _))
    have eq : D (-r⁻¹ • t) - w = (-r⁻¹) • (D t + r • w) := by
      rw [map_smul,smul_add,neg_smul r⁻¹ (r • w),inv_smul_smul₀ hr,sub_eq_add_neg]
    rw [eq,map_smul,h,smul_zero]
  have same : finrank ℂ (V (d+1) × ℂ) = finrank ℂ (V (d+2)) := by
    simp [V,HChartSpace,finrank_prod]
  let iso := LinearEquiv.ofBijective L
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mp inj⟩
  let R := iso.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (app M)
  have back (v) : R (U v) = v := iso.symm_apply_apply v
  refine ⟨R,?_,?_,?_,?_⟩
  · intro y hy eq
    apply ha y hy hy.1
    rw [sub_zero]
    exact iso.symm.injective (eq.trans iso.symm.map_zero.symm)
  · intro y hy eq
    by_contra ne
    exact hb y hy ne (by rw [map_sub,sub_eq_zero]; exact iso.symm.injective eq)
  · intro t
    simpa [U] using back (t,0)
  · simpa [U] using back (0,1)
end ProjectCone
end
end

section
noncomputable section
namespace ProjectCone
open OMA.S_wp_hodge_conjecture SupportLiftBase SupportDimension Set Filter MvPolynomial
open scoped Topology
variable {d n m : ℕ} {Z : Set (HSpace m)} {f : C(HSpace m,HSpace n)} {z : HChartSpace (n+1)}
    {S : Set (Fin (n+1) → Fin (m+1))}

def Covers (Z : Set (HSpace m)) (f : C(HSpace m,HSpace n))
    (S : Set (Fin (n+1) → Fin (m+1))) :=
  ∀ y : HChartSpace (m+1), y ≠ 0 → projPt y ∈ Z →
      (∃ l ∈ S, y ∘ l ≠ 0) ∧ ∀ l ∈ S, y ∘ l ≠ 0 → projPt (y ∘ l) = f (projPt y)

lemma above (s : Covers Z f S) (alg : ProjAlg m Z) (hz : z ∈ coneOf (f '' Z)) :
    ∃ y ∈ coneOf Z, ∃ l ∈ S, y ∘ l = z := by
  obtain ⟨x,hx,he⟩ := hz.2
  obtain ⟨A,_,q⟩ := alg
  obtain ⟨u,nu,rfl,_⟩ := (q x).mp hx
  obtain ⟨⟨l,hl,nl⟩,e⟩ := s _ nu hx
  obtain ⟨c,nc,eq⟩ := Facts.exists_smul_of_projPt_eq hz.1 nl ((e _ hl nl).trans he).symm
  exact ⟨c • u,⟨smul_ne_zero nc nu,by rw [projPt_smul _ nc]; exact hx⟩,l,hl,eq.symm⟩

set_option maxHeartbeats 1400000 in
lemma sel_near (s : Covers Z f S) {u : HChartSpace (m+1)} (hu : u ∈ coneOf Z)
    {l : Fin (n+1) → Fin (m+1)} (hl : l ∈ S) (e : u ∘ l = z)
    (hz : z ∈ coneOf (f '' Z)) (p : MvPolynomial (Fin (n+1)) ℂ)
    (loc : ∀ᶠ y in 𝓝[coneOf (f '' Z)] z, eval y p = 0) :
    ∀ᶠ y in 𝓝[coneOf Z] u, ∀ j ∈ S, y ∘ j ≠ 0 → eval (y ∘ j) p = 0 := by
  have cont : Continuous (fun y : HChartSpace (m+1) => y ∘ l) :=
    continuous_pi fun i => continuous_apply (l i)
  have nu : u ∘ l ≠ 0 := e.symm ▸ hz.1
  have cn : Continuous (fun v : ℂ × HChartSpace (m+1) => v.1 • (v.2 ∘ l)) :=
    continuous_fst.smul (cont.comp continuous_snd)
  obtain ⟨U,hU,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp loc
  have near : {v : ℂ × HChartSpace (m+1) | v.1 • (v.2 ∘ l) ∈ U} ∈ 𝓝 ((1:ℂ),u) :=
    cn.continuousAt.preimage_mem_nhds (by simp only [one_smul,e]; exact hU)
  obtain ⟨A,ha,B,hb,sub'⟩ := mem_nhds_prod_iff.mp near
  filter_upwards [mem_nhdsWithin_of_mem_nhds hb,eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (cont.continuousAt.eventually_ne nu)] with y by' hy ny j hj nj
  have t := (s _ hy.1 hy.2).2
  obtain ⟨c,_,ec⟩ := Facts.exists_smul_of_projPt_eq nj ny ((t _ hj nj).trans (t _ hl ny).symm)
  have zero : (fun a : ℂ => eval (a • (y ∘ l)) p) =ᶠ[𝓝 1] 0 := by
    filter_upwards [ha,eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with a aA na
    apply sub
    exact ⟨@sub' (a,y) ⟨aA,by'⟩,smul_ne_zero na ny,by
      rw [projPt_smul _ na]; exact ⟨_,hy.2,(t _ hl ny).symm⟩⟩
  rw [ec]
  exact vanish_line (v := y ∘ l) (p := p) zero c

lemma image_ideal (sm : SmoothProj m d Z) (proj : DiskThin.Projections Z f)
    (hz : z ∈ coneOf (f '' Z)) (p : MvPolynomial (Fin (n+1)) ℂ)
    (loc : ∀ᶠ y in 𝓝[coneOf (f '' Z)] z, eval y p = 0) : p ∈ FrameSyz.ideal (f '' Z) := by
  obtain ⟨S,s⟩ := proj
  obtain ⟨u,hu,l,hl,e⟩ := above (f := f) (S := S) s sm.1 hz
  have near := sel_near (f := f) (S := S) s hu hl e hz p loc
  apply of_vanishing
  intro v hv
  obtain ⟨y,hy,j,hj,eq⟩ := above (f := f) (S := S) s sm.1 hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv.1
  have g : X (j i) * rename j p ∈ FrameSyz.ideal Z := by
    apply local_ideal sm hu
    filter_upwards [near] with x hx
    rw [map_mul,eval_X,eval_rename]
    by_cases n : x ∘ j = 0
    · exact mul_eq_zero_of_left (congrFun n i) _
    exact mul_eq_zero_of_right _ (hx j hj n)
  have a : eval y (X (j i) * rename j p) = 0 := FrameSyz.van hy g
  rw [map_mul,eval_X,eval_rename,eq] at a
  exact (mul_eq_zero.mp a).resolve_left (by rw [← eq] at hi; exact hi)
end ProjectCone
end
end

section
noncomputable section
namespace ProjectCone
open OMA.S_wp_hodge_conjecture SupportDimension Set Filter GraphTest MvPolynomial
open scoped Topology
variable {d n m : ℕ} {Z : Set (HSpace m)} {f : C(HSpace m,HSpace n)} {z : HChartSpace (n+1)}

set_option maxHeartbeats 1000000 in
theorem image_transverse (proj : DiskThin.Projections Z f) (h : SmoothProj m d Z)
    (hz : z ∈ coneOf (f '' Z))
    {g : HChartSpace (d+1) → HChartSpace (n+1)} {a : HChartSpace (d+1)}
    (e : g a = z) (an : AnalyticAt ℂ g a)
    (inj : Function.Injective (fderiv ℂ g a)) (maps : ∀ᶠ y in 𝓝 a, g y ∈ coneOf (f '' Z))
    (onto : ∀ U ∈ 𝓝 a, g '' U ∈ 𝓝[coneOf (f '' Z)] z) :
    ∃ D : HChartSpace (d+1) →L[ℂ] HChartSpace (n+1), Function.Injective D ∧
      (∀ p ∈ FrameSyz.ideal (f '' Z), ∀ t, fderiv ℂ (fun y => MvPolynomial.eval y p) z (D t) = 0) ∧
      ∀ w, (∀ t, D t ≠ w) → ∃ p ∈ FrameSyz.ideal (f '' Z),
        fderiv ℂ (fun y => MvPolynomial.eval y p) z w ≠ 0 := by
  refine ⟨_,inj,?_,?_⟩
  · intro p hp t
    have der := (deval p (g a)).hasFDerivAt.comp a an.differentiableAt.hasFDerivAt
    have constant : HasFDerivAt ((fun y => eval y p) ∘ g)
        (0 : HChartSpace (d+1) →L[ℂ] ℂ) a := by
      refine (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) a).congr_of_eventuallyEq ?_
      filter_upwards [maps] with y hy
      exact FrameSyz.van hy hp
    have eq := der.unique constant
    rw [e] at eq
    exact DFunLike.congr_fun eq t
  intro w nw
  obtain ⟨R,avoid,uniq,left,vert⟩ := ProjectCone.choose_image h proj z w _ inj nw
  obtain ⟨P,loc,ne⟩ := equation (HolDisk.image_alg proj h.1) hz e an maps onto R avoid uniq left
  obtain ⟨p,hp⟩ := pull R.toLinearMap P
  have localzero : ∀ᶠ y in 𝓝[coneOf (f '' Z)] z, eval y p = 0 := by
    filter_upwards [loc] with y hy
    exact (hp y).trans hy
  refine ⟨p,image_ideal h proj hz p localzero,?_⟩
  rw [← (deval p z).lineDeriv_eq_fderiv]
  have eq : (fun y => eval y p) = fun y => F P (R y).1 (R y).2 := funext hp
  rw [eq]
  exact ne_of_eq_of_ne (vertical R.toLinearMap P z w vert) ne
end ProjectCone
end
end

section
noncomputable section
namespace RouteEight.Duality
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap
variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

lemma Gone.inside {α : Cochain p E} (h : Gone X K α) (s : K ⊆ X) : Gone K K α := by
  intro x hx
  obtain ⟨U,o,n,t⟩ := silent_nbhd (h hx)
  exact Silent.at_pt (fun _ h => t _ (h.mono (inter_subset_inter_left _ s))) o n

/-- Compact-support Alexander injectivity. For a cocycle nonzero on a cycle
in K, its dual cap is nontrivial modulo chains carried outside K.
K need not have any manifold structure. -/
lemma Track.inject_relative [Zero E] (m : Track X N) (atlas : Atlas X N)
    (ck : IsCompact K) (s : K ⊆ X) (e : j+(p+1)=N)
    {α : Cochain (p+1) E} (h : Cocycle X α)
    (f : Van X K (cap j e α (m.T 0))) {a : Chain (p+1) E} (ha : On K a) (za : IsCycle a) :
    α a = 0 := by
  obtain ⟨w,hw,u⟩ := f
  obtain ⟨c,v,ic,wc⟩ := m.accumulate (by omega) α hw 0
  have r (n : ℕ) : On Kᶜ (boundary j (c n) - m.A j e α n) := by
    induction n with
    | zero =>
      rw [v]
      simpa only [zero_sub,neg_sub,Track.A] using (On.zero Kᶜ).sub u
    | succ n ih =>
      have g := m.A_move e α n
      have t : m.B j (by omega) (cob α) n = 0 := by
        rw [Track.B,cap_kill _ (X:=X) (α:=cob α) h (m.W_in n),smul_zero]
      rw [t,add_zero,← wc n,map_sub] at g
      rwa [show boundary j (c (n+1)) - m.A j e α (n+1) =
        boundary j (c n) - m.A j e α n from by linear_combination (norm:=abel) g]
  have d : Datum m K (show j+1+p=N by omega) α c :=
    ⟨h.silent _,ic,wc,Eventually.of_forall r⟩
  obtain ⟨β,u,_⟩ := m.dual atlas ck s _ _ _ d
  obtain ⟨n,hn⟩ := (pointwise_zero (u.inside s) ha).exists
  obtain ⟨_,zc,v⟩ := iterate_representative n a ha za
  rw [(h.mono s).equal v]
  rw [LinearMap.sub_apply,cob,LinearMap.comp_apply,show boundary p _ = 0 from zc,map_zero,
    zero_sub,neg_eq_zero] at hn
  exact hn
end RouteEight.Duality
end
end

section
noncomputable section
namespace LinkCap
open OMA.S_wp_hodge_conjecture LocalCap SmallCap RouteEight.Duality
variable {E : Type} [MetricSpace E] {X K : Set E} {j p N : ℕ}

def turn (s : Simplex j E) : Simplex j E := (bary E).cut Fin.rev s
def rev (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E := Finsupp.lmapDomain ℚ ℚ turn

lemma rev_atom (s : Simplex j E) : rev j (atom s) = atom (turn s) := Finsupp.mapDomain_single

lemma rev_in {a : Chain j E} (ha : On X a) : On X (rev j a) := by
  refine WordPrism.carry (rev j) a (fun s => ∀ t, s t ∈ X) ?_
  intro s hs
  rw [show Finsupp.single s (1:ℚ) = atom s from rfl,rev_atom]
  exact WordPrism.on_single _ _ (fun t => ha s hs (stdSimplex.map Fin.rev t)) _

lemma turn_turn (s : Simplex j E) : turn (turn s) = s := by
  unfold turn
  rw [(bary E).comp,show (Fin.rev ∘ Fin.rev : Fin (j+1) → _) = id by ext; simp]
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_id_apply x)

lemma rev_rev (a : Chain j E) : rev j (rev j a) = a := by
  refine WordPrism.agree ((rev j).comp (rev j)) LinearMap.id a ?_
  intro s _
  change rev j (rev j (atom s)) = atom s
  rw [rev_atom,rev_atom,turn_turn]

lemma turn_face (s : Simplex (j+1) E) (i : Fin (j+2)) :
    turn ((bary E).face s i) = (bary E).face (turn s) i.rev := by
  unfold turn Faces.face
  rw [(bary E).comp,(bary E).comp]
  exact congrArg (fun f => (bary E).cut f s) (funext fun t => Fin.succAbove_rev_right i t)

lemma rev_boundary (a : Chain (j+1) E) :
    rev j (boundary j a) = (-1:ℚ)^(j+1) • boundary j (rev (j+1) a) := by
  refine WordPrism.agree ((rev j).comp ((bary E).bd j))
    ((-1:ℚ)^(j+1) • (((bary E).bd j).comp (rev (j+1)))) a ?_
  intro s _
  change rev j ((bary E).bd j (atom s)) = (-1:ℚ)^(j+1) • (bary E).bd j (rev (j+1) (atom s))
  rw [rev_atom,(bary E).bd_atom,(bary E).bd_atom,map_sum,Finset.smul_sum]
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  rw [map_smul,rev_atom,turn_face,smul_smul]
  change _ = ((-1:ℚ)^(j+1) * (-1)^i.rev.val) • atom ((bary E).face (turn s) i.rev)
  rw [←pow_add,show j+1+i.rev.val = i.val + 2*i.rev.val by
      have := Fin.rev_add_cast i; omega,pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

lemma rev_cycle {a : Chain j E} (za : IsCycle a) : IsCycle (rev j a) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at za
    change boundary j _ = 0
    have e := rev_boundary a
    rw [za,map_zero,eq_comm,smul_eq_zero] at e
    exact e.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

lemma rev_van {a : Chain j E} (va : Van X K a) : Van X K (rev j a) := by
  obtain ⟨b,hb,off⟩ := va
  refine ⟨_,(rev_in hb).scale ((-1:ℚ)^(j+1)),?_⟩
  rw [map_smul,←rev_boundary,←map_sub]
  exact rev_in off

lemma rev_closed {α : Cochain p E} (h : Cocycle X α) : Cocycle X (α.comp (rev p)) := by
  intro b hb
  rw [LinearMap.comp_apply,rev_boundary,map_smul,h _ (rev_in hb),smul_zero]

lemma front_turn (e : N = j+p) (s : Simplex N E) :
    (bary E).front e (turn s) = turn ((bary E).back (show N = p+j by omega) s) := by
  unfold turn Faces.front Faces.back
  rw [(bary E).comp,(bary E).comp]
  apply congrArg (fun f => (bary E).cut f s)
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,firstMap,lastMap,Fin.val_rev]
  omega

lemma back_turn (e : N = j+p) (s : Simplex N E) :
    (bary E).back e (turn s) = turn ((bary E).front (show N = p+j by omega) s) := by
  unfold turn Faces.front Faces.back
  rw [(bary E).comp,(bary E).comp]
  apply congrArg (fun f => (bary E).cut f s)
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,firstMap,lastMap,Fin.val_rev]
  omega

lemma rev_cap (e : N = j+p) (α : Cochain p E) (w : Chain N E) :
    rev j (backCap e α (rev N w)) = RouteEight.Duality.hit p j e.symm (α.comp (rev p)) w := by
  refine WordPrism.agree ((rev j).comp ((backCap e α).comp (rev N)))
    (RouteEight.Duality.hit p j e.symm (α.comp (rev p))) w ?_
  intro s _
  change rev j (backCap e α (rev N (atom s))) = _
  rw [rev_atom,backCap,atom,Finsupp.linearCombination_single,one_smul,
    map_smul,rev_atom,front_turn,back_turn,turn_turn,hit_one,LinearMap.comp_apply]
  rw [show RouteEight.Duality.first p j e.symm s =
    (bary E).front (show N = p+j by omega) s from rfl]
  rw [show Finsupp.single ((bary E).front (show N = p+j by omega) s) 1 =
    atom ((bary E).front (show N = p+j by omega) s) from rfl,rev_atom]
  rfl

theorem nonzero_restriction [Zero E] (m : Track X N) (atlas : Atlas X N)
    (ck : IsCompact K) (s : K ⊆ X) (e : N=j+(p+1))
    {α : Cochain (p+1) E} (h : Cocycle X α)
    {a : Chain (p+1) E} (ha : On K a) (za : IsCycle a) (nα : α a ≠ 0) :
    ¬ Van X K (backCap e α (rev N (m.T 0))) := by
  intro bad
  have v := rev_van bad
  rw [rev_cap] at v
  have u := m.inject_relative atlas ck s e.symm (rev_closed h)
    (v.scale (sign (p+1))) (rev_in ha) (rev_cycle za)
  rw [LinearMap.comp_apply,rev_rev] at u
  exact nα u

end LinkCap
end
end

section
noncomputable section
namespace LinkCap
open OMA.S_wp_hodge_conjecture LocalCap SmallCap RouteEight.Duality Set HodgeMove DiskMV
variable {E : Type} [MetricSpace E] {X K : Set E} {j p N : ℕ}

def incl (S : Set E) : C(S,E) := ⟨Subtype.val,continuous_subtype_val⟩

lemma on_lift {c : Chain j E} (h : On X c) :
    ∃ u : Chain j X, act j (incl X) u = c := by
  classical
  let g := fun s : Simplex j E =>
    if z : ∀ t, s t ∈ X then atom (⟨fun t => (⟨s t,z t⟩ : X), s.continuous.subtype_mk _⟩ : Simplex j X)
    else 0
  let f := Finsupp.linearCombination ℚ g
  refine ⟨f c,WordPrism.agree ((act j (incl X)).comp f) LinearMap.id c ?_⟩
  intro s hs
  rw [LinearMap.comp_apply,LinearMap.id_apply]
  unfold f
  rw [Finsupp.linearCombination_single,one_smul]
  dsimp only [g]
  rw [dif_pos (h s hs),atom,act_one]
  rfl

lemma off_lift {z : Chain (j+1) E} (hz : Rel X K z) :
    ∃ τ : Chain j ↥(X ∩ Kᶜ), boundary j z = act j (incl (X ∩ Kᶜ)) τ := by
  obtain ⟨τ,hτ⟩ := on_lift (hz.inside.bd.both hz.bd)
  exact ⟨τ,hτ.symm⟩

lemma to_rel {z : Chain (j+1) E} (hz : Rel X K z)
    {v : Chain (j+1) E} (hv : On X v) (nv : ¬ Van X K v) (l : Line X K z v) :
    ∃ a : ℚ, a ≠ 0 ∧ ∃ b u, On X b ∧
      v = a • z + boundary (j+1) b + act (j+1) (incl (X ∩ Kᶜ)) u := by
  obtain ⟨a,w,hw,e⟩ := l
  have ne : a ≠ 0 := by
    rintro rfl
    rw [zero_smul,sub_zero] at e
    exact nv ⟨_,hw,e⟩
  obtain ⟨u,hu⟩ := on_lift (((hv.sub (hz.inside.scale a)).sub hw.bd).both e)
  exact ⟨a,ne,w,u,hw,by rw [hu]; abel⟩

variable {F : Type} [TopologicalSpace F] {G R : Set F} {f g : C(E,F)}
    {H : C(unitInterval × ↥(X ∩ Kᶜ),F)}

lemma clutch_live (hf : MapsTo f X G) (hg : MapsTo g X G)
    (e₀ : H.curry 0 = f.comp (incl (X ∩ Kᶜ))) (e₁ : H.curry 1 = g.comp (incl (X ∩ Kᶜ)))
    (hH : ∀ t u, H (t,u) ∈ G)
    {z : Chain (j+1) E} {τ : Chain j ↥(X ∩ Kᶜ)} (r : On X z)
    (hz : boundary j z = act j (incl (X ∩ Kᶜ)) τ)
    (hn : clutch f g H z τ ∉ vanish (j+1) G R) : ¬ Van X K z := by
  rintro ⟨b,hb,h⟩
  obtain ⟨u,hu⟩ := on_lift ((r.sub hb.bd).both h)
  have zero : (0 : Chain (j+1) E) =
      (-1:ℚ) • z + boundary (j+1) b + act (j+1) (incl (X ∩ Kᶜ)) u := by
    rw [hu,neg_one_smul]; abel
  have zv : IsCycle (0 : Chain (j+1) E) := map_zero (boundary j)
  have eq := clutch_compare (ι:=incl (X ∩ Kᶜ)) Subtype.val_injective hf hg e₀ e₁ hH hz zv hb zero R
  rw [map_zero,map_zero,sub_zero,neg_one_smul,sub_neg_eq_add,zero_add] at eq
  exact hn eq
end LinkCap
end
end

section
noncomputable section
namespace LinkCap
open OMA.S_wp_hodge_conjecture LocalCap Set HodgeMove DiskMV GradedImage PosForm
open RouteEight.Duality
variable {n d k h j N : ℕ} {X K O : Set (HSpace n)}

def matrixDisk (d k h : ℕ) (X K O : Set (HSpace n)) : Prop :=
  ∃ (p p' s s' q t r D : ℕ)
    (P : Presentation n p s) (Q : Presentation n p' s') (ι : Slots n s q) (κ : Slots n s' q)
    (f : Pol n p p') (g : Pol n p' p)
    (he : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = incl (X ∩ Kᶜ) u)
    (S : PosForm.Param n t q)
    (z : Chain (h+1) (HSpace n)) (τ : Chain h ↥(X ∩ Kᶜ)),
      (∀ a, P.a a ≤ D+1) ∧ (∀ a, Q.a a ≤ D+1) ∧
      (∀ a b, ι a ≠ κ b) ∧ Graded P Q f ∧ Graded Q P g ∧
      (∀ z, z ≠ 0 → projPt z ∈ X → (A P.A z).rank = r) ∧
      (∀ z, z ≠ 0 → projPt z ∈ X → (A Q.A z).rank = r) ∧
      (∀ z, z ≠ 0 → projPt z ∈ X ∩ Kᶜ → ExactAt P Q f g z) ∧
      0 < t ∧ r + k = d + t ∧ Function.Injective S.flip ∧
      On (X ∩ O) z ∧ boundary h z = act h (incl (X ∩ Kᶜ)) τ ∧
      clutch (classify (inflate P ι (D+1))) (classify (inflate Q κ (D+1)))
        (clutchPath P Q ι κ f g (incl (X ∩ Kᶜ)) (D+1) he) z τ ∉
        vanish (h+1) (space n q r) (space n q r ∩ regular S)

def supportedDisk (d k h : ℕ) (X K : Set (HSpace n)) : Prop :=
  ∃ V O, IsOpen V ∧ Vᶜ ⊆ K ∧ TrivAt X Vᶜ h ∧ IsPreconnected (K ∩ V) ∧
    DiskMV.Regular X K V h ∧ IsOpen O ∧ (K ∩ V ∩ O).Nonempty ∧
    Patch X K O h ∧ matrixDisk d k h X K O

set_option maxHeartbeats 1200000 in
theorem supportedDisk.hit (hx : ProjAlg n X) (ck : IsCompact K)
    (m : supportedDisk d k h X K) {v : Chain (h+1) (HSpace n)}
    (hv : On X v) (zv : IsCycle v) (nv : ¬ Van X K v) : LinkCap.hit d k X v := by
  obtain ⟨V,O,o,s,clear,pc,reg,op,meet,patch,p,p',a,b,q,t,r,D,
    P,Q,ι,κ,f,g,he,S,z,τ,hD,hD',sep,hf,hg,hp,hq,exactOff,ht,hr,hs,hz,ez,ne⟩ := m
  let e := incl (X ∩ Kᶜ)
  have ex (u) (y) (hy : y ≠ 0) (eq : projPt y = e u) : ExactAt P Q f g y :=
    exactOff y hy (eq.symm ▸ u.property)
  have good := clutchPath_space P Q ι κ f g e (r:=r) he hD hD' sep hf hg
    (fun u y hy eq => ⟨ex u y hy eq,hp y hy (eq.symm ▸ u.property.1),
      hq y hy (eq.symm ▸ u.property.1)⟩)
  have top : ¬ Van X K z := clutch_live
    ((constantRank_of_presentation P ι hD hp).maps hx)
    ((constantRank_of_presentation Q κ hD' hq).maps hx)
    (clutchPath_start P Q ι κ f g e (D+1) he) (clutchPath_end P Q ι κ f g e (D+1) he)
    good (hz.mono inter_subset_left) ez ne
  have rz : Rel (X ∩ O) K z := by
    refine ⟨hz,?_⟩
    rw [ez]
    exact act_in e (fun u _ => u.property.2) _ (On.univ _)
  have l := reg.span ck.isClosed pc o clear op meet patch rz
    (fun h => top (h.mono inter_subset_left)) (Rel.cycle hv zv K) s
  obtain ⟨u,hu,w,c,hw,rel⟩ := to_rel ⟨hz.mono inter_subset_left,rz.bd⟩ hv nv l
  exact hit_of_graded P Q ι κ f g e he hD hD' sep hf hg hx hp hq Subtype.val_injective
    (fun u => u.property.1) ex ht hr hs ez zv hu hw rel ne

theorem detect_of_disk (hx : SmoothProj n (d+2) X) (ck : IsCompact K) (s : K ⊆ X)
    {p i : ℕ} {x : Chain p (HSpace n)} (cx : On K x) (zx : IsCycle x) (eq : N = 2*(d+2))
    (e : N = i+p) (ip : i = h+1) (pp : 0 < p) (m : TrivAt X K h ∨ supportedDisk d k h X K) :
    Detect d k X x e := by
  subst i
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pp.ne'
  intro α ha nα
  obtain ⟨w,hw⟩ := has_top hx (by omega) eq
  obtain ⟨a,t,rfl⟩ := track_for hx (by omega) eq hw.on hw.cyc hw.live
  have nw := nonzero_restriction t a ck s e ha cx zx nα
  have iw := rev_in hw.on
  have zw := rev_cycle hw.cyc
  have i : On X (backCap e α _) := backIn e α _ iw
  have z := backCycle e α ha _ iw zw
  rcases m with clear | u
  · exact (nw (clear _ (Rel.cycle i z K))).elim
  exact ⟨_,iw,zw,u.hit hx.1 ck i z nw⟩

def Geometry : Prop :=
  ∀ n d X, SmoothProj n (d+2) X → ∀ (k : ℕ) (_low : 2*(k+1) ≤ d),
  ∀ m e Z, e ≤ k+1 → SmoothProj m e Z →
  ∀ F : C(HSpace m,HSpace n), MapsTo F Z X →
  (∃ S : Set (Fin (n+1) → Fin (m+1)),
    ∀ z : HChartSpace (m+1), z ≠ 0 → projPt z ∈ Z →
      (∃ l ∈ S, z ∘ l ≠ 0) ∧ ∀ l ∈ S, z ∘ l ≠ 0 → projPt (z ∘ l) = F (projPt z)) →
  TrivAt X (F '' Z) (2*(d-k)+1) ∨ supportedDisk d k (2*(d-k)+1) X (F '' Z)

set_option maxHeartbeats 1200000 in
theorem suffices_geometry (h : Geometry) : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  apply suffices_hit
  intro n d X hx k low m e Z he hz F hF coord j h' N E D u hu su zu
  have ck := (projective_compact hz.1).image F.continuous
  have s : F '' Z ⊆ X := hF.image_subset
  have i : On (F '' Z) (act j F u) := act_in _ (mapsTo_image F Z) _ hu
  have z := act_cycle F u zu
  have g := h n d X hx k low m e Z he hz F hF coord
  have dim : h' = 2*(d-k)+1+1 := by dsimp [h']; omega
  exact detect_of_disk (p:=j) (i:=h') hx ck s i z rfl (by dsimp [N,h',j]; omega) dim
    (by dsimp [j]; omega) g

end LinkCap
end
end

section
noncomputable section
namespace LinkCap
open OMA.S_wp_hodge_conjecture LocalCap Set HodgeMove DiskMV GradedImage PosForm
open RouteEight.Duality DiskThin

def MaxGeometry : Prop :=
  ∀ n d X, SmoothProj n (d+2) X → ∀ (k : ℕ) (_low : 2*(k+1) ≤ d),
  ∀ m Z, SmoothProj m (k+1) Z →
  ∀ F : C(HSpace m,HSpace n), MapsTo F Z X →
  Projections Z F → ¬ Thin coord (2*(k+1)) (F '' Z) →
  supportedDisk d k (2*(d-k)+1) X (F '' Z)

theorem MaxGeometry.geometry (g : MaxGeometry) : Geometry := by
  intro n d X hx k low m e Z he hz F hf p
  have ck := (projective_compact hz.1).image F.continuous
  have s : F '' Z ⊆ X := hf.image_subset
  by_cases h : Thin coord (2*(k+1)) (F '' Z)
  · exact Or.inl (h.triv (fun i => (coord_diff i).continuous) coord_sep
      (complex_atlas hx) ck s (by omega))
  have eq : e = k+1 := by
    by_contra! ne
    exact h (thin_dim ((image_dim p hz).trans_lt (by exact_mod_cast (show 2*e < 2*(k+1) by omega))))
  subst e
  exact Or.inr (g n d X hx k low m Z hz F hf p h)
end LinkCap
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology RouteEight.Nets
variable {n m k d j : ℕ} {Z : Set (HSpace m)} {X : Set (HSpace n)} {F : C(HSpace m,HSpace n)}

lemma outside_flat (p : DiskThin.Projections Z F) (s : SmoothProj m (k+1) Z)
    (h : SmoothProj n d X) (l : MapsTo F Z X) (dim : 2*(k+1)+j+1=2*d) :
    (flatOpen X (F '' Z) (k+1) j)ᶜ ⊆ bad Z (k+1) F := by
  intro y hy
  have ym : y ∈ F '' Z := by
    by_contra b
    exact hy (Or.inl b)
  by_contra out
  apply hy
  apply (flat_iff l.image_subset ym).mpr
  obtain ⟨x,hx,rfl⟩ := ym
  have a : x ∈ Good Z (k+1) F := by
    by_contra b
    exact out (Or.inl ⟨x,⟨hx,b⟩,rfl⟩)
  obtain ⟨w,r,t,i⟩ := a
  have e (z) (hz : z ∈ Z) (eq : F z = F x) : Inside Z F z x := by
    by_contra b
    exact out (Or.inr ⟨(z,x),⟨hz,⟨w,r,t,i⟩,eq,b⟩,eq⟩)
  have q := strong_chart p r (projective_compact s.1) (w.ft t) i
    (by rw [w.left _ t]; exact e)
  obtain ⟨v,b,g⟩ := regular_cover h _ (l hx)
  have c : (F ∘ w.down) (w.up x) = F x := congrArg F (w.left _ t)
  exact c ▸ strong_flat l.image_subset q b (by rw [c]; exact g) dim

set_option maxHeartbeats 1200000 in
theorem top_one (p : DiskThin.Projections Z F) (s : SmoothProj m (k+1) Z)
    (h : SmoothProj n (d+1) X) (l : MapsTo F Z X) (dim : 2*(k+1)+j+1=2*(d+1))
    (nt : ¬ DiskThin.Thin DiskThin.coord (2*(k+1)) (F '' Z)) :
    TopOne X (F '' Z) j := by
  let V := flatOpen X (F '' Z) (k+1) j
  have g := some_good p s nt
  have i := l.image_subset
  have ck := (projective_compact s.1).image F.continuous
  have o : IsOpen V := flat_open ck.isClosed
  have t : Thin (2*k) Vᶜ := (bad_thin p s g).mono (outside_flat p s h l dim)
  have y : Vᶜ ⊆ F '' Z := by
    intro z hz
    by_contra b
    exact hz (Or.inl b)
  have clear : TrivAt X Vᶜ j :=
    DiskThin.triv_dim (m:=2*(k+1)) (complex_atlas h) (ck.of_isClosed_subset o.isClosed_compl y)
      (y.trans i) (by omega) (t.dim.trans_lt (by exact_mod_cast (show 2*k < 2*(k+1) by omega)))
  have c : IsPreconnected (F '' Z ∩ V) := by simpa using connected_image p s g t
  have hit : (F '' Z ∩ V).Nonempty := by
    by_contra b
    have sub : F '' Z ⊆ Vᶜ := fun z hz v => b ⟨z,hz,v⟩
    exact nt (DiskThin.thin_dim ((t.mono sub).dim.trans_lt
      (by exact_mod_cast (show 2*k < 2*(k+1) by omega))))
  obtain ⟨x,hx⟩ := hit
  have r : DiskMV.Regular X (F '' Z) V j := flat_regular i
  obtain ⟨A,a,_,xA,b⟩ := r x hx univ isOpen_univ trivial
  obtain ⟨u,hu,_,nu⟩ := b.point x ⟨hx.1,xA⟩ univ isOpen_univ trivial
  have line := fun {v} (hv : Rel X (F '' Z) v) =>
    r.span ck.isClosed c o clear a ⟨x,hx,xA⟩ b hu nu hv y
  intro v hv nv w hw
  obtain ⟨α,αv⟩ := line hv
  obtain ⟨β,βw⟩ := line hw
  have ha : α ≠ 0 := by
    intro eq
    rw [eq,zero_smul,sub_zero] at αv
    exact nv αv
  refine ⟨β/α,?_⟩
  have q := βw.add (αv.scale (-(β/α)))
  rw [neg_smul,smul_sub,smul_smul,div_mul_cancel₀ _ ha] at q
  rw [show w-β • u + -((β/α) • v-β • u) = w-(β/α) • v by abel] at q
  exact q
end HolDisk
end
end

section
noncomputable section
namespace HolDisk
open OMA.S_wp_hodge_conjecture LocalCap Set Module Filter Topology SupportDimension
variable {n d m k : ℕ} {X : Set (HSpace n)} {Z : Set (HSpace m)} {F : C(HSpace m,HSpace n)}

set_option maxHeartbeats 1600000 in
theorem strong_cone {f : HChartSpace d → HChartSpace (n+1)} {u : HChartSpace d}
    {B : HChartSpace d → HSpace n} (str : Strong X B u)
    (d' : AnalyticAt ℂ f u) (nz : f u ≠ 0) (e : B =ᶠ[𝓝 u] projPt ∘ f) :
    ∃ z ∈ coneOf X,
    ∃ (g : HChartSpace (d+1) → HChartSpace (n+1)) (a : HChartSpace (d+1)), g a = z ∧ AnalyticAt ℂ g a ∧
      Function.Injective (fderiv ℂ g a) ∧ (∀ᶠ y in 𝓝 a, g y ∈ coneOf X) ∧
      ∀ U ∈ 𝓝 a, g '' U ∈ 𝓝[coneOf X] z := by
  let z := f u
  have v : B u = projPt z := e.self_of_nhds
  have hz : z ∈ coneOf X := ⟨nz,by rw [← v]; exact str.2.2.1.self_of_nhds⟩
  refine ⟨z,hz,?_⟩
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by by_contra! l; exact hz.1 (funext l)
  obtain ⟨r,b,l⟩ := retract str.1 str.2.1
  rw [v] at b
  have j : f u i ≠ 0 := hi
  have da := analyticAt_pi_iff.mp d' i
  have norm : AnalyticAt ℂ (normalized i ∘ f) u := (da.inv j).smul d'
  have size : finrank ℂ (HChartSpace (d+1)) = finrank ℂ (ℂ × HChartSpace d) := by
    simp [HChartSpace,Module.finrank_prod,Nat.add_comm]
  obtain ⟨E⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr size
  let a := E.symm (z i,u)
  let g := fun y => (E y).1 • normalized i (f (E y).2)
  let R := fun y : HChartSpace (n+1) => E.symm (y i, r (projPt y))
  have ea : E a = (z i,u) := E.apply_symm_apply _
  have eq : g a = z := by
    have q : projPt (f u) = projPt z := rfl
    simp only [g,ea]; rw [← normalized_eq hi q.symm,normalized,smul_inv_smul₀ hi]
  have d1 : AnalyticAt ℂ (fun y => (E y).1) a :=
    (ContinuousLinearMap.fst ℂ ℂ (HChartSpace d)).analyticAt _ |>.comp (E.analyticAt _)
  have d2 : AnalyticAt ℂ (fun y => (E y).2) a :=
    (ContinuousLinearMap.snd ℂ ℂ (HChartSpace d)).analyticAt _ |>.comp (E.analyticAt _)
  have n' : AnalyticAt ℂ (normalized i ∘ f) (E a).2 := by rw [ea]; exact norm
  have ag : AnalyticAt ℂ g a := d1.smul (n'.comp (f:=fun y => (E y).2) d2)
  have dr : DifferentiableAt ℝ R z := by
    have p := differentiableAt_pi.mp (differentiableAt_id (𝕜:=ℝ) (x:=z)) i
    exact (E.symm.differentiableAt.restrictScalars ℝ).comp z
      (p.prodMk (b.differentiableAt.comp z (proj_diff hz.1)))
  have tend : Tendsto (fun y => (E y).2) (𝓝 a) (𝓝 u) := by
    simpa only [ea] using d2.continuousAt.tendsto
  have near : ∀ᶠ y in 𝓝 a, g y ∈ coneOf X ∧ R (g y) = y := by
    filter_upwards [d1.continuousAt.eventually_ne (by rw [ea]; exact hi : (E a).1 ≠ 0),
      tend.eventually (str.2.2.1.and e), tend.eventually l,
      tend.eventually (da.continuousAt.eventually_ne j)] with y ny ty ly jy
    have q : projPt (g y) = B (E y).2 := by
      rw [ty.2]
      unfold g
      rw [SupportLiftBase.projPt_smul _ ny,normalized_proj jy]
      rfl
    refine ⟨⟨smul_ne_zero ny (normalize_nonzero jy),by rw [q]; exact ty.1⟩,?_⟩
    have u' : g y i = (E y).1 := by
      simp [g,normalized,jy]
    have r' : r (B (E y).2) = (E y).2 := ly
    rw [show R (g y) = E.symm (g y i,r (projPt (g y))) from rfl,q,r',u']
    exact E.symm_apply_apply _
  have ri : R z = a := by rw [← eq]; exact near.self_of_nhds.2
  refine ⟨g,a,eq,ag,inject_left (r:=R) ag.differentiableAt
    (by rw [eq]; exact dr) (near.mono (fun _ h => h.2.symm)),near.mono (fun _ h => h.1),?_⟩
  intro U o
  have pt : Tendsto projPt (𝓝[coneOf X] z) (𝓝[X] (projPt z)) := tendsto_nhdsWithin_iff.mpr
    ⟨(proj_diff hz.1).continuousAt.continuousWithinAt, (eventually_mem_nhdsWithin).mono fun _ a => a.2⟩
  have cover : B '' {t | r (B t) = t ∧ B t = projPt (f t)} ∈ 𝓝[X] (projPt z) := by
    rw [← v]
    apply str.2.2.2
    filter_upwards [l,e] with t ht he
    exact ⟨ht,he⟩
  have mem : U ∈ 𝓝 (R z) := by rwa [ri]
  filter_upwards [pt.eventually cover,
    mem_nhdsWithin_of_mem_nhds (dr.continuousAt.preimage_mem_nhds mem),
    mem_nhdsWithin_of_mem_nhds ((continuous_apply i).continuousAt.eventually_ne hi)]
    with y hy hU ny
  refine ⟨R y,hU,?_⟩
  obtain ⟨t,⟨rt,ft⟩,bt⟩ := hy
  have ry : r (projPt y) = t := (congrArg r bt.symm).trans rt
  have l' : projPt y = projPt (f t) := bt.symm.trans ft
  simp only [g,R,E.apply_symm_apply,ry]; rw [← normalized_eq ny l',normalized,smul_inv_smul₀ ny]

theorem image_cone (p : DiskThin.Projections Z F) (s : SmoothProj m (k+1) Z)
    (nt : ¬ DiskThin.Thin DiskThin.coord (2*(k+1)) (F '' Z)) :
    ∃ z ∈ coneOf (F '' Z),
    ∃ (g : HChartSpace (k+2) → HChartSpace (n+1)) (a : HChartSpace (k+2)), g a = z ∧ AnalyticAt ℂ g a ∧
      Function.Injective (fderiv ℂ g a) ∧ (∀ᶠ y in 𝓝 a, g y ∈ coneOf (F '' Z)) ∧
      ∀ U ∈ 𝓝 a, g '' U ∈ 𝓝[coneOf (F '' Z)] z := by
  have hit : ∃ y ∈ F '' Z, y ∉ bad Z (k+1) F := by
    by_contra! sub
    have t := bad_thin p s (some_good p s nt)
    exact nt (DiskThin.thin_dim ((t.mono sub).dim.trans_lt
      (by exact_mod_cast (show 2*k < 2*(k+1) by omega))))
  obtain ⟨y,ym,out⟩ := hit
  obtain ⟨x,hx,rfl⟩ := ym
  have a : x ∈ Good Z (k+1) F := by
    by_contra b
    exact out (Or.inl ⟨x,⟨hx,b⟩,rfl⟩)
  obtain ⟨w,r,t,i⟩ := a
  have e (z) (hz : z ∈ Z) (eq : F z = F x) : Inside Z F z x := by
    by_contra b
    exact out (Or.inr ⟨(z,x),⟨hz,⟨w,r,t,i⟩,eq,b⟩,eq⟩)
  have q := strong_chart p r (projective_compact s.1) (w.ft t) i
    (by rw [w.left _ t]; exact e)
  obtain ⟨f,d',n',eq⟩ := local_rep p r (w.ft t)
  exact strong_cone q d' n' eq
end HolDisk
end
end

section
noncomputable section
namespace FrameSyz
open OMA.S_wp_hodge_conjecture SupportDimension Filter Set Topology Module
variable {n k d m : ℕ} {X : Set (HSpace n)} {z : Pts n}
  {Z : Set (HSpace m)} {F : C(HSpace m,HSpace n)}

theorem regular_all (h : SmoothProj n d X) : LocallyRegular X (d+1) :=
  regular h (fun _ hz => ProjectCone.transverse h hz)

lemma at_chart (hz : z ∈ coneOf X)
    {g : Param k → Pts n} {x : Param k} (e : g x = z) (dg : AnalyticAt ℂ g x)
    (i : Function.Injective (fderiv ℂ g x)) (v : ∀ᶠ y in 𝓝 x, g y ∈ coneOf X)
    (t : ∃ D : Param k →L[ℂ] Pts n,
      Function.Injective D ∧ (∀ p ∈ ideal X, ∀ u, df z p (D u) = 0) ∧
      ∀ w, (∀ u, D u ≠ w) → ∃ p ∈ ideal X, df z p w ≠ 0) :
    Nonempty (Chart z (ideal X) k) := by
  have ev := v.mono (fun _ hy => van hy)
  obtain ⟨D,j,_,s⟩ := t
  have sub (w) (tw : tangent z (ideal X) w) : w ∈ LinearMap.range D.toLinearMap := by
    by_contra b
    obtain ⟨p,hp,u⟩ := s w (fun t h => b ⟨t,h⟩)
    exact u (tw p hp)
  have l : LinearMap.range (fderiv ℂ g x).toLinearMap ≤ LinearMap.range D.toLinearMap := by
    rintro _ ⟨u,rfl⟩
    exact sub _ (tan_comp e dg ev u)
  have eq := Submodule.eq_of_le_of_finrank_eq l
    ((LinearMap.finrank_range_of_inj (f:=(fderiv ℂ g x).toLinearMap) i).trans
      (LinearMap.finrank_range_of_inj (f:=D.toLinearMap) j).symm)
  exact normalize e dg i ev (fun w tw => show w ∈ LinearMap.range (fderiv ℂ g x).toLinearMap by
    rw [eq]; exact sub _ tw)

lemma at_smooth (h : SmoothProj n d X) (hz : z ∈ coneOf X) :
    Nonempty (Chart z (ideal X) (d+1)) := by
  obtain ⟨g,x,e,dg,i,v,_⟩ := HolDisk.cone_chart h hz
  exact at_chart hz e dg i v (ProjectCone.transverse h hz)

lemma at_image (p : DiskThin.Projections Z F) (s : SmoothProj m (k+1) Z)
    (nt : ¬ DiskThin.Thin DiskThin.coord (2*(k+1)) (F '' Z)) :
    ∃ z ∈ coneOf (F '' Z), Nonempty (Chart z (ideal (F '' Z)) (k+2)) := by
  obtain ⟨z,hz,g,a,e,b,u,v,w⟩ := HolDisk.image_cone p s nt
  exact ⟨z,hz,at_chart hz e b u v (ProjectCone.image_transverse p s hz e b u v w)⟩

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Set Filter Topology MvPolynomial OMA.S_wp_hodge_conjecture SupportDimension
open scoped ContDiff
variable {c n : ℕ} {z : Pts n} {J K : Ideal (R n)} {X Y : Set (HSpace n)}
namespace Slice
variable (s : Slice z J K c)

lemma avoid : ∀ᶠ y in 𝓝 0, Van (s.g y) K → y = 0 := by
  let F := fun y i => eval (s.g y) (s.f i)
  have a : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i =>
    (ana _ _).comp s.analytic
  have d : HasFDerivAt F (ContinuousLinearEquiv.refl ℂ (Param c) : Param c →L[ℂ] Param c) 0 := by
    apply hasFDerivAt_pi'.mpr
    intro i
    have e := (dev (s.g 0) (s.f i)).comp 0 s.der
    rw [s.base] at e
    have eq : (df z (s.f i)).comp s.N = (ContinuousLinearMap.proj i : Param c →L[ℂ] ℂ) :=
      ContinuousLinearMap.ext (s.eq i)
    rw [eq] at e
    exact e
  have h := (a.contDiffAt (n:=ω)).hasStrictFDerivAt' d (by simp)
  filter_upwards [h.eventually_left_inverse] with y hy
  intro v
  have e : F y = F 0 := by
    funext i
    have l : F y i = 0 := v (s.mem i)
    rw [l]
    change _ = eval (s.g 0) _
    rw [s.base]
    exact (show eval z (s.f i) = 0 from s.van (s.mem i)).symm
  rw [e] at hy
  exact hy.symm.trans h.eventually_left_inverse.self_of_nhds

variable (u : Slice z (ideal X) (ideal Y) c)
lemma maps_cone (h : ProjAlg n X) (nz : z ≠ 0) :
    ∀ᶠ y in 𝓝 0, u.g y ∈ coneOf X ∧ (y ≠ 0 → projPt (u.g y) ∉ Y) := by
  filter_upwards [u.maps,u.avoid,u.analytic.continuousAt.eventually_ne (by rwa [u.base] : u.g 0 ≠ 0)]
    with y hy hv ne
  refine ⟨⟨ne,?_⟩,fun no t => no (hv (FrameSyz.van (K:=Y) ⟨ne,t⟩))⟩
  by_contra b
  obtain ⟨p,hp,t⟩ := out h ne b
  exact t (hy hp)
end Slice
end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz.Fock
open FrameRank Module Matrix
variable {c : ℕ} {H : ℕ → Type} [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
  [∀ j, FiniteDimensional ℂ (H j)]
variable (P : Fock c H)
variable {I : Type} [Fintype I] [DecidableEq I] {s t : ℤ}
lemma arr_split (A : Side H c s I) (B : Side H c t I) (v w : Cn c) :
    arr P A B (v,w) = arr P A B (v,0) + arr P A B (0,w) := by
  ext i j
  let L := B.dec.comp (P.in_pair (A.enc (Pi.single j 1)))
  have eq := congrFun (map_add L ((v,0) : Pair c) (0,w)) i
  rw [Prod.mk_add_mk,add_zero,zero_add] at eq
  exact eq

theorem package (hc : 0 < c) (r : finrank ℂ (H 1) = 1) :
    ∃ (I : Type) (_ : Fintype I) (D : Bott I c) (E : Side H c 1 I) (O : Side H c (-1) I),
      (∀ x v, O.enc (D.U x *ᵥ v) = P.act x (E.enc v)) ∧
      (∀ x v, E.enc (D.W x *ᵥ v) = P.act x (O.enc v)) ∧
      (∀ v w, D.U (v,w) = D.U (v,0) + D.U (0,w)) ∧
      (∀ v w, D.W (v,w) = D.W (v,0) + D.W (0,w)) := by
  classical
  obtain ⟨e⟩ := balanced hc
  let E := side (Equiv.refl _) (code P r 1) P
  let O := side e (code P r (-1)) P
  have hp : -(1:ℤ) = -1 := rfl
  have hn : -(-1:ℤ) = 1 := by decide
  have mm (b : ℚ) (k : ℕ) :
      (∑ i, (b+E.weight i)^k) - (∑ i, (b+O.weight i)^k) =
      (fwdDiff (1:ℚ))^[c] (fun t => t^k) b := by
    change (∑ i : Index c 1, (b+wt i)^k) - (∑ i, (b+wt (e i))^k) = _
    rw [Equiv.sum_comp e (fun i => (b+wt i)^k)]
    exact moment c b k
  let D : Bott (Index c 1) c := ⟨E.weight,O.weight,arr P E O,arr P O E,
    arr_cont P E O,arr_cont P O E,invol P E O hp,invol P O E hn,
    graded_arr P E O hp,graded_arr P O E hn,mm⟩
  exact ⟨Index c 1,inferInstance,D,E,O,transported P E O hp,transported P O E hn,
    arr_split P E O,arr_split P O E⟩
end FrameSyz.Fock
end
end

section
noncomputable section
namespace FrameSyz
open Matrix Filter Topology Set Module FrameRank OMA.S_wp_hodge_conjecture SupportDimension
open scoped Classical
variable {n d m k c r : ℕ} {X Y : Set (HSpace n)} {L : Complex n} {z : Pts n}

def HasChart (X Y : Set (HSpace n)) (c : ℕ) (T : Type) [Fintype T]
    {p p' s s' : ℕ} (P : GradedImage.Presentation n p s) (Q : GradedImage.Presentation n p' s')
    (f : PosForm.Pol n p p') (g : PosForm.Pol n p' p) :=
  ∃ (I : Type) (_ : Fintype I) (B : Bott I c) (y : Param c → Pts n) (O : Set (Param c)),
    (∀ v w, B.U (v,w) = B.U (v,0) + B.U (0,w)) ∧
    (∀ v w, B.W (v,w) = B.W (v,0) + B.W (0,w)) ∧
    IsOpen O ∧ (0 : Param c) ∈ O ∧ ContinuousOn y O ∧
    (∀ u ∈ O, y u ≠ 0 ∧ projPt (y u) ∈ X ∧ (u ≠ 0 → projPt (y u) ∉ Y)) ∧
    Nonempty (ChartData T B P Q f g y O)

def Geometric (X Y : Set (HSpace n)) (c r : ℕ) : Prop :=
  ∃ (p p' s s' : ℕ) (T : Type) (_ : Fintype T)
    (P : GradedImage.Presentation n p s) (Q : GradedImage.Presentation n p' s')
    (f : PosForm.Pol n p p') (g : PosForm.Pol n p' p),
    r ≤ Fintype.card T ∧
    GradedImage.Graded P Q f ∧ GradedImage.Graded Q P g ∧
    (∀ z, z ≠ 0 → projPt z ∈ X → (PosForm.A P.A z).rank = Fintype.card T) ∧
    (∀ z, z ≠ 0 → projPt z ∈ X → (PosForm.A Q.A z).rank = Fintype.card T) ∧
    (∀ z, z ≠ 0 → projPt z ∈ X ∩ Yᶜ → GradedImage.ExactAt P Q f g z) ∧
    HasChart X Y c T P Q f g

lemma has_chart (hx : SmoothProj n d X) (hz : z ∈ coneOf Y) (hYX : Y ⊆ X)
    (hy : Chart z (ideal Y) k) (codim : k+c=d+1) (pc : 0 < c)
    (density : coneOf X ⊆ closure (coneOf X ∩ (coneOf Y)ᶜ))
    (good : Good X Y L) (cov : Cover (ideal X) (ideal Y) (L.d 0))
    (mono : Fintype.card (L.row 0).I = 1) (long : d+1 ≤ 2*m) :
    HasChart X Y c (evenR L m).I (evenP L m) (oddP L m) (encode (down L m)) (encode (up L m)) := by
  obtain ⟨hx'⟩ := at_smooth hx (z:=z) ⟨hz.1,hYX hz.2⟩
  obtain ⟨s⟩ := normal hx' hy cov.sub codim
  have v : Van z (ideal X) := cov.sub.trans s.van
  obtain ⟨P,b⟩ := action hx' hy codim good.1 cov s
  obtain ⟨I,inst,B,E,O,u,w,t,l⟩ := P.package pc ((harm_base cov s.van).trans mono)
  have sq := square good.1 v
  have h : c ≤ 2*m := by omega
  let a := symbols (m:=m) s sq P b E O u w h
  have stay (y) (v) : a.so v ∈ Domain L m y := (domain _).mpr (Submodule.zero_mem _)
  have near := s.maps_cone hx.1 hz.1
  obtain ⟨M,D,j,k⟩ := basis_at (evenR L m).I (atAN s (lastGrid L m))
    (near.mono fun _ i => terminal_balance good (regular_all hx) long density i.1)
  let p : Packet L m s := ⟨M,D,j,k⟩
  obtain ⟨U,e,o,q⟩ := mem_nhds_iff.mp (near.and (p.good.and s.analytic.eventually_analyticAt))
  exact ⟨I,inst,B,s.g,U,t,l,o,q,fun x hx => (e hx).2.2.continuousAt.continuousWithinAt,
    fun x hx => ⟨(e hx).1.1.1,(e hx).1.1.2,(e hx).1.2⟩,
    ⟨p.chart good.1 a stay U (fun _ h => (e h).2.1)⟩⟩

end FrameSyz
end
end

section
noncomputable section
namespace FrameSyz
open Matrix Set Module FrameRank OMA.S_wp_hodge_conjecture SupportDimension
variable {n d m k c r : ℕ} {X Y : Set (HSpace n)} {L : Complex n} {z : Pts n}

theorem geometric (hx : SmoothProj n d X) (hY : ProjAlg n Y) (hz : z ∈ coneOf Y) (hYX : Y ⊆ X)
    (hy : Chart z (ideal Y) k) (codim : k+c=d+1) (pc : 0 < c)
    (density : coneOf X ⊆ closure (coneOf X ∩ (coneOf Y)ᶜ)) (r : ℕ) :
    Geometric X Y c r := by
  obtain ⟨a,D,g,e⟩ := seed Y
  let A := Data.mk one a D g
  let L := A.seqBig r (homogeneous X)
  have good : Good X Y L := from_ideal g e hY r
  have cov : Cover (ideal X) (ideal Y) (L.d 0) := cover_one (ideal_mono hYX) e
  have mon : Fintype.card (L.row 0).I = 1 := show Fintype.card Unit = 1 by simp
  have long : d+1 ≤ 2*(d+1) := by omega
  have big : r ≤ (evenR L (d+1)).size := by
    unfold Rows.size
    rw [even_succ]
    exact le_add_left (A.lowerBig r (homogeneous X) (2*d))
  refine ⟨_,_,_,_,(evenR L (d+1)).I,inferInstance,evenP L (d+1),oddP L (d+1),
    encode (down L (d+1)),encode (up L (d+1)),big,?_,?_,?_,?_,?_,?_⟩
  · exact as_grade _ _ (down_graded _ _)
  · exact as_grade _ _ (up_graded _ _)
  · exact fun y _ _ => even_rank L (d+1) y
  · exact fun y q t => odd_rank good (regular_all hx) long density ⟨q,t⟩
  · exact fun y q t => exact_off good ⟨q,t.1⟩ t.2
  exact has_chart hx hz hYX hy codim pc density good cov mon long

theorem image_geometric (hx : SmoothProj n (d+2) X) (low : 2*(k+1) ≤ d)
    {Z : Set (HSpace m)} (hz : SmoothProj m (k+1) Z) {F : C(HSpace m,HSpace n)}
    (hf : MapsTo F Z X) (p : DiskThin.Projections Z F)
    (nt : ¬ DiskThin.Thin DiskThin.coord (2*(k+1)) (F '' Z)) (r : ℕ) :
    Geometric X (F '' Z) (d-k+1) r := by
  obtain ⟨z,t,⟨q⟩⟩ := at_image p hz nt
  exact geometric hx (HolDisk.image_alg p hz.1) t hf.image_subset q (by omega) (by omega)
    (HolDisk.cone_dense hx.1 (HolDisk.complement hx (HolDisk.thin_image p hz) (by omega))) r

end FrameSyz
end
end

section
noncomputable section
namespace LinkCap
open OMA.S_wp_hodge_conjecture LocalCap Set HodgeMove DiskMV PosForm
open RouteEight.Duality
variable {n d k h j N : ℕ} {X K : Set (HSpace n)}

def Symbol (d k h : ℕ) (X K : Set (HSpace n)) : Prop :=
  ∃ (p p' q t r : ℕ) (M : Pol n p q) (B : Pol n p' q)
    (S : PosForm.Param n t q) (H : C(unitInterval × ↥(X ∩ Kᶜ),V n q → ℝ))
    (z : Chain (h+1) (HSpace n)) (τ : Chain h ↥(X ∩ Kᶜ)),
    0 < t ∧ r+k=d+t ∧ constantRank X r M ∧ constantRank X r B ∧
    Function.Injective S.flip ∧
    H.curry 0 = (classify M).comp (incl (X ∩ Kᶜ)) ∧
    H.curry 1 = (classify B).comp (incl (X ∩ Kᶜ)) ∧
    (∀ t u, H (t,u) ∈ space n q r) ∧ On X z ∧ boundary h z = act h (incl (X ∩ Kᶜ)) τ ∧
    clutch (classify M) (classify B) H z τ ∉
      vanish (h+1) (space n q r) (space n q r ∩ regular S)

lemma Symbol.hit (hx : ProjAlg n X) (top : TopOne X K h)
    (m : Symbol d k h X K) {v : Chain (h+1) (HSpace n)}
    (hv : On X v) (zv : IsCycle v) (nv : ¬ Van X K v) : LinkCap.hit d k X v := by
  obtain ⟨p,p',q,t,r,M,B,S,H,z,τ,ht,hr,hm,hb,hs,e₀,e₁,good,hz,ez,ne⟩ := m
  have live := clutch_live (hm.maps hx) (hb.maps hx) e₀ e₁ good hz ez ne
  have rz : Rel X K z := by
    refine ⟨hz,?_⟩
    rw [ez]
    exact act_in _ (fun u _ => u.property.2) _ (On.univ _)
  obtain ⟨u,hu,w,c,hw,rel⟩ := to_rel rz hv nv (top z rz live v (Rel.cycle hv zv K))
  exact hit_of_clutch hx hm hb ht hr hs Subtype.val_injective e₀ e₁ good ez zv hu hw rel ne

def Need : Prop :=
  ∀ n d X, SmoothProj n (d+2) X → ∀ (k : ℕ) (_low : 2*(k+1) ≤ d),
  ∀ m Z, SmoothProj m (k+1) Z →
  ∀ F : C(HSpace m,HSpace n), MapsTo F Z X → DiskThin.Projections Z F →
  (¬ DiskThin.Thin DiskThin.coord (2*(k+1)) (F '' Z)) →
  Symbol d k (2*(d-k)+1) X (F '' Z)

theorem test (p : Need) (hx : SmoothProj n (d+2) X) (low : 2*(k+1) ≤ d)
    {m e : ℕ} {Z : Set (HSpace m)} (he : e ≤ k+1) (hz : SmoothProj m e Z)
    {F : C(HSpace m,HSpace n)} (hf : MapsTo F Z X) (q : DiskThin.Projections Z F)
    {v : Chain (2*(d-k)+1+1) (HSpace n)} (hv : On X v) (zv : IsCycle v)
    (nv : ¬ Van X (F '' Z) v) : hit d k X v := by
  have nt : ¬ DiskThin.Thin DiskThin.coord (2*(k+1)) (F '' Z) := by
    intro h
    exact nv (h.triv (fun i => (DiskThin.coord_diff i).continuous) DiskThin.coord_sep
      (complex_atlas hx) ((projective_compact hz.1).image F.continuous)
        hf.image_subset (j:=2*(d-k)+1) (by omega) _ (Rel.cycle hv zv _))
  have eq : e = k+1 := by
    by_contra! ne
    exact nt (DiskThin.thin_dim ((DiskThin.image_dim q hz).trans_lt
      (by exact_mod_cast (show 2*e < 2*(k+1) by omega))))
  subst e
  have top := HolDisk.top_one (j:=2*(d-k)+1) q hz hx hf (by omega) nt
  exact (p n d X hx k low m Z hz F hf q nt).hit hx.1 top hv zv nv
theorem suffices_symbol (h : Need) : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  apply suffices_hit
  intro n d X hx k low m e Z he hz F hF coord j h' N E D u hu su zu
  have ck := (projective_compact hz.1).image F.continuous
  have s : F '' Z ⊆ X := hF.image_subset
  have i : On (F '' Z) (act j F u) := act_in _ (mapsTo_image F Z) _ hu
  have z := act_cycle F u zu
  have eq : h' = 2*(d-k)+1+1 := by dsimp [h']; omega
  have e' : N = h'+j := by dsimp [N,h',j]; omega
  intro α ha nα
  obtain ⟨w,hw⟩ := has_top hx (by omega) (N:=N) rfl
  obtain ⟨a,t,rfl⟩ := track_for hx (by omega) (N:=N) rfl hw.on hw.cyc hw.live
  have nw := nonzero_restriction t a ck s e' ha i z nα
  have iw := rev_in hw.on
  have zw := rev_cycle hw.cyc
  have iv : On X (backCap e' α _) := backIn e' α _ iw
  have zv := backCycle e' α ha _ iw zw
  refine ⟨_,iw,zw,?_⟩
  have use : ∀ v : Chain h' (HSpace n), On X v → IsCycle v → ¬ Van X (F '' Z) v → hit d k X v := by
    rw [eq]
    exact fun _ x y h' => test h hx low he hz hF coord x y h'
  exact use _ iv zv nw
end LinkCap
end
end

section
noncomputable section
namespace FrameSyz
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage HodgeMove LinkCap Filter Topology FrameRank

def FinalInput : Prop :=
  ∀ {n p p' s s' l k : ℕ} {I T : Type} [Fintype I] [Fintype T]
    {X K V : Set (HSpace n)} {O : Set (Cn (l+1))}
    {B : Bott I (l+1)} {P : Presentation n p s} {Q : Presentation n p' s'}
    {d : Pol n p p'} {δ : Pol n p' p} {z : Cn (l+1) → Cn (n+1)}
    (C : ChartData T B P Q d δ z O)
    (aU : ∀ v w, B.U (v,w) = B.U (v,0) + B.U (0,w))
    (aW : ∀ v w, B.W (v,w) = B.W (v,0) + B.W (0,w))
    (size : l+1 ≤ Fintype.card T)
    (o : O ∈ 𝓝 0) (cz : ContinuousOn z O) (nz : ∀ x ∈ O, z x ≠ 0)
    (inside : ∀ x ∈ O, projPt (z x) ∈ X ∩ V)
    (outside : ∀ x ∈ O, x ≠ 0 → projPt (z x) ∉ K)
    (he : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = incl (X ∩ Kᶜ) u)
    (hd : GradedImage.Graded P Q d) (hδ : GradedImage.Graded Q P δ)
    (hp : ∀ y, y ≠ 0 → projPt y ∈ X → (A P.A y).rank = Fintype.card T)
    (hq : ∀ y, y ≠ 0 → projPt y ∈ X → (A Q.A y).rank = Fintype.card T)
    (hex : ∀ y, y ≠ 0 → projPt y ∈ X ∩ Kᶜ → ExactAt P Q d δ y),
    LinkCap.matrixDisk (l+k) k (2*l+1) X K V

lemma toSymbol {n d k t : ℕ} {X K V' : Set (HSpace n)}
    (s : LinkCap.matrixDisk d k t X K V') : Symbol d k t X K := by
  obtain ⟨p,p',a,b,q,u,r,D,P,Q,ι,κ,f,g,he,S,z,τ,hD,hD',sep,hf,hg,hp,hq,exactOff,ht,hr,hs,hz,ez,ne⟩ := s
  let e := incl (X ∩ Kᶜ)
  have ex (u) (y) (hy : y ≠ 0) (eq : projPt y = e u) : ExactAt P Q f g y :=
    exactOff y hy (eq.symm ▸ u.property)
  have good := clutchPath_space P Q ι κ f g e (r:=r) he hD hD' sep hf hg
    (fun u y hy eq => ⟨ex u y hy eq,hp y hy (eq.symm ▸ u.property.1),
      hq y hy (eq.symm ▸ u.property.1)⟩)
  exact ⟨_,_,_,_,_,_,_,S,_,z,τ,ht,hr,constantRank_of_presentation P ι hD hp,
    constantRank_of_presentation Q κ hD' hq,hs,clutchPath_start P Q ι κ f g e (D+1) he,
    clutchPath_end P Q ι κ f g e (D+1) he,good,hz.mono inter_subset_left,ez,ne⟩

theorem from_geometric (a : FinalInput) : LinkCap.Need := by
  intro n d X hx k low m Z hz F hf p t
  obtain ⟨u,w,q,r,T,ft,P,Q,f,g,size,df,dg,hp,hq,off,I,fi,B,y,O,uB,wB,op,at0,cy,maps,⟨C⟩⟩ :=
    image_geometric hx low hz hf p t (d-k+1)
  have he (v : ↥(X ∩ (F '' Z)ᶜ)) : ∃ z, z ≠ 0 ∧ projPt z = incl (X ∩ (F '' Z)ᶜ) v := by
    obtain ⟨S,h,e⟩ := hx.1
    obtain ⟨z,nz,eq,_⟩ := (e _).mp v.property.1
    exact ⟨z,nz,eq⟩
  have b := a (V:=Set.univ) (k:=k) C uB wB size (op.mem_nhds at0) cy
    (fun x h => (maps x h).1) (fun x h => ⟨(maps x h).2.1,trivial⟩)
    (fun x h => (maps x h).2.2) he df dg hp hq off
  rw [Nat.sub_add_cancel (show k ≤ d by omega)] at b
  exact toSymbol b
theorem finalH1 (a : FinalInput) : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  suffices_symbol (from_geometric a)
end FrameSyz
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap HodgeMove LinkCap
noncomputable section
namespace FrameRank
variable {E F : Type} [MetricSpace E] [TopologicalSpace F] {X K O : Set E} {G R : Set F}
  {f g : C(E,F)} {j : ℕ} {H : C(unitInterval × ↥(X ∩ Kᶜ),F)}

lemma localize_split (hf : MapsTo f X G) (hg : MapsTo g X G)
    (e₀ : H.curry 0 = f.comp (incl (X ∩ Kᶜ))) (e₁ : H.curry 1 = g.comp (incl (X ∩ Kᶜ)))
    (hH : ∀ t u, H (t,u) ∈ G)
    {v : Chain (j+1) E} (hv : On X v) (zv : IsCycle v)
    (hn : act (j+1) f v - act (j+1) g v ∉ vanish (j+1) G R)
    (o : IsOpen O) (ck : IsClosed K) (s : K ⊆ O) :
    ∃ (z : Chain (j+1) E) (τ : Chain j ↥(X ∩ Kᶜ)), On (X ∩ O) z ∧
      boundary j z = act j (incl (X ∩ Kᶜ)) τ ∧ clutch f g H z τ ∉ vanish (j+1) G R := by
  obtain ⟨z,r,b,hb,e⟩ := (Rel.cycle hv zv K).localize o ck s
  have q := r.inside.mono inter_subset_left
  obtain ⟨τ,hτ⟩ := off_lift (show Rel X K z from ⟨q,r.bd⟩)
  obtain ⟨u,hu⟩ := on_lift (((hv.sub q).sub hb.bd).both e)
  have w : v = (1:ℚ) • z + boundary (j+1) b + act (j+1) (incl (X ∩ Kᶜ)) u := by
    rw [hu,one_smul];abel
  refine ⟨z,τ,r.inside,hτ,?_⟩
  intro c
  have t := clutch_compare (ι:=incl (X ∩ Kᶜ)) Subtype.val_injective hf hg e₀ e₁ hH hτ zv hb w R
  rw [one_smul] at t
  apply hn
  simpa only [sub_add_cancel] using (vanish (j+1) G R).add_mem t c
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap HodgeMove LinkCap
noncomputable section
namespace FrameRank
variable {E F D U W : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace D]
  [TopologicalSpace U] [TopologicalSpace W] {j : ℕ}

open WordPrism hiding boundary in
lemma act_drag (H : C(unitInterval × U,F)) (d : C(F,D)) (τ : Chain j U) :
    act (j+1) d (drag H j τ) = drag (d.comp H) j τ := by
  apply agree ((act (j+1) d).comp (drag H j)) _ τ
  intro s _
  rw [LinearMap.comp_apply,drag_one,drag_one,prism,prism]
  apply agree ((act (j+1) d).comp (readWords (blockSimplex (path H j s)) (j+1)))
    (readWords (blockSimplex (path (d.comp H) j s)) (j+1))
  intro v _
  rw [LinearMap.comp_apply,read_unit,act_one,read_unit]
  rfl

def lifted (e : C(W,U)) : C(unitInterval × W,unitInterval × U) :=
  ⟨fun z => (z.1,e z.2),continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩

lemma drag_act (H : C(unitInterval × U,F)) (d : C(W,U)) (τ : Chain j W) :
    drag H j (act j d τ) = drag (H.comp (lifted d)) j τ := by
  apply WordPrism.agree ((drag H j).comp (act j d)) _ τ
  intro s _
  rw [LinearMap.comp_apply,act_one,drag_one,drag_one]
  rfl

lemma act_clutch (f g : C(E,F)) (H : C(unitInterval × U,F)) (d : C(F,D))
    (z : Chain (j+1) E) (τ : Chain j U) :
    act (j+1) d (clutch f g H z τ) = clutch (d.comp f) (d.comp g) (d.comp H) z τ := by
  rw [clutch,clutch,map_sub,map_sub,act_drag,comp_act,comp_act]

lemma clutch_act (f g : C(E,F)) (H : C(unitInterval × U,F)) (a : C(D,E)) (d : C(W,U))
    (z : Chain (j+1) D) (τ : Chain j W) :
    clutch f g H (act (j+1) a z) (act j d τ) =
    clutch (f.comp a) (g.comp a) (H.comp (lifted d)) z τ := by
  rw [clutch,clutch,drag_act,comp_act,comp_act]

variable {G R : Set F}
def evalPath (G : Set F) : C(unitInterval × C(unitInterval,G),F) :=
  ⟨fun u => (u.2 u.1).val,continuous_subtype_val.comp (continuous_snd.eval continuous_fst)⟩

lemma homology {ι : C(U,E)} (i : Function.Injective ι)
    {z : Chain (j+1) E} {τ : Chain j U} (h : boundary j z = act j ι τ)
    {f g : C(E,C(unitInterval,G))} {H : C(unitInterval × U,C(unitInterval,G))}
    (s : H.curry 0 = f.comp ι) (e : H.curry 1 = g.comp ι) (R : Set F) :
    let eval := (evalPath G).curry
    clutch ((eval 0).comp f) ((eval 0).comp g) ((eval 0).comp H) z τ -
      clutch ((eval 1).comp f) ((eval 1).comp g) ((eval 1).comp H) z τ ∈
        vanish (j+1) G R := by
  have v := clutch_cycle i s e h
  have w := in_vanish R _ (drag_in (H:=evalPath G) (G:=G) (fun t p => (p t).property)
    (clutch f g H z τ))
  rw [show boundary (j+1) = WordPrism.edge (j+1) from rfl,drag_edge _ _ v,
    act_clutch,act_clutch] at w
  exact w
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap HodgeMove LinkCap
noncomputable section
namespace FrameRank
variable {E F : Type} [MetricSpace E] [TopologicalSpace F] {X K O : Set E} {G R : Set F}
  {f g : C(E,F)} {j : ℕ} {H : C(unitInterval × ↥(X ∩ Kᶜ),F)}

def restrictTo {X Y : Set E} (s : X ⊆ Y) : C(↥X,↥Y) :=
  ⟨fun x => ⟨x.val,s x.property⟩,continuous_subtype_val.subtype_mk _⟩
lemma restrict_inj {X Y : Set E} (s : X ⊆ Y) : Function.Injective (restrictTo s) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : ↥Y => x.val) h)
abbrev insertP (X O K : Set E) : C(↥((X ∩ O) ∩ Kᶜ),↥(X ∩ O)) := restrictTo inter_subset_left
abbrev outsideP (X O K : Set E) : C(↥((X ∩ O) ∩ Kᶜ),↥(X ∩ Kᶜ)) :=
  restrictTo (fun _ h => ⟨h.1.1,h.2⟩)

lemma pull_disk {z : Chain (j+1) E} {τ : Chain j ↥(X ∩ Kᶜ)} (hz : On (X ∩ O) z)
    (e : boundary j z = act j (incl (X ∩ Kᶜ)) τ) (h : clutch f g H z τ ∉ vanish (j+1) G R) :
    ∃ (u : Chain (j+1) ↥(X ∩ O)) (v : Chain j ↥((X ∩ O) ∩ Kᶜ)),
      boundary j u = act j (insertP X O K) v ∧
      clutch (f.comp (incl (X ∩ O))) (g.comp (incl (X ∩ O))) (H.comp (lifted (outsideP X O K)))
        u v ∉ vanish (j+1) G R := by
  have hk : On Kᶜ (boundary j z) := by
    rw [e]
    exact act_in _ (fun u _ => u.property.2) _ (On.univ _)
  obtain ⟨u,a⟩ := on_lift hz
  obtain ⟨v,b⟩ := on_lift (hz.bd.both hk)
  have eq : act j (outsideP X O K) v = τ := by
    apply act_inj (ι:=incl (X ∩ Kᶜ)) Subtype.val_injective
    rw [← comp_act,← e]
    exact b
  refine ⟨u,v,?_,?_⟩
  · apply act_inj (ι:=incl (X ∩ O)) Subtype.val_injective
    rw [show boundary j = WordPrism.edge j from rfl,act_boundary,a,← comp_act]
    exact b.symm
  rw [← clutch_act,a,eq]
  exact h
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap
noncomputable section
namespace Incidence
variable {E D : Type} [TopologicalSpace E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  {X K : Set E} {j : ℕ}

lemma pull {f : E → D} (cf : ContinuousOn f X)
    (nz : ∀ x ∈ X, x ∉ K → f x ≠ 0) {ψ : Dual ℚ (Chain (j+1) D)}
    (hp : form univ {0} ψ) :
    ∃ F, form X K F ∧ ∀ z, Rel X K z → F z = ψ (send f (j+1) z) := by
  obtain ⟨F,hF,e,_⟩ := combine (relspace X K j) ⊥ (nullspace X K (j+1))
    (ψ.comp (send f (j+1))) 0 (by
      intro u hu v hv h
      have e : v = 0 := hv
      subst v
      rw [add_zero] at h
      rw [LinearMap.zero_apply,add_zero]
      exact hp _ ((show Van X K u from h).send_to (show Rel X K u from hu).inside cf
        (fun _ _ => mem_univ _) nz))
  exact ⟨F,hF,e⟩

lemma nearby {L : E → D →L[ℂ] D} (c : ContinuousOn L X)
    {x : E} (hx : x ∈ X) (i : Function.Injective (L x)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ X ∩ U, ∀ r ∈ Icc (0:ℝ) 1,
      Function.Injective (L y + r • (L x - L y)) := by
  let a := fun z : unitInterval × E => L z.2 + (z.1 : ℝ) • (L x - L z.2)
  have d := c.comp continuous_snd.continuousOn
    (show MapsTo Prod.snd ((univ : Set unitInterval) ×ˢ X) X from fun _ h => h.2)
  have t : Continuous (fun z : unitInterval × E => (z.1 : ℝ)) := by fun_prop
  have h : ContinuousOn a (univ ×ˢ X) := d.add (t.continuousOn.smul (continuousOn_const.sub d))
  have o : IsOpen {A : D →L[ℂ] D | IsUnit A} := Units.isOpen
  obtain ⟨W,ow,e⟩ := continuousOn_iff'.mp h _ o
  have sub : univ ×ˢ {x} ⊆ W := by
    rintro ⟨t,y⟩ ⟨_,hy⟩
    change y = x at hy
    subst y
    refine ((Set.ext_iff.mp e (t,x)).mp ⟨?_,trivial,hx⟩).1
    change IsUnit (a (t,x))
    simp only [a,sub_self,smul_zero,add_zero]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨i,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (L x).toLinearMap) rfl).mp i⟩
  obtain ⟨A,B,_,ob,p,q,g⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ow sub
  refine ⟨B,ob,q rfl,?_⟩
  intro y hy r hr
  have t : IsUnit (a (⟨r,hr⟩,y)) :=
    ((Set.ext_iff.mp e (⟨r,hr⟩,y)).mpr ⟨g ⟨p trivial,hy.2⟩,trivial,hy.1⟩).1
  exact (ContinuousLinearMap.isUnit_iff_bijective.mp t).1

lemma gauge {f : E → D} (cf : ContinuousOn f X) (nz : ∀ x ∈ X, x ∉ K → f x ≠ 0)
    {L : E → D →L[ℂ] D} (c : ContinuousOn L X)
    {x : E} (hx : x ∈ X) (i : Function.Injective (L x)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z : Chain (j+1) E, Rel (X ∩ U) K z →
      Van univ {0} (send (fun y => L y (f y)) (j+1) z - send f (j+1) z) := by
  obtain ⟨U,o,p,g⟩ := nearby c hx i
  refine ⟨U,o,p,?_⟩
  intro z hz
  have h := hz.inside.mono inter_subset_left
  have rel := (show Rel X K z from ⟨h,hz.bd⟩).send_to cf (fun _ _ => mem_univ _)
    (Q:={0}) nz
  have v := linear_orientation (L x) i rel
  rw [send_then cf (L x).continuous h] at v
  apply Van.plus _ v
  rw [sub_sub_sub_cancel_right]
  apply straight_van ((c.clm_apply cf).mono inter_subset_left)
    (((L x).continuous.comp_continuousOn cf).mono inter_subset_left) hz.inside hz.bd
  intro y hy n r hr e
  let B := L y + r • (L x - L y)
  change B (f y) = 0 at e
  exact nz y hy.1 n (g y hy r hr (e.trans (map_zero B).symm))

end Incidence
end
end

section
open Module OMA.S_wp_hodge_conjecture Set
noncomputable section
namespace FrameRank
variable {V T W Y : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
  {k l s : ℕ}

lemma rank_comp (A : T →L[ℂ] V) (B : W →L[ℂ] T) : rank (A.comp B) ≤ rank A :=
  Submodule.finrank_mono (show (A.comp B).toLinearMap.range ≤ A.toLinearMap.range by
    rintro y ⟨x,rfl⟩
    exact ⟨B x,rfl⟩)

lemma rank_span {A : T →L[ℂ] V} {B : W →L[ℂ] T} (h : Function.Injective (A.comp B))
    (d : rank A ≤ finrank ℂ W) : ∀ t, ∃ w, A (B w) = A t := by
  have e : (A.comp B).toLinearMap.range = A.toLinearMap.range := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨w,rfl⟩
      exact ⟨B w,rfl⟩
    apply le_antisymm (rank_comp A B)
    exact d.trans_eq (LinearMap.finrank_range_of_inj (f:=(A.comp B).toLinearMap) h).symm
  intro t
  have a : A t ∈ (A.comp B).toLinearMap.range := by rw [e]; exact ⟨t,rfl⟩
  exact a

abbrev stage (S : T →L[ℂ] V) (r k : ℕ) :=
  {A : V →L[ℂ] V | rank A = r ∧ k ≤ rank (A.comp S)}

abbrev locus (S : T →L[ℂ] V) (k : ℕ) :=
  {A : V →L[ℂ] V | rank (A.comp S) ≤ k}

abbrev Nt (s l : ℕ) := Cn s →L[ℂ] Cn l

namespace Pivot
variable {S : T →L[ℂ] V} {x : V →L[ℂ] V} (p : Pivot S x k l s)

def M (A : V →L[ℂ] V) := p.L.comp (A.comp p.R)
def O := {A | IsUnit (p.M A)}
def G (A : V →L[ℂ] V) := (Ring.inverse (p.M A)).comp (p.L.comp A)
def N (g : V →L[ℂ] Ar k l) : Nt s l :=
  (ContinuousLinearMap.snd ℂ _ _).comp (g.comp (S.comp p.b))
def f (A : V →L[ℂ] V) := p.N (p.G A)

lemma center : p.M x = 1 := ContinuousLinearMap.ext p.left
lemma mem : x ∈ p.O := by change IsUnit (p.M x); rw [p.center]; exact isUnit_one
lemma op : IsOpen p.O := by
  have c : Continuous p.M := by unfold M; fun_prop
  exact Units.isOpen.preimage c

lemma cg : ContinuousOn p.G p.O := by
  have c : Continuous p.M := by unfold M; fun_prop
  have ci : ContinuousOn (fun A => Ring.inverse (p.M A)) p.O := by
    intro A h
    have b : ContinuousAt Ring.inverse (p.M A) := by
      obtain ⟨u,e⟩ := (show IsUnit (p.M A) from h)
      rw [← e]
      exact NormedRing.inverse_continuousAt u
    exact (b.comp c.continuousAt).continuousWithinAt
  exact ci.clm_comp (by fun_prop)
lemma cf : ContinuousOn p.f p.O := by
  exact continuousOn_const.clm_comp (p.cg.clm_comp continuousOn_const)

lemma norm {A} (h : A ∈ p.O) (w) : p.G A (p.R w) = w := by
  change (Ring.inverse (p.M A) * p.M A) w = w
  rw [Ring.inverse_mul_cancel _ h]
  rfl

lemma inj {A} (h : A ∈ p.O) : Function.Injective (A.comp p.R) := by
  intro u v e
  exact (p.norm h u).symm.trans ((congrArg ((Ring.inverse (p.M A)).comp p.L) e).trans (p.norm h v))

lemma reconstruct {A} (h : A ∈ p.O) (d : rank A = k+l) :
    (A.comp p.R).comp (p.G A) = A := by
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨w,e⟩ := rank_span (p.inj h) (by rw [finrank_prod,finrank_fin_fun,finrank_fin_fun,d])
    t
  have eq : p.G A t = p.G A (p.R w) := congrArg ((Ring.inverse (p.M A)).comp p.L) e.symm
  rw [ContinuousLinearMap.comp_apply,eq,p.norm h]
  exact e

lemma lower {A} (h : A ∈ p.O) : k ≤ rank (A.comp S) := by
  have a : Function.Injective ((A.comp S).comp p.a) := by
    intro u v e
    change A (S (p.a u)) = A (S (p.a v)) at e
    rw [p.lead,p.lead] at e
    exact congrArg Prod.fst (p.inj h e)
  have d := rank_comp (A.comp S) p.a
  unfold rank at d
  rw [LinearMap.finrank_range_of_inj a,finrank_fin_fun] at d
  exact d
end Pivot
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set
noncomputable section
namespace FrameRank.Pivot
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {k l s : ℕ} {S : T →L[ℂ] V} {x : V →L[ℂ] V} (p : Pivot S x k l s)
lemma factor {η : Ar k l →L[ℂ] V} (i : Function.Injective η) {g : V →L[ℂ] Ar k l}
    (h : ∀ w, g (p.R w) = w) :
    (η.comp g ∈ stage S (k+l) k) ∧ (η.comp g ∈ locus S k ↔ p.N g = 0) := by
  have sub : (η.comp g).toLinearMap.range = η.toLinearMap.range := by
    apply le_antisymm
    · rintro _ ⟨t,rfl⟩
      exact ⟨g t,rfl⟩
    · rintro _ ⟨w,rfl⟩
      exact ⟨p.R w,congrArg η (h w)⟩
  let A := (η.comp g).comp S
  have e (u) : A (p.a u) = η (u,0) := by
    change η (g (S (p.a u))) = _
    rw [p.lead,h]
  have inj : Function.Injective (A.comp p.a) := by
    intro u v eq
    change A (p.a u) = A (p.a v) at eq
    rw [e,e] at eq
    exact congrArg Prod.fst (i eq)
  have dim := LinearMap.finrank_range_of_inj (f:=(A.comp p.a).toLinearMap) inj
  rw [finrank_fin_fun] at dim
  refine ⟨⟨?_,dim.ge.trans (rank_comp _ _)⟩,?_⟩
  · unfold rank
    rw [sub,LinearMap.finrank_range_of_inj i,finrank_prod,finrank_fin_fun,finrank_fin_fun]
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,hu⟩ := rank_span inj (by rw [finrank_fin_fun]; exact h) (p.b v)
    rw [e] at hu
    exact congrArg Prod.snd (i hu.symm)
  · intro h
    have sb : A.toLinearMap.range ≤ (A.comp p.a).toLinearMap.range := by
      rintro _ ⟨t,rfl⟩
      obtain ⟨u,v,rfl⟩ := p.span t
      have ev : (g (S (p.b v))).2 = 0 := DFunLike.congr_fun h v
      refine ⟨u + (g (S (p.b v))).1,?_⟩
      change A (p.a _) = A _
      rw [map_add p.a,map_add,map_add,e,e]
      congr 1
      exact congrArg η (Prod.ext rfl ev.symm)
    exact (Submodule.finrank_mono sb).trans_eq dim

lemma criterion {A} (h : A ∈ p.O) (d : rank A = k+l) :
    A ∈ locus S k ↔ p.f A = 0 := by
  have H := (p.factor (p.inj h) (p.norm h)).2
  rwa [p.reconstruct h d] at H

def extF (z : Nt s l) := p.G x +
  (ContinuousLinearMap.inr ℂ (Cn k) (Cn l)).comp (z.comp p.ρ)
def sectionF (z : Nt s l) := (x.comp p.R).comp (p.extF z)

lemma model (z : Nt s l) (w) : p.extF z (p.R w) = w := by
  simp [extF,p.zero,p.norm p.mem]

lemma model_coord (z : Nt s l) : p.N (p.extF z) = z := by
  apply ContinuousLinearMap.ext
  intro v
  have e : p.G x (S (p.b v)) = 0 := by
    simp [G,p.defect]
  change (p.G x (S (p.b v)) + ((0,z (p.ρ (S (p.b v)))) : Ar k l)).2 = z v
  rw [e,p.id,zero_add]

lemma model_zero : p.extF 0 = p.G x := by simp [extF]
lemma model_center : p.f x = 0 := by
  simpa only [p.model_zero,f] using p.model_coord 0

lemma section_property (z : Nt s l) :
    p.sectionF z ∈ stage S (k+l) k ∧ (p.sectionF z ∈ locus S k ↔ z = 0) := by
  simpa only [p.model_coord,sectionF] using p.factor (p.inj p.mem) (p.model z)

end FrameRank.Pivot
end
end

section
open Module OMA.S_wp_hodge_conjecture Set
noncomputable section
namespace FrameRank.Pivot
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {k l s : ℕ} {S : T →L[ℂ] V} {x : V →L[ℂ] V} (p : Pivot S x k l s)
variable {y : V →L[ℂ] V} (q : Pivot S y k l s)

def source (A : V →L[ℂ] V) :=
  p.b - p.a.comp ((ContinuousLinearMap.fst ℂ _ _).comp ((p.G A).comp (S.comp p.b)))
def swap (A : V →L[ℂ] V) := q.ρ.comp (S.comp (p.source A))
def shift (A : V →L[ℂ] V) :=
  (ContinuousLinearMap.snd ℂ _ _).comp
    ((q.G A).comp (p.R.comp (ContinuousLinearMap.inr ℂ (Cn k) (Cn l))))

lemma cswap : ContinuousOn (p.swap q) p.O := by
  exact continuousOn_const.clm_comp (continuousOn_const.clm_comp
    (continuousOn_const.sub (continuousOn_const.clm_comp
      (continuousOn_const.clm_comp (p.cg.clm_comp continuousOn_const)))))

lemma cshift : ContinuousOn (p.shift q) q.O := by
  exact continuousOn_const.clm_comp (q.cg.clm_comp continuousOn_const)

lemma source_id (A v) : p.ρ (S (p.source A v)) = v := by
  simp only [source,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    map_sub,p.lead,p.id,p.zero,sub_zero]

lemma source_image {A} (h : A ∈ p.O) (d : rank A = k+l) (v) :
    A (S (p.source A v)) = A (p.R (0,p.f A v)) := by
  have e : p.G A (S (p.source A v)) = (0,p.f A v) := by
    simp only [source,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      map_sub,p.lead,p.norm h]
    exact Prod.ext (sub_self _) (sub_zero _)
  exact (DFunLike.congr_fun (p.reconstruct h d) (S (p.source A v))).symm.trans
    (congrArg (A.comp p.R) e)

lemma source_zero {A} (h : A ∈ p.O) (d : rank A = k+l) (z : A ∈ locus S k) (v) :
    A (S (p.source A v)) = 0 := by
  rw [p.source_image h d,(p.criterion h d).mp z]
  exact (show A (p.R 0) = 0 by rw [map_zero,map_zero])

lemma split_source {A} (h : A ∈ p.O) (t : T) :
    (p.G A (S t)).2 = p.f A (p.ρ (S t)) := by
  obtain ⟨u,v,rfl⟩ := p.span t
  rw [map_add,p.lead,map_add,p.norm h,map_add,p.zero,p.id,zero_add]
  exact zero_add _

lemma kernel_lead {A} (h : A ∈ p.O) (t : T) (e : A (S t) = 0) (b : p.ρ (S t) = 0) :
    t = 0 := by
  obtain ⟨u,v,rfl⟩ := p.span t
  rw [map_add,p.lead,map_add,p.zero,p.id,zero_add] at b
  subst v
  rw [map_zero,add_zero,p.lead] at e
  have eq : (u,0) = (0:Ar k l) := p.inj h (e.trans (map_zero (A.comp p.R)).symm)
  rw [map_zero,add_zero,show u = 0 from congrArg Prod.fst eq,map_zero]

lemma swap_inj {A} (a : A ∈ p.O) (b : A ∈ q.O) (d : rank A = k+l)
    (z : A ∈ locus S k) : Function.Injective (p.swap q A) := by
  intro v w e
  have u := q.kernel_lead b (p.source A v - p.source A w)
    (by rw [map_sub,map_sub,p.source_zero a d z,p.source_zero a d z,sub_zero])
    (by rw [map_sub,map_sub]; exact sub_eq_zero.mpr e)
  exact (p.source_id A v).symm.trans ((congrArg (p.ρ.comp S) (sub_eq_zero.mp u)).trans
    (p.source_id A w))

lemma G_agree {A : V →L[ℂ] V} {u v} (e : A u = A v) : p.G A u = p.G A v :=
  congrArg ((Ring.inverse (p.M A)).comp p.L) e

lemma shift_inv {A} (a : A ∈ p.O) (b : A ∈ q.O) (d : rank A = k+l)
    (z : A ∈ locus S k) (v) : q.shift p A (p.shift q A v) = v := by
  let w := q.G A (p.R (0,v))
  have e : p.G A (q.R w) = (0,v) :=
    (p.G_agree (DFunLike.congr_fun (q.reconstruct b d) (p.R (0,v)))).trans (p.norm a _)
  have zz : (p.G A (q.R (w.1,0))).2 = 0 := by
    rw [← q.lead,p.split_source a,(p.criterion a d).mp z]
    rfl
  rw [show w = (w.1,0) + (0,w.2) from Prod.ext (add_zero _).symm (zero_add _).symm,
    map_add,map_add] at e
  exact (zero_add _).symm.trans ((congrArg (· + (p.G A (q.R (0,w.2))).2) zz.symm).trans
    (congrArg Prod.snd e))

lemma shift_inj {A} (a : A ∈ p.O) (b : A ∈ q.O) (d : rank A = k+l)
    (z : A ∈ locus S k) : Function.Injective (p.shift q A) :=
  Function.LeftInverse.injective (p.shift_inv q a b d z)

lemma trans {A} (a : A ∈ p.O) (b : A ∈ q.O) (d : rank A = k+l) :
    (p.shift q A).comp (p.f A) = (q.f A).comp (p.swap q A) := by
  apply ContinuousLinearMap.ext
  intro v
  have e := q.G_agree (p.source_image a d v)
  exact (congrArg Prod.snd e.symm).trans (q.split_source b _)

end FrameRank.Pivot
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence
noncomputable section
namespace FrameRank.Pivot
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {k l s j : ℕ} {S : T →L[ℂ] V} {x y : V →L[ℂ] V} (p : Pivot S x k l s)
  (q : Pivot S y k l s)

def out (A) := ContinuousLinearMap.compL ℂ (Cn s) (Cn l) (Cn l) (p.shift q A)
def pre (A) := (ContinuousLinearMap.compL ℂ (Cn s) (Cn s) (Cn l)).flip (p.swap q A)

lemma cout : ContinuousOn (p.out q) q.O :=
  (ContinuousLinearMap.compL ℂ (Cn s) (Cn l) (Cn l)).continuous.comp_continuousOn (p.cshift q)
lemma cpre : ContinuousOn (p.pre q) p.O :=
  (ContinuousLinearMap.compL ℂ (Cn s) (Cn s) (Cn l)).flip.continuous.comp_continuousOn (p.cswap q)

lemma out_inj {A} (a : A ∈ p.O) (b : A ∈ q.O) (d : rank A = k+l)
    (z : A ∈ locus S k) : Function.Injective (p.out q A) := by
  intro F G e
  exact ContinuousLinearMap.ext fun t => p.shift_inj q a b d z (DFunLike.congr_fun e t)

lemma pre_inj {A} (a : A ∈ p.O) (b : A ∈ q.O) (d : rank A = k+l)
    (z : A ∈ locus S k) : Function.Injective (p.pre q A) := by
  intro F G e
  have sur : Function.Surjective (p.swap q A) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (p.swap q A).toLinearMap) rfl).mp (p.swap_inj q a b d z)
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨v,rfl⟩ := sur t
  exact DFunLike.congr_fun e v

lemma nz (A) (h : A ∈ stage S (k+l) k ∩ p.O) : A ∉ locus S k → p.f A ≠ 0 :=
  mt (p.criterion h.2 h.1.1).mpr

lemma compare {A} (a : A ∈ (stage S (k+l) k ∩ p.O) ∩ q.O)
    (z : A ∈ locus S k) :
    ∃ U, IsOpen U ∧ A ∈ U ∧ ∀ c : Chain (j+1) (V →L[ℂ] V),
      Rel (((stage S (k+l) k ∩ p.O) ∩ q.O) ∩ U) (locus S k) c →
      Van univ {0} (send p.f (j+1) c - send q.f (j+1) c) := by
  let X := (stage S (k+l) k ∩ p.O) ∩ q.O
  have sub : X ⊆ stage S (k+l) k ∩ q.O := inter_subset_inter inter_subset_left Subset.rfl
  have cp := p.cf.mono (show X ⊆ p.O from inter_subset_left.trans inter_subset_right)
  have cq := q.cf.mono (show X ⊆ q.O from inter_subset_right)
  have co := (p.cout q).mono (show X ⊆ q.O from inter_subset_right)
  have ci := (p.cpre q).mono (show X ⊆ p.O from inter_subset_left.trans inter_subset_right)
  obtain ⟨U,u,hu,f⟩ := gauge (j:=j) cp (fun _ h => p.nz _ h.1) co a
    (p.out_inj q a.1.2 a.2 a.1.1.1 z)
  obtain ⟨W,w,hw,g⟩ := gauge (j:=j) cq (fun _ h => q.nz _ (sub h)) ci a
    (p.pre_inj q a.1.2 a.2 a.1.1.1 z)
  refine ⟨U ∩ W,u.inter w,⟨hu,hw⟩,?_⟩
  intro c hc
  have e := send_eq (co.clm_apply cp) (ci.clm_apply cq)
    (fun B hB => p.trans q hB.1.2 hB.2 hB.1.1.1) (hc.inside.mono inter_subset_left)
  have a₁ := f c ⟨hc.inside.mono (inter_subset_inter Subset.rfl inter_subset_left),hc.bd⟩
  have a₂ := g c ⟨hc.inside.mono (inter_subset_inter Subset.rfl inter_subset_right),hc.bd⟩
  rw [e] at a₁
  simpa only [sub_sub_sub_cancel_left] using a₂.sub a₁

end FrameRank.Pivot
end
end

section
open Module OMA.S_wp_hodge_conjecture Set
noncomputable section
namespace FrameRank.Pivot
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {k l s : ℕ} {S : T →L[ℂ] V} {x : V →L[ℂ] V} (p : Pivot S x k l s)
def seg {E : Type} [AddCommGroup E] [Module ℂ E] (t : unitInterval) (a b : E) :=
  (1 - (t:ℝ) : ℂ) • a + ((t:ℝ):ℂ) • b

@[simp] lemma seg_zero {E : Type} [AddCommGroup E] [Module ℂ E] (a b : E) :
    seg 0 a b = a := by simp [seg]
@[simp] lemma seg_one {E : Type} [AddCommGroup E] [Module ℂ E] (a b : E) :
    seg 1 a b = b := by simp [seg]
@[simp] lemma seg_self {E : Type} [AddCommGroup E] [Module ℂ E] (t : unitInterval) (a : E) :
    seg t a a = a := by rw [seg,←add_smul,sub_add_cancel,one_smul]

def η (z : unitInterval × (V →L[ℂ] V)) :=
  seg z.1 (z.2.comp p.R) (x.comp p.R)
def h (z : unitInterval × (V →L[ℂ] V)) :=
  seg z.1 (p.G z.2) (p.extF (p.f z.2))
def H (z : unitInterval × (V →L[ℂ] V)) := (p.η z).comp (p.h z)
lemma cη : Continuous p.η := by unfold η seg; fun_prop
lemma cextF : Continuous p.extF := by unfold extF; fun_prop
lemma ch : ContinuousOn p.h (univ ×ˢ p.O) := by
  have sub : MapsTo Prod.snd ((univ : Set unitInterval) ×ˢ p.O) p.O := fun _ h => h.2
  have g := p.cg.comp continuous_snd.continuousOn sub
  have f := p.cextF.comp_continuousOn (p.cf.comp continuous_snd.continuousOn sub)
  unfold h seg
  have c : Continuous (fun z : unitInterval × (V →L[ℂ] V) => ((z.1 : ℝ):ℂ)) := by fun_prop
  have ci : Continuous (fun z : unitInterval × (V →L[ℂ] V) => (1 - (z.1 : ℝ) : ℂ)) := by fun_prop
  exact (ci.continuousOn.smul g).add (c.continuousOn.smul f)
lemma cH : ContinuousOn p.H (univ ×ˢ p.O) := p.cη.continuousOn.clm_comp p.ch

lemma norm_h {A} (hA : A ∈ p.O) (t : unitInterval) (w) :
    p.h (t,A) (p.R w) = w := by
  change seg t (p.G A (p.R w)) (p.extF (p.f A) (p.R w)) = w
  rw [p.norm hA,p.model,seg_self]

lemma coord_h (A) (t : unitInterval) : p.N (p.h (t,A)) = p.f A := by
  change seg t (p.f A) (p.N (p.extF (p.f A))) = p.f A
  rw [p.model_coord,seg_self]

lemma shrink :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ p.O ∧ ∀ t A, A ∈ U → Function.Injective (p.η (t,A)) := by
  let D := {z | IsUnit (p.L.comp (p.η z))}
  have c : Continuous (fun z => p.L.comp (p.η z)) := continuous_const.clm_comp p.cη
  have op : IsOpen D := Units.isOpen.preimage c
  have sub : univ ×ˢ {x} ⊆ D := by
    rintro ⟨t,y⟩ ⟨_,hy⟩
    change y = x at hy
    subst y
    change IsUnit (p.L.comp (seg t (x.comp p.R) (x.comp p.R)))
    rw [seg_self]
    exact p.mem
  obtain ⟨U,B,_,ob,u,b,f⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton op sub
  refine ⟨p.O ∩ B,p.op.inter ob,⟨p.mem,b rfl⟩,inter_subset_left,?_⟩
  intro t A h
  let m := p.L.comp (p.η (t,A))
  have hm : IsUnit m := f (show (t,A) ∈ U ×ˢ B from ⟨u trivial,h.2⟩)
  have e (w) : Ring.inverse m (p.L (p.η (t,A) w)) = w := by
    change (Ring.inverse m * m) w = _
    rw [Ring.inverse_mul_cancel _ hm]
    rfl
  intro a b eq
  exact (e a).symm.trans ((congrArg ((Ring.inverse m).comp p.L) eq).trans (e b))

include p in
lemma normal (d : rank x = k+l) :
    Nonempty (Incidence.Normal (stage S (k+l) k) (locus S k) x (Nt s l)) := by
  obtain ⟨U,op,hU,sub,inj⟩ := p.shrink
  have pH (t A) (hA : A ∈ U) :
      p.H (t,A) ∈ stage S (k+l) k ∧ (p.H (t,A) ∈ locus S k ↔ p.f A = 0) := by
    simpa only [p.coord_h,H] using p.factor (inj t A hA) (p.norm_h (sub hA) t)
  refine ⟨⟨U,op,⟨⟨d,p.lower p.mem⟩,hU⟩,p.f,p.sectionF,p.H,
    p.cf.mono (inter_subset_right.trans sub),continuous_const.clm_comp p.cextF,
    p.cH.mono (prod_mono Subset.rfl (inter_subset_right.trans sub)),?_,
    fun z => (p.section_property z).1,fun z h => mt (p.section_property z).2.mp h,
    fun A h => mt (p.criterion (sub h.2) h.1.1).mpr,?_,?_,?_,
    fun t A h => (pH t A h.2).1,?_⟩⟩
  · rw [sectionF,p.model_zero,p.reconstruct p.mem d]
  · intro A hA
    simp only [H,η,h,seg_zero,p.reconstruct (sub hA.2) hA.1.1]
  · intro A hA
    simp only [H,η,h,seg_one,sectionF]
  · intro t
    simp only [H,η,h,p.model_center,p.model_zero,seg_self,p.reconstruct p.mem d]
  · intro t A hA n z
    exact n ((p.criterion (sub hA.2) hA.1.1).mpr ((pH t A hA.2).2.mp z))

end FrameRank.Pivot
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence
noncomputable section
namespace FrameRank
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {k l s r i j : ℕ} {S : T →L[ℂ] V} {x : V →L[ℂ] V}

lemma nt_complex : finrank ℂ (Nt s l) = s*l := by
  let e : (Cn s →ₗ[ℂ] Cn l) ≃ₗ[ℂ] Nt s l := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq,finrank_linearMap,finrank_fin_fun,finrank_fin_fun]

lemma nt_real : finrank ℝ (Nt s l) = 2*(s*l) := by
  rw [← finrank_mul_finrank ℝ ℂ _,Complex.finrank_real_complex,nt_complex]

lemma op_regular (h : Function.Injective S) : IsOpen (locus S k)ᶜ := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro A n
  have t := rank_comp A S
  have u := (A.comp S).toLinearMap.finrank_range_le
  obtain ⟨p⟩ := pivot_exists h (Nat.add_sub_of_le t).symm rfl (Nat.add_sub_of_le u).symm
  refine ⟨p.O,?_,p.op,p.mem⟩
  intro B hB hb
  exact n ((p.lower hB).trans hb)

lemma stage_low (h : Function.Injective S) (d : finrank ℂ T = k+s) :
    OpenLow (stage S (k+l) k) (locus S k) (2*(s*l)) := by
  rw [← nt_real]
  apply low_of_normals
  · exact fun _ _ n => ⟨_,op_regular h,n,inter_subset_right⟩
  intro A ha n
  obtain ⟨p⟩ := pivot_exists h ha.1 (le_antisymm n ha.2) d
  exact p.normal ha.1

lemma drop (h : Function.Injective S) (d : finrank ℂ T = k+s)
    (lt : j+1 < 2*(s*l)) (e : k ≤ i)
    {z : Chain j (V →L[ℂ] V)} (hz : On (locus S k)ᶜ z)
    (v : Van (stage S (k+l) k) (locus S i) z) :
    Van (stage S (k+l) (k+1)) (locus S i) z := by
  obtain ⟨w,hw,a⟩ := v
  have b : On (locus S k)ᶜ (boundary j w) := by
    have s : (locus S i)ᶜ ⊆ (locus S k)ᶜ := fun _ n f => n ((show _ ≤ k from f).trans e)
    simpa only [sub_sub_cancel] using hz.sub (a.mono s)
  have low := stage_low (l:=l) h d univ isOpen_univ
  rw [inter_univ] at low
  obtain ⟨u,hu,g⟩ := low _ lt w (succ_iff.mpr ⟨hw,b⟩)
  refine ⟨w - boundary (j+1) u,?_,?_⟩
  · intro σ hs t
    exact ⟨(hw.sub hu.bd) σ hs t |>.1,Nat.lt_of_not_ge (show ¬rank ((σ t).comp S) ≤ k from g σ hs t)⟩
  · rwa [map_sub,bd_bd,sub_zero]

lemma restrict_van (h : Function.Injective S) (d : finrank ℂ T = i+1)
    {z : Chain (2*l) (V →L[ℂ] V)} (hz : On (stage S (i+l) i) z)
    (v : Van (stage S (i+l) 0) (locus S i) z) :
    Van (stage S (i+l) i) (locus S i) z := by
  suffices ∀ k, k ≤ i → Van (stage S (i+l) k) (locus S i) z from this _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => v
  | succ k ih =>
    intro e
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le e
    have q : k+1+w+l = k+(1+w+l) := by omega
    rw [q]
    refine drop h (s:=1+w+1) (by omega) ?_ (by omega) ?_ ?_
    · nlinarith
    · intro σ hs t n
      have h' := (hz σ hs t).2
      exact (show ¬k+1+w ≤ k by omega) (h'.trans n)
    · rw [← q]; exact ih (by omega)
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence
noncomputable section
namespace FrameRank
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {k l s j : ℕ} {S : T →L[ℂ] V} {x y : V →L[ℂ] V}

def atlas (S : T →L[ℂ] V) (k : ℕ) (ψ : Dual ℚ (Chain (j+1) (Nt s l))) :
    Charts (V →L[ℂ] V) j :=
  {a | IsOpen a.1 ∧ form (stage S (k+l) k ∩ a.1) (locus S k) a.2 ∧
    (a.1 ⊆ (locus S k)ᶜ ∨ ∃ (x : V →L[ℂ] V) (p : Pivot S x k l s), a.1 = p.O ∧
      ∀ z, Rel (stage S (k+l) k ∩ a.1) (locus S k) z →
        a.2 z = ψ (send p.f (j+1) z))}

lemma orient (h : Function.Injective S) (dim : finrank ℂ T = k+s) (d : j+1=2*(s*l))
    {ψ : Dual ℚ (Chain (j+1) (Nt s l))} (hp : form univ {0} ψ) :
    Oriented (stage S (k+l) k) (locus S k) (atlas S k ψ) := by
  have low : OpenLow (stage S (k+l) k) (locus S k) (j+1) := by
    rw [d]
    exact stage_low h dim
  refine ⟨low,fun a ha => ⟨ha.1,ha.2.1⟩,?_,?_⟩
  · intro A ha
    by_cases n : A ∈ locus S k
    · obtain ⟨p⟩ := pivot_exists h ha.1 (le_antisymm n ha.2) dim
      obtain ⟨F,hF,e⟩ := pull (p.cf.mono inter_subset_right) p.nz hp
      exact ⟨(p.O,F),⟨p.op,hF,Or.inr ⟨_,p,rfl,e⟩⟩,p.mem⟩
    · exact ⟨((locus S k)ᶜ,0),⟨op_regular h,fun _ _ => rfl,Or.inl Subset.rfl⟩,n⟩
  intro a ha b hb
  have sub : (stage S (k+l) k ∩ a.1) ∩ b.1 ⊆ stage S (k+l) k ∩ b.1 :=
    inter_subset_inter inter_subset_left Subset.rfl
  have fa := ha.2.1.mono (show (stage S (k+l) k ∩ a.1) ∩ b.1 ⊆ _ ∩ a.1 from inter_subset_left)
  have fb := hb.2.1.mono sub
  apply agreement fa fb ((low.mono ha.1).mono hb.1)
  intro A hA
  by_cases n : A ∈ locus S k
  · obtain h₁|⟨x,p,e,f⟩ := ha.2.2
    · exact (h₁ hA.1.2 n).elim
    obtain h₂|⟨y,q,g,i⟩ := hb.2.2
    · exact (h₂ hA.2 n).elim
    rw [e,g] at hA
    obtain ⟨U,o,u,t⟩ := p.compare (j:=j) q hA n
    refine ⟨U,o,u,?_⟩
    intro z hz
    have h' := hz.inside.mono inter_subset_left
    rw [f _ ⟨h'.mono inter_subset_left,hz.bd⟩,i _ ⟨h'.mono sub,hz.bd⟩]
    rw [e,g] at hz
    exact hp.eq (t z hz)
  · refine ⟨_,op_regular h,n,?_⟩
    intro z hz
    have v := Van.off (hz.inside.mono inter_subset_right)
    exact (fa z (v _)).trans (fb z (v _)).symm

theorem local_class (h : Function.Injective S) (dim : finrank ℂ T = k+s) (d : j+1=2*(s*l))
    {ψ : Dual ℚ (Chain (j+1) (Nt s l))} (hp : form univ {0} ψ) :
    ∃ F, form (stage S (k+l) k) (locus S k) F ∧
      ∀ (x) (p : Pivot S x k l s) z, Rel (stage S (k+l) k ∩ p.O) (locus S k) z →
        F z = ψ (send p.f (j+1) z) := by
  obtain ⟨F,hF,e⟩ := (orient h dim d hp).global
  refine ⟨F,hF,?_⟩
  intro x p z hz
  obtain ⟨f,hf,g⟩ := pull (p.cf.mono inter_subset_right) p.nz hp
  exact (e (p.O,f) ⟨p.op,hf,Or.inr ⟨_,p,rfl,g⟩⟩ z hz).trans (g _ hz)
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence
noncomputable section
namespace FrameRank
variable {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {k l s j : ℕ} {S : T →L[ℂ] V} {x : V →L[ℂ] V}

lemma reference (l : ℕ) :
    ∃ (z : Chain (2*l+2) (Nt 1 (l+1))) (ψ : Dual ℚ (Chain (2*l+2) (Nt 1 (l+1)))),
      Rel univ {0} z ∧ form univ {0} ψ ∧ ψ z = 1 := by
  let e : Cn (l+1) ≃L[ℂ] Nt 1 (l+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun,nt_complex,one_mul])
  obtain ⟨c,hc,nc⟩ := complex_origin l
  have ne (z : Cn (l+1)) (_ : z ∈ univ) (h : z ∉ ({0} : Set (Cn (l+1)))) :
      e z ∉ ({0} : Set (Nt 1 (l+1))) :=
    fun f => h (e.injective ((show e z = 0 from f).trans (map_zero e).symm))
  have ne' (z : Nt 1 (l+1)) (_ : z ∈ univ)
      (h : z ∉ ({0} : Set (Nt 1 (l+1)))) :
      e.symm z ∉ ({0} : Set (Cn (l+1))) :=
    fun f => h (e.symm.injective ((show e.symm z = 0 from f).trans (map_zero e.symm).symm))
  have rel := hc.send_to e.continuous.continuousOn (fun _ _ => mem_univ _) ne
  let z := send e (2*l+2) c
  have nv : z ∉ nullspace univ {0} (2*l+2) := by
    intro v
    have g := (show Van univ {0} z from v).send_to rel.inside
      e.symm.continuous.continuousOn (fun _ _ => mem_univ _) ne'
    unfold z at g
    rw [send_back e.continuous.continuousOn e.symm.continuous.continuousOn
      (fun _ _ => mem_univ _) (fun _ _ => e.symm_apply_apply _) hc.inside] at g
    exact nc g
  obtain ⟨L,hL,nL⟩ := LinkCap.separate _ nv
  refine ⟨z,(L z)⁻¹ • L,rel,?_,?_⟩
  · intro w hw
    rw [LinearMap.smul_apply,hL w hw,smul_zero]
  · rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ nL]

theorem extend (h : Function.Injective S) (d : finrank ℂ T = k+1)
    {F : Dual ℚ (Chain (2*l+2) (V →L[ℂ] V))}
    (hf : form (stage S (k+(l+1)) k) (locus S k) F) :
    ∃ G, form (stage S (k+(l+1)) 0) (locus S k) G ∧
      ∀ z, Rel (stage S (k+(l+1)) k) (locus S k) z → G z = F z := by
  obtain ⟨G,hG,e,_⟩ := combine (relspace (stage S (k+(l+1)) k) (locus S k) (2*l+1)) ⊥
    (nullspace (stage S (k+(l+1)) 0) (locus S k) (2*l+2)) F 0 (by
      intro u hu v hv hab
      have e : v = 0 := hv
      subst v
      rw [add_zero] at hab
      rw [LinearMap.zero_apply,add_zero]
      exact hf _ (restrict_van (l:=l+1) h d
        (show Rel (stage S (k+(l+1)) k) (locus S k) u from hu).inside hab))
  exact ⟨G,hG,e⟩

namespace Pivot
variable (p : Pivot S x k l s)
lemma sec_eq (z : Nt s l) : p.M (p.sectionF z) = 1 := by
  apply ContinuousLinearMap.ext
  intro w
  change p.L (x (p.R (p.extF z (p.R w)))) = w
  rw [p.model,p.left]
lemma sec_mem (z : Nt s l) : p.sectionF z ∈ stage S (k+l) k ∩ p.O :=
  ⟨(p.section_property z).1,by change IsUnit (p.M (p.sectionF z));rw [p.sec_eq]; exact isUnit_one⟩
lemma sec_inverse (z : Nt s l) : p.f (p.sectionF z) = z := by
  have e : p.G (p.sectionF z) = p.extF z := by
    apply ContinuousLinearMap.ext
    intro u
    unfold G
    rw [p.sec_eq,Ring.inverse_one]
    exact p.left _
  rw [f,e,p.model_coord]
end Pivot

/-- The first corank stratum has a canonical local complex orientation, and
singular higher-corank strata admit extension of this relative class. -/
theorem universal (h : Function.Injective S) (d : finrank ℂ T = k+1) (l : ℕ) :
    ∃ (z : Chain (2*l+2) (Nt 1 (l+1))) (ψ : Dual ℚ (Chain (2*l+2) (Nt 1 (l+1))))
      (F : Dual ℚ (Chain (2*l+2) (V →L[ℂ] V))),
      Rel univ {0} z ∧ form univ {0} ψ ∧ ψ z = 1 ∧
      form (stage S (k+(l+1)) 0) (locus S k) F ∧
      ∀ (x) (p : Pivot S x k (l+1) 1),
        F (send p.sectionF (2*l+2) z) = 1 ∧
        ∀ w, Rel (stage S (k+(l+1)) k ∩ p.O) (locus S k) w →
          F w = ψ (send p.f (2*l+2) w) := by
  obtain ⟨z,ψ,hz,hψ,v⟩ := reference l
  obtain ⟨G,hG,e⟩ := local_class h d (show 2*l+1+1=2*(1*(l+1)) by ring) hψ
  obtain ⟨F,hF,f⟩ := extend h d hG
  refine ⟨z,ψ,F,hz,hψ,v,hF,?_⟩
  intro x p
  have eval : ∀ w, Rel (stage S (k+(l+1)) k ∩ p.O) (locus S k) w →
      F w = ψ (send p.f (2*l+2) w) :=
    fun w hw => (f w ⟨hw.inside.mono inter_subset_left,hw.bd⟩).trans (e _ p w hw)
  have c : Continuous p.sectionF := continuous_const.clm_comp p.cextF
  have sub : MapsTo p.sectionF univ (stage S (k+(l+1)) k ∩ p.O) := fun z _ => p.sec_mem z
  have r := hz.send_to c.continuousOn sub
    (Q:=locus S k) (fun u _ n => mt (p.section_property u).2.mp n)
  refine ⟨?_,eval⟩
  rw [eval _ r,send_back c.continuousOn (p.cf.mono inter_subset_right)
    sub (fun t _ => p.sec_inverse t) hz.inside,v]

end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set Matrix
open scoped ComplexOrder
noncomputable section
namespace FrameRank

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {k p : ℕ}

def polar (Q : V → ℝ) (u v : V) :=
  ((Q (u+v) : ℂ) - Q (u-v)) - Complex.I * ((Q (u + Complex.I • v) : ℂ) - Q (u - Complex.I • v))

lemma polar_coord (u v : ℂ) :
    ((‖u+v‖^2:ℝ):ℂ) - ((‖u-v‖^2:ℝ):ℂ) -
      Complex.I * (((‖u + Complex.I * v‖^2:ℝ):ℂ) - ((‖u - Complex.I * v‖^2:ℝ):ℂ)) =
      4 * (star u * v) := by
  simp only [Complex.sq_norm,Complex.normSq_apply]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

lemma polar_factor {Q : V → ℝ} {B : V →ₗ[ℂ] Cn p} {a : ℝ}
    (e : ∀ v, Q v = a * ∑ i, ‖B v i‖ ^ 2) (u v) :
    polar Q u v = ((a:ℂ)*4) * ∑ i, star (B u i) * B v i := by
  simp only [polar,e,map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  calc
    _ = (a:ℂ) * (4 * (star (B u i) * B v i)) := by rw [← polar_coord]; ring
    _ = _ := by ring

variable (E : Cn k ≃L[ℂ] V)
def gram (Q : V → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => polar Q (E (Pi.single i 1)) (E (Pi.single j 1))

def lift (Q : V → ℝ) :=
  E.toContinuousLinearMap.comp (((gram E Q).toLin').toContinuousLinearMap.comp
    E.symm.toContinuousLinearMap)

lemma lift_eval (Q : V → ℝ) (v) : lift E Q v = E (gram E Q *ᵥ E.symm v) := rfl

lemma lift_cont : Continuous (lift E) := by
  have cg : Continuous (gram E) := by
    apply continuous_matrix
    intro i j
    simp only [gram,Matrix.of_apply,polar]
    fun_prop
  refine continuous_clm_apply.mpr ?_
  intro v
  simp only [lift_eval]
  exact E.continuous.comp (cg.matrix_mulVec continuous_const)

lemma gram_factor {Q : V → ℝ} {B : V →ₗ[ℂ] Cn p} {a : ℝ}
    (e : ∀ v, Q v = a * ∑ i, ‖B v i‖ ^ 2) :
    gram E Q = ((a:ℂ)*4) • ((LinearMap.toMatrix' (B.comp E.toLinearEquiv.toLinearMap))ᴴ *
      LinearMap.toMatrix' (B.comp E.toLinearEquiv.toLinearMap)) := by
  apply Matrix.ext
  intro i j
  rw [gram,Matrix.of_apply,polar_factor e,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  rfl

lemma lift_ker {Q : V → ℝ} {B : V →ₗ[ℂ] Cn p} {a : ℝ}
    (ha : 0 < a) (e : ∀ v, Q v = a * ∑ i, ‖B v i‖ ^ 2) (v) :
    lift E Q v = 0 ↔ B v = 0 := by
  have n : (a:ℂ)*4 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (by norm_num)
  rw [lift_eval,map_eq_zero_iff E E.injective,gram_factor E e,
    Matrix.smul_mulVec,smul_eq_zero,or_iff_right n,Matrix.conjTranspose_mul_self_mulVec_eq_zero,
    LinearMap.toMatrix'_mulVec]
  change B (E (E.symm v)) = 0 ↔ _
  rw [E.apply_symm_apply]

end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence PosForm LinkCap
noncomputable section
namespace FrameRank

variable {k l m n q j : ℕ} (E : Cn m ≃L[ℂ] PosForm.V n q)
  {S : PosForm.Param n (k+1) q}

lemma lift_rank {Q : PosForm.V n q → ℝ} {r : ℕ} (h : Q ∈ space n q r) :
    rank (lift E Q) = r := by
  obtain ⟨b,B,a,ha,d,e⟩ := h
  have eq : (lift E Q).toLinearMap.ker = B.ker := by
    ext v
    exact lift_ker E ha e v
  have t := (lift E Q).toLinearMap.finrank_range_add_finrank_ker
  rw [eq] at t
  exact (Nat.add_right_cancel (t.trans B.finrank_range_add_finrank_ker.symm)).trans d

lemma lift_regular {Q : PosForm.V n q → ℝ} {r : ℕ}
    (h : Q ∈ space n q r ∩ regular S) : lift E Q ∉ locus S.flip k := by
  obtain ⟨⟨b,B,a,ha,d,e⟩,reg⟩ := h
  have hk : ((lift E Q).comp S.flip).toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra n
    have f := (lift_ker E ha e (S.flip v)).mp hv
    apply reg v n
    simp [e,f]
  have t := ((lift E Q).comp S.flip).toLinearMap.finrank_range_add_finrank_ker
  rw [hk,finrank_bot,add_zero,finrank_fin_fun] at t
  exact (show ¬(k+1 ≤ k) from Nat.not_succ_le_self k) ∘ fun ne => t.ge.trans ne

lemma lift_vanish {r : ℕ} {F : Dual ℚ (Chain (j+1) (PosForm.V n q →L[ℂ] PosForm.V n q))}
    (hF : Incidence.form (stage S.flip r 0) (locus S.flip k) F) :
    LinkCap.vanish (j+1) (space n q r) (space n q r ∩ regular S) ≤
      (F.comp (send (lift E) (j+1))).ker := by
  have sub : MapsTo (lift E) (space n q r) (stage S.flip r 0) :=
    fun _ h => ⟨lift_rank E h,Nat.zero_le _⟩
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨w,hw,rfl⟩
    change F (send (lift E) (j+1) (boundary (j+1) w)) = 0
    rw [←send_bd (lift_cont E).continuousOn (show On (space n q r) w from hw)]
    exact hF _ (Van.bd ((show On (space n q r) w from hw).send_to
      (lift_cont E).continuousOn sub) _)
  · rintro z ⟨hz,_⟩
    exact hF _ (Van.off ((show On (space n q r ∩ regular S) z from hz).send_to
      (lift_cont E).continuousOn (fun _ h => lift_regular E h)) _)

theorem positive (h : Function.Injective S.flip) (l : ℕ) :
    ∃ (z : Chain (2*l+2) (Nt 1 (l+1))) (ψ : Dual ℚ (Chain (2*l+2) (Nt 1 (l+1))))
      (F : Dual ℚ (Chain (2*l+2) (PosForm.V n q →L[ℂ] PosForm.V n q))),
      Rel univ {0} z ∧ Incidence.form univ {0} ψ ∧ ψ z = 1 ∧
      Incidence.form (stage S.flip (k+(l+1)) 0) (locus S.flip k) F ∧
      LinkCap.vanish (2*l+2) (space n q (k+(l+1))) (space n q (k+(l+1)) ∩ regular S) ≤
        (F.comp (send (lift E) (2*l+2))).ker ∧
      ∀ (x) (p : Pivot S.flip x k (l+1) 1),
        F (send p.sectionF (2*l+2) z) = 1 ∧
        ∀ w, Rel (stage S.flip (k+(l+1)) k ∩ p.O) (locus S.flip k) w →
          F w = ψ (send p.f (2*l+2) w) := by
  obtain ⟨z,ψ,F,hz,hψ,d,hF,n⟩ := universal h (show finrank ℂ (Cn (k+1)) = k+1 from
    finrank_fin_fun ℂ) l
  exact ⟨z,ψ,F,hz,hψ,d,hF,lift_vanish E hF,n⟩
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence PosForm
noncomputable section
namespace FrameRank
variable {I V : Type} [Fintype I]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {m : I → ℕ} {l d n q : ℕ}

structure RowBundle (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (m : I → ℕ) (l : ℕ) where
  D : Cn (l+1) → V →L[ℂ] (I → ℂ)
  cont : Continuous D
  sur : ∀ z, z ≠ 0 → Function.Surjective (D z)
  hom : ∀ (a : ℂ) z v i, D (a • z) v i = a^(m i) * D z v i

namespace RowBundle
variable (P : RowBundle V m l)

def all (x : HSpace l) : V →L[ℂ] (I × Fin (l+1) → ℂ) :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i.1).comp (P.D (col x i.2))

def Q (x : HSpace l) (v : V) := ∑ i, ‖P.all x v i‖^2

lemma all_cont : Continuous P.all := by
  apply continuous_clm_apply.mpr
  intro v
  apply continuous_pi
  intro i
  change Continuous fun x => P.D (col x i.2) v i.1
  have c : Continuous (fun x : HSpace l => col x i.2) := by unfold col;fun_prop
  exact (continuous_apply _).comp ((P.cont.comp c).clm_apply continuous_const)

lemma contQ : Continuous P.Q := by
  apply continuous_pi
  intro v
  exact continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp (P.all_cont.clm_apply continuous_const)).norm.pow 2)

lemma all_kernel {z : Cn (l+1)} (nz : z ≠ 0) (v) :
    P.all (projPt z) v = 0 ↔ P.D z v = 0 := by
  let b := fun j => star (z j) / (∑ i, z i * star (z i))
  have e (j) : col (projPt z) j = b j • z := by
    ext i
    simp only [col,projPt,b,Pi.smul_apply,smul_eq_mul]
    ring
  constructor
  · obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp nz
    have nb : b j ≠ 0 := div_ne_zero (star_ne_zero.mpr hj) (BertiniGeometry.projPt_denom_ne_zero nz)
    intro h
    funext i
    have u : P.D (col (projPt z) j) v i = 0 := congrFun h (i,j)
    rw [e,P.hom] at u
    exact (mul_eq_zero.mp u).resolve_left (pow_ne_zero _ nb)
  intro h
  funext i
  change P.D (col (projPt z) i.2) v i.1 = 0
  rw [e,P.hom,h,Pi.zero_apply,mul_zero]

lemma present {z : Cn (l+1)} (nz : z ≠ 0) :
    ∃ (p : ℕ) (B : V →ₗ[ℂ] Cn p), (∀ v, B v = 0 ↔ P.D z v = 0) ∧
      finrank ℂ B.range = Fintype.card I ∧
      ∀ v, P.Q (projPt z) v = 1 * ∑ i, ‖B v i‖^2 := by
  let J := I × Fin (l+1)
  let e := (Fintype.equivFin J).symm
  let B := LinearMap.pi (fun i => (LinearMap.proj (e i)).comp (P.all (projPt z)).toLinearMap)
  have u (v) : B v = 0 ↔ P.D z v = 0 := by
    rw [← P.all_kernel nz]
    constructor
    · intro h
      funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact congrFun h i
    intro h
    funext i
    exact congrFun h (e i)
  have eq : B.ker = (P.D z).toLinearMap.ker := by
    apply Submodule.ext
    exact fun v => u v
  refine ⟨_,B,u,?_,?_⟩
  · have a := B.finrank_range_add_finrank_ker
    have b := (P.D z).toLinearMap.finrank_range_add_finrank_ker
    rw [eq] at a
    rw [LinearMap.range_eq_top.mpr (P.sur _ nz),finrank_top,finrank_pi] at b
    exact Nat.add_right_cancel (a.trans b.symm)
  intro v
  rw [one_mul]
  exact (Equiv.sum_comp e (fun j => ‖P.all (projPt z) v j‖^2)).symm

lemma kernel (E : Cn d ≃L[ℂ] V) {z : Cn (l+1)} (nz : z ≠ 0) (u v) :
    lift E (P.Q (projPt z)) u = lift E (P.Q (projPt z)) v ↔ P.D z u = P.D z v := by
  obtain ⟨b,B,e,r,h⟩ := P.present nz
  rw [← sub_eq_zero,← map_sub,lift_ker E zero_lt_one h,e,map_sub,sub_eq_zero]

lemma in_space (B : RowBundle (PosForm.V n q) m l) {z : Cn (l+1)} (nz : z ≠ 0) :
    B.Q (projPt z) ∈ space n q (Fintype.card I) := by
  obtain ⟨b,C,e,r,h⟩ := B.present nz
  exact ⟨b,C,1,zero_lt_one,r,h⟩

end RowBundle
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set
noncomputable section
namespace FrameRank
variable {I V T : Type} [DecidableEq I] [Fintype I]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {k l : ℕ} {S : T →L[ℂ] V} {A : V →L[ℂ] V}

def General (k : ℕ) (f : I → T →L[ℂ] ℂ) : Prop :=
  ∀ J : Finset I, k < J.card → ∀ v, (∀ i ∈ J, f i v = 0) → v = 0

variable {f : I → T →L[ℂ] ℂ} {J : Finset I}

lemma General.escape (h : General k f) (c : J.card = k) {v : T} (nv : v ≠ 0)
    (a : ∀ i ∈ J, f i v = 0) (j : I) (n : j ∉ J) : f j v ≠ 0 := by
  intro e
  apply nv
  apply h (insert j J) (by rw [Finset.card_insert_of_notMem n,c];omega)
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|m
  · exact e
  exact a i m

lemma General.regular (h : General k f) (dim : finrank ℂ T = k+1)
    (c : k < J.card) (ker : ∀ t, A (S t) = 0 → ∀ i ∈ J, f i t = 0) :
    A ∉ locus S k := by
  have h' : (A.comp S).toLinearMap.ker = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun v a => h _ c v (ker v a)
  have e := (A.comp S).toLinearMap.finrank_range_add_finrank_ker
  rw [h',finrank_bot,add_zero,dim] at e
  intro a
  exact Nat.not_succ_le_self k (e.ge.trans a)

lemma General.simple (h : General k f) (dim : finrank ℂ T = k+1)
    (c : J.card = k) {j : I} (nj : j ∉ J)
    (ker : ∀ t, A (S t) = 0 ↔ ∀ i ∈ J, f i t = 0) :
    rank (A.comp S) = k := by
  let M := (A.comp S).toLinearMap
  let N := LinearMap.pi (fun i : J => (f i.val).toLinearMap)
  have same : M.ker = N.ker := by
    apply Submodule.ext
    intro t
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change A (S t) = 0 ↔ N t = 0
    rw [ker]
    exact ⟨fun a => funext fun i => a i i.property,fun a i hi => congrFun a ⟨i,hi⟩⟩
  let L := (f j).toLinearMap.comp M.ker.subtype
  have ni : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply Subtype.ext
    by_contra n
    exact h.escape c (v:=v.val) n ((ker _).mp v.property) j nj hv
  have lower := LinearMap.finrank_le_finrank_of_injective (f:=L) ni
  rw [Module.finrank_self] at lower
  have a := M.finrank_range_add_finrank_ker
  have b := N.finrank_range_add_finrank_ker
  have e := Submodule.finrank_le N.range
  have d : finrank ℂ (J → ℂ) = k := by rw [finrank_pi,Fintype.card_coe,c]
  rw [d] at e
  rw [dim] at a b
  rw [← same] at b
  change finrank ℂ M.range = k
  omega
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set Matrix
noncomputable section
namespace FrameRank

variable {I : Type} [Fintype I] [DecidableEq I] {l : ℕ}

lemma general_exists (I : Type) [Fintype I] (l : ℕ) :
    ∃ f : I → Cn (l+1) →L[ℂ] ℂ, General l f := by
  let e := Fintype.equivFin I
  let p : I → ℂ := fun i => ((e i).val : ℂ)
  have pi : Function.Injective p := by
    intro i j a
    exact e.injective (Fin.ext (Nat.cast_injective a))
  let f : I → Cn (l+1) →L[ℂ] ℂ := fun i => ∑ a : Fin (l+1),
    p i ^ (a:ℕ) • (ContinuousLinearMap.proj a : Cn (l+1) →L[ℂ] ℂ)
  refine ⟨f,?_⟩
  intro J c v z
  obtain ⟨T,t,u⟩ := Finset.exists_subset_card_eq (show l+1 ≤ J.card from c)
  let a := (Finset.equivFinOfCardEq u).symm
  have inj : Function.Injective (fun i => p (a i)) :=
    fun _ _ g => a.injective (Subtype.ext (pi g))
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero inj
  intro i
  simpa [f,ContinuousLinearMap.sum_apply] using z _ (t (a i).property)

def Strong (l : ℕ) (f : I → Cn (l+1) →L[ℂ] ℂ) : Prop :=
  General l f ∧ ∃ g : Cn (l+1) →L[ℂ] ℂ, ∀ J : Finset I, J.card = l →
    ∀ v, (∀ i ∈ J, f i v = 0) → g v = 0 → v = 0

lemma strong_exists (I : Type) [DecidableEq I] [Fintype I] (l : ℕ) :
    ∃ f : I → Cn (l+1) →L[ℂ] ℂ, Strong l f := by
  obtain ⟨f,h⟩ := general_exists (Option I) l
  refine ⟨fun i => f (some i),?_,f none,?_⟩
  · intro J c v z
    refine h (J.image some) (by rw [Finset.card_image_of_injective _ (Option.some_injective I)];exact c)
      v ?_
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact z j hj
  intro J c v z g
  refine h (insert none (J.image some)) ?_ v ?_
  · rw [Finset.card_insert_of_notMem (by simp),Finset.card_image_of_injective _ (Option.some_injective I),c]
    exact Nat.lt_succ_self _
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|m
  · exact g
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
  exact z j hj

variable {f : I → Cn (l+1) →L[ℂ] ℂ} {J : Finset I}
lemma Strong.solution (h : Strong l f) (c : J.card = l) :
    ∃ v, v ≠ 0 ∧ ∀ i, f i v = 0 ↔ i ∈ J := by
  let M := LinearMap.pi (fun i : J => (f i.val).toLinearMap)
  have ni : ¬ Function.Injective M := by
    intro inj
    have e := LinearMap.finrank_le_finrank_of_injective (f:=M) inj
    rw [finrank_fin_fun,finrank_pi,Fintype.card_coe,c] at e
    omega
  obtain ⟨v,nv,hv⟩ : ∃ v, v ≠ 0 ∧ M v = 0 := by
    by_contra! g
    exact ni (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
      (fun v v0 => by_contra (fun n => g v n v0))))
  have z (i) (hi : i ∈ J) : f i v = 0 := congrFun hv ⟨i,hi⟩
  exact ⟨v,nv,fun i => ⟨fun e => by_contra (fun n => h.1.escape c nv z i n e),z i⟩⟩

lemma Strong.unique (h : Strong l f) (c : J.card = l) {z v : Cn (l+1)} (nz : z ≠ 0)
    (hz : ∀ i ∈ J, f i z = 0) (hv : ∀ i ∈ J, f i v = 0) :
    ∃ a : ℂ, v = a • z := by
  obtain ⟨g,s⟩ := h.2
  have ng : g z ≠ 0 := fun n => nz (s J c _ hz n)
  refine ⟨g v / g z,sub_eq_zero.mp (s J c _ ?_ ?_)⟩
  · intro i hi
    rw [map_sub,map_smul,hz i hi,hv i hi,smul_zero,sub_zero]
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ng,sub_self]

end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence Filter
open scoped Topology
noncomputable section
namespace Incidence
variable {E D : Type} [TopologicalSpace E] [T2Space E] [Zero E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  {X : Set E} {j : ℕ}

lemma finite_van {z : Chain (j+1) E} (hz : On X z) {A : Finset E}
    (h : ∀ x ∈ A, Van X {x} z) : Van X (A : Set E) z := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using Van.empty X z
  | @insert x A nx ih =>
    rw [Finset.coe_insert,← singleton_union]
    refine Van.union_of_triv isClosed_singleton A.finite_toSet.isClosed ?_ hz
      (h _ (Finset.mem_insert_self ..)) (ih fun y hy => h _ (Finset.mem_insert_of_mem hy))
    rw [singleton_inter_eq_empty.mpr nx]
    exact fun _ _ => Van.empty _ _

lemma finite_eval {z : Chain (j+1) E} (hz : On X z) {A : Finset E}
    (F : Dual ℚ (Chain (j+1) E)) (hf : ∀ u, On X u → Van X (A : Set E) u → F u = 0)
    (a : ∀ x ∈ A, ∃ v, On X v ∧ Van X {x} (z-v) ∧
       (∀ y ∈ A, y ≠ x → On {y}ᶜ v) ∧ F v = 1) : F z = (A.card : ℚ) := by
  classical
  choose! u hu eq avoid val using a
  have su := On.sum hu
  have h : Van X (A : Set E) (z - ∑ x ∈ A, u x) := by
    apply finite_van (hz.sub su)
    intro x hx
    have off : On {x}ᶜ (∑ y ∈ A.erase x, u y) := by
      apply On.sum
      intro y hy
      obtain ⟨n,b⟩ := Finset.mem_erase.mp hy
      exact avoid y b x hx (Ne.symm n)
    rw [← Finset.add_sum_erase _ _ hx,← sub_sub]
    exact (eq x hx).sub (Van.off off _)
  have e := hf _ (hz.sub su) h
  rw [map_sub,map_sum,sub_eq_zero] at e
  rw [e,Finset.sum_congr rfl val]
  simp

def Positive (X : Set E) (S : Set (Plate X D)) (q : Chain (j+1) D)
    (z : Chain (j+1) E) : Prop :=
  On X z ∧ IsCycle z ∧ ∀ w ∈ S, ∀ x ∈ w.dom, ∃ a, Stamp w x q a ∧ Van X {x} (z-a)

lemma positive (atlas : Atlas X (j+2)) (ck : IsCompact X) (ne : X.Nonempty)
    (S : Set (Plate X D)) (cov : ∀ x ∈ X, ∃ w ∈ S, x ∈ w.dom)
    (compat : ∀ w ∈ S, ∀ v ∈ S, ∀ x ∈ w.dom ∩ v.dom, CompatibleAt x w v)
    (z : Chain (j+2) D) (rel : Rel univ {0} z) :
    ∃ c, Positive X S z c := by
  classical
  obtain ⟨p,hp⟩ := ne
  have : Nonempty (Plate X D) := ⟨(cov p hp).choose⟩
  choose! W good hW using cov
  choose! A hA using fun x hx => Plate.choose_stamp (hW x hx) rel
  have fam : Family X X (0 : Chain (j+1) E) A := by
    intro x hx
    refine ⟨⟨(hA x hx).cycle.inside,?_⟩,?_⟩
    · rw [zero_sub]
      exact (hA x hx).cycle.bd.neg
    filter_upwards [(hA x hx).near,self_mem_nhdsWithin] with y hy gy
    exact hy.compare (hA y gy) (compat _ (good x hx) _ (good y gy) _ ⟨hy.center,hW y gy⟩)
  obtain ⟨c,hc,bd,eq⟩ := Family.compact atlas fam (On.zero X) ck Subset.rfl Subset.rfl
  rw [zero_sub] at bd
  have e' := bd.neg
  rw [neg_neg] at e'
  have e := hc.bd.both e'
  rw [inter_compl_self] at e
  refine ⟨c,hc,e.empty,?_⟩
  intro w hw x hx
  obtain ⟨a,ha⟩ := Plate.choose_stamp hx rel
  exact ⟨a,ha,(eq x hx.1).join ((hA x hx.1).compare ha
    (compat _ (good x hx.1) w hw x ⟨hW x hx.1,hx⟩))⟩
end Incidence
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence Filter
open scoped Topology
noncomputable section
namespace Incidence

variable {E B D : Type} [TopologicalSpace E] [T2Space E] [Zero E]
  [TopologicalSpace B] [Zero B] [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  {X U : Set E} {Y K : Set B} {j : ℕ}

lemma compose_send {f : E → B} {g : B → D} (df : ContinuousOn f X)
    (dg : ContinuousOn g Y) (sub : MapsTo f X Y) {c : Chain j E} (hc : On X c) :
    send g j (send f j c) = send (g ∘ f) j c := by
  apply WordPrism.agree ((send g j).comp (send f j)) _ c
  intro s hs
  rw [LinearMap.comp_apply,send_one,send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro x
  have h : ∀ t, sendSimplex f s t ∈ Y :=
    fun t => (send_eval df (hc s hs) t).symm ▸ sub (hc s hs t)
  rw [send_eval dg h,send_eval df (hc s hs),send_eval (dg.comp df sub) (hc s hs)]
  rfl

lemma stamp_eval {w : Plate X D} {x : E} {q : Chain (j+1) D} {a : Chain (j+1) E}
    (ha : Stamp w x q a)
    {L : E → D →L[ℂ] D} (op : IsOpen U) (hx : x ∈ U) (sub : X ∩ U ⊆ w.dom)
    (c : ContinuousOn L (X ∩ U)) (i : Function.Injective (L x)) {g : E → D}
    (eg : ∀ y ∈ X ∩ U, g y = L y (w.coords x y)) :
    ∃ v, Rel (X ∩ U) {x} v ∧ Van X {x} (a-v) ∧
      Van univ {0} (send g (j+1) v - q) := by
  have d := (w.cu x).mono sub
  obtain ⟨A,o,u,t⟩ := gauge (j:=j) d (K:={x})
    (fun y hy => w.inject _ ha.center y (sub hy)) c ⟨ha.center.1,hx⟩ i
  obtain ⟨v,hv,e⟩ := ha.cycle.localize (op.inter o) isClosed_singleton
    (singleton_subset_iff.mpr ⟨hx,u⟩)
  rw [← inter_assoc] at hv
  have r : Rel (X ∩ U) {x} v := ⟨hv.inside.mono inter_subset_left,hv.bd⟩
  refine ⟨v,r,e,?_⟩
  have hb := ha.refine (r.inside.mono sub) ⟨r.inside.mono inter_subset_left,r.bd⟩ e
  have eq : EqOn g (fun y => L y (w.coords x y)) (X ∩ U) := fun _ h => eg _ h
  have cg := (c.clm_apply d).congr eq
  rw [send_eq cg (c.clm_apply d) eq r.inside]
  exact (t _ hv).join hb.value

end Incidence
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence Filter
open scoped Topology
noncomputable section
namespace FrameRank
variable {E V T : Type} [TopologicalSpace E] [T2Space E] [Zero E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {k l s j : ℕ} {S : T →L[ℂ] V} {X : Set E} {W : Set (Plate X (Nt s l))}
  {A : E → V →L[ℂ] V} {D : Finset E}

def Spot (S : T →L[ℂ] V) (k : ℕ) (W : Set (Plate X (Nt s l))) (A : E → V →L[ℂ] V)
    (x : E) : Prop :=
  ∃ (w : Plate X (Nt s l)) (U : Set E) (p : Pivot S (A x) k l s)
      (L : E → Nt s l →L[ℂ] Nt s l), w ∈ W ∧ x ∈ w.dom ∧ IsOpen U ∧ x ∈ U ∧
    X ∩ U ⊆ w.dom ∧ MapsTo A (X ∩ U) p.O ∧
    ContinuousOn L (X ∩ U) ∧ Function.Injective (L x) ∧
    ∀ y ∈ X ∩ U, p.f (A y) = L y (w.coords x y)

lemma count_pos {z : Chain (j+1) E} {q : Chain (j+1) (Nt s l)} {ψ : Dual ℚ (Chain (j+1) (Nt s l))}
    {F : Dual ℚ (Chain (j+1) (V →L[ℂ] V))}
    (hz : Positive X W q z) (hψ : form univ {0} ψ) (unit : ψ q = 1)
    (hF : form (stage S (k+l) 0) (locus S k) F)
    (eval : ∀ x (p : Pivot S x k l s) c, Rel (stage S (k+l) k ∩ p.O) (locus S k) c →
      F c = ψ (send p.f (j+1) c))
    (ca : ContinuousOn A X) (r : ∀ x ∈ X, rank (A x) = k+l)
    (reg : ∀ x ∈ X, x ∉ D → A x ∉ locus S k) (spot : ∀ x ∈ D, Spot S k W A x) :
    F (send A (j+1) z) = (D.card : ℚ) := by
  classical
  refine finite_eval hz.1 (A:=D) (F.comp (send A (j+1))) ?_ ?_
  · intro u hu hv
    exact hF _ (hv.send_to hu ca (fun x h => ⟨r x h,Nat.zero_le _⟩) reg)
  intro x hx
  obtain ⟨w,U,p,L,hw,xw,o,xu,a,b,c,i,e⟩ := spot x hx
  obtain ⟨d,hd,g⟩ := hz.2.2 w hw x xw
  let B := ((D.erase x : Finset E) : Set E)ᶜ
  have sb : X ∩ (U ∩ B) ⊆ X ∩ U := inter_subset_inter Subset.rfl inter_subset_left
  have ob : IsOpen B := (D.erase x).finite_toSet.isClosed.isOpen_compl
  have xb : x ∈ B := Finset.notMem_erase _ _
  obtain ⟨v,hv,m,n⟩ := stamp_eval (g:=p.f ∘ A) hd (o.inter ob) ⟨xu,xb⟩ (sb.trans a)
    (c.mono sb) i (fun y h => e _ (sb h))
  refine ⟨v,hv.inside.mono inter_subset_left,g.join m,?_,?_⟩
  · intro y hy ne σ hs t he
    have f := (hv.inside σ hs t).2.2
    exact f (show σ t ∈ D.erase x from (show σ t = y from he).symm ▸ Finset.mem_erase.mpr ⟨ne,hy⟩)
  have sub : MapsTo A (X ∩ (U ∩ B)) p.O := fun _ h => b (sb h)
  have sub' : MapsTo A (X ∩ (U ∩ B)) (stage S (k+l) k ∩ p.O) :=
    fun y h => ⟨⟨r y h.1,p.lower (sub h)⟩,sub h⟩
  have cy := hv.send_to (ca.mono inter_subset_left) sub' (Q:=locus S k)
    (fun y h ny => reg y h.1 (fun hy => h.2.2 (Finset.mem_erase.mpr ⟨ny,hy⟩)))
  rw [LinearMap.comp_apply,eval _ p _ cy,compose_send (ca.mono inter_subset_left) p.cf sub hv.inside]
  exact (hψ.eq n).trans unit
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set
noncomputable section
namespace FrameRank
variable {E D W : Type} [TopologicalSpace E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

lemma local_inv {B : E → W →L[ℂ] D} {X : Set E} {x : E}
    (c : ContinuousOn B X) (h : x ∈ X) (i : Function.Injective (B x))
    (d : finrank ℂ W = finrank ℂ D) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ L : E → D →L[ℂ] W, ContinuousOn L (X ∩ U) ∧
        (∀ y ∈ X ∩ U, ∀ w, L y (B y w) = w) ∧ (∀ u, B x (L x u) = u) := by
  obtain ⟨J,hJ⟩ := left i
  let M := fun y => J.comp (B y)
  have cm : ContinuousOn M X := continuousOn_const.clm_comp c
  have eq : M x = 1 := ContinuousLinearMap.ext hJ
  have o : IsOpen {A : W →L[ℂ] W | IsUnit A} := Units.isOpen
  obtain ⟨U,op,e⟩ := continuousOn_iff'.mp cm _ o
  have u : x ∈ U := ((Set.ext_iff.mp e x).mp ⟨show IsUnit (M x) by rw [eq];exact isUnit_one,h⟩).1
  have hu (y) (a : y ∈ X ∩ U) : IsUnit (M y) :=
    ((Set.ext_iff.mp e y).mpr ⟨a.2,a.1⟩).1
  have ci : ContinuousOn (fun y => Ring.inverse (M y)) (X ∩ U) := by
    intro y hy
    have b : ContinuousAt Ring.inverse (M y) := by
      obtain ⟨v,g⟩ := hu y hy
      rw [← g]
      exact NormedRing.inverse_continuousAt v
    exact b.comp_continuousWithinAt ((cm.mono inter_subset_left) y hy)
  let L := fun y => (Ring.inverse (M y)).comp J
  have l (y) (a : y ∈ X ∩ U) (w) : L y (B y w) = w := by
    change (Ring.inverse (M y) * M y) w = w
    rw [Ring.inverse_mul_cancel _ (hu y a)]
    rfl
  refine ⟨U,op,u,L,ci.clm_comp continuousOn_const,l,?_⟩
  intro v
  have s : Function.Surjective (B x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(B x).toLinearMap) d).mp i
  obtain ⟨w,rfl⟩ := s v
  rw [l x ⟨h,u⟩]

lemma one_ext {F G : Cn 1 →L[ℂ] D} (h : F 1 = G 1) : F = G := by
  apply ContinuousLinearMap.ext
  intro v
  have e : v = v 0 • (1 : Cn 1) := by
    ext i
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    rw [Subsingleton.elim i 0]
  rw [e,map_smul,map_smul,h]
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence Filter
open scoped Topology
noncomputable section
namespace FrameRank
variable {E V T D : Type} [TopologicalSpace E] [T2Space E] [Zero E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  {k l : ℕ} {S : T →L[ℂ] V} {X : Set E} {W : Set (Plate X (Nt 1 l))}
  {A : E → V →L[ℂ] V} {x : E}

/-- A local presentation of the quotient suffices for computing intersection numbers.
The vanishing frame vector factors as chart coordinates times a varying map to the
quotient whose value at the center induces an isomorphism modulo the surviving frame. -/
lemma quotient_spot (p : Pivot S (A x) k l 1) {w : Plate X (Nt 1 l)}
    (hw : w ∈ W) (hx : x ∈ w.dom)
    (r : ∀ y ∈ X, rank (A y) = k+l) (ca : ContinuousOn A X)
    (dim : finrank ℂ D = k+l) {B : E → V →L[ℂ] D} (cb : ContinuousOn B w.dom)
    (ker : ∀ y ∈ w.dom, ∀ t u, A y t = A y u ↔ B y t = B y u)
    {N : E → Cn l →L[ℂ] D} (cn : ContinuousOn N w.dom)
    (eq : ∀ y ∈ w.dom, B y (S (p.b 1)) = N y (w.coords x y 1))
    (inj : ∀ t u, N x t = B x (S u) → t = 0) : Spot S k W A x := by
  let R := fun y => (B y).comp p.R
  have ib : Function.Injective (R x) :=
    fun u v h => p.inj p.mem ((ker _ hx _ _).mpr h)
  obtain ⟨U,o,hu,L,cl,left,right⟩ := local_inv (B:=R) (cb.clm_comp continuousOn_const) hx ib
    (by rw [finrank_prod,finrank_fin_fun,finrank_fin_fun,dim])
  obtain ⟨J,oj,e⟩ := continuousOn_iff'.mp ca _ p.op
  have xj : x ∈ J := ((Set.ext_iff.mp e x).mp ⟨p.mem,hx.1⟩).1
  let H := fun y => (ContinuousLinearMap.snd ℂ _ _).comp ((L y).comp (N y))
  let F := fun y => ContinuousLinearMap.compL ℂ (Cn 1) (Cn l) (Cn l) (H y)
  have cH : ContinuousOn H (w.dom ∩ U) :=
    continuousOn_const.clm_comp (cl.clm_comp (cn.mono inter_subset_left))
  have sub : X ∩ (w.V ∩ U ∩ J) ⊆ w.dom ∩ U := fun _ h => ⟨⟨h.1,h.2.1.1⟩,h.2.1.2⟩
  have into : MapsTo A (X ∩ (w.V ∩ U ∩ J)) p.O :=
    fun y hy => ((Set.ext_iff.mp e y).mpr ⟨hy.2.2,hy.1⟩).1
  refine ⟨w,_,p,F,hw,hx,(w.ov.inter o).inter oj,⟨⟨hx.2,hu⟩,xj⟩,
    sub.trans inter_subset_left,into,
    (ContinuousLinearMap.compL ℂ (Cn 1) (Cn l) (Cn l)).continuous.comp_continuousOn
      (cH.mono sub),?_,?_⟩
  · have ih : Function.Injective (H x) := by
      intro u v h
      have z : (L x (N x (u-v))).2 = 0 := by
        rw [map_sub,map_sub,Prod.snd_sub]
        exact sub_eq_zero.mpr h
      refine sub_eq_zero.mp (inj _ (p.a (L x (N x (u-v))).1) ?_)
      rw [p.lead,← z]
      exact (right _).symm
    intro M P h
    exact ContinuousLinearMap.ext (fun t => ih (DFunLike.congr_fun h t))
  intro y hy
  apply one_ext
  let v := S (p.b 1)
  have f : R y (p.G (A y) v) = B y v := (ker _ (sub hy).1 _ _).mp
    (DFunLike.congr_fun (p.reconstruct (into hy) (r y hy.1)) v)
  have g := left y (sub hy) (p.G (A y) v)
  rw [f,show B y v = _ from eq y (sub hy).1] at g
  exact congrArg Prod.snd g.symm
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence
noncomputable section
namespace FrameRank
variable {I E V T : Type} [DecidableEq I] [Fintype I]
  [TopologicalSpace E] [T2Space E] [Zero E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {k l : ℕ} {S : T →L[ℂ] V} {X : Set E} {W : Set (Plate X (Nt 1 l))}
  {A : E → V →L[ℂ] V} {x : E} {f : I → T →L[ℂ] ℂ} {J : Finset I}

lemma simple_spot [NeZero l] (hs : Function.Injective S) (dim : finrank ℂ T = k+1)
    (hf : General k f) (card : Fintype.card I = k+l) (c : J.card = k)
    {w : Plate X (Nt 1 l)} (hw : w ∈ W) (hx : x ∈ w.dom)
    (r : ∀ y ∈ X, rank (A y) = k+l) (ca : ContinuousOn A X)
    {B : E → V →L[ℂ] (I → ℂ)} (cb : ContinuousOn B w.dom)
    (ker : ∀ y ∈ w.dom, ∀ t u, A y t = A y u ↔ B y t = B y u)
    {scale : E → I → ℂ} (e : ∀ y ∈ w.dom, ∀ t i, B y (S t) i = scale y i * f i t)
    (live : ∀ i ∈ J, scale x i ≠ 0)
    (idx : I → Fin l) (onto : ∀ t, ∃ i ∉ J, idx i = t)
    {g : I → E → ℂ} (cg : ∀ i ∉ J, ContinuousOn (g i) w.dom)
    (ng : ∀ i ∉ J, g i x ≠ 0)
    (fac : ∀ i ∉ J, ∀ y ∈ w.dom, scale y i = g i y * w.coords x y 1 (idx i)) :
    Spot S k W A x := by
  have zero (i) (hi : i ∉ J) : scale x i = 0 := by
    simp [fac i hi _ hx,w.center]
  have K (t) : A x (S t) = 0 ↔ ∀ i ∈ J, f i t = 0 := by
    have u := ker x hx (S t) 0
    rw [map_zero,map_zero] at u
    rw [u]
    constructor
    · intro h i m
      have a := congrFun h i
      rw [e _ hx,Pi.zero_apply] at a
      exact (mul_eq_zero.mp a).resolve_left (live i m)
    intro h
    funext i
    rw [e _ hx,Pi.zero_apply]
    by_cases m : i ∈ J
    · rw [h _ m,mul_zero]
    rw [zero _ m,zero_mul]
  obtain ⟨j,nj,_⟩ := onto 0
  obtain ⟨p⟩ := pivot_exists hs (r x hx.1) (hf.simple dim c nj K) dim
  have one : p.b 1 ≠ 0 := by
    intro u
    have a := p.id 1
    rw [u,map_zero,map_zero] at a
    exact zero_ne_one a
  have z := (K (p.b 1)).mp (p.defect _)
  have nz := hf.escape c one z
  let N := fun y => ContinuousLinearMap.pi (fun i : I =>
    if i ∈ J then (0 : Cn l →L[ℂ] ℂ) else
      (g i y * f i (p.b 1)) • (ContinuousLinearMap.proj (idx i) : Cn l →L[ℂ] ℂ))
  have ev (y t i) : N y t i = if i ∈ J then 0 else g i y * f i (p.b 1) * t (idx i) := by
    by_cases h : i ∈ J <;> simp [N,h]
  refine quotient_spot p hw hx r ca (by rw [finrank_pi,card]) cb ker (N:=N) ?_ ?_ ?_
  · apply continuousOn_clm_apply.mpr
    intro t
    apply continuousOn_pi.mpr
    intro i
    by_cases m : i ∈ J
    · simp only [ev,if_pos m]; exact continuousOn_const
    simp only [ev,if_neg m]
    exact ((cg i m).mul continuousOn_const).mul continuousOn_const
  · intro y hy
    funext i
    rw [e _ hy,ev]
    by_cases m : i ∈ J
    · rw [if_pos m,z i m,mul_zero]
    rw [if_neg m,fac i m y hy]
    ring
  · intro u t h
    funext v
    obtain ⟨i,m,rfl⟩ := onto v
    have a := congrFun h i
    rw [ev,if_neg m,e _ hx,zero i m,zero_mul] at a
    exact (mul_eq_zero.mp a).resolve_left (mul_ne_zero (ng i m) (nz i m))
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence Filter
open scoped Topology
noncomputable section
namespace FrameRank
variable {l : ℕ}

def CP (l : ℕ) := {x : HSpace l | ∃ z : Cn (l+1), z ≠ 0 ∧ projPt z = x}

lemma cpcompact (l : ℕ) : IsCompact (CP l) := by
  apply projective_compact
  refine ⟨∅,by simp,?_⟩
  intro x
  simp [CP]

lemma cpnonempty (l : ℕ) : (CP l).Nonempty := ⟨_,1,one_ne_zero,rfl⟩

def unitvec (l : ℕ) : Nt 1 l ≃L[ℂ] Cn l := by
  let A : Nt 1 l →L[ℂ] Cn l := ContinuousLinearMap.apply ℂ (Cn l) (1 : Cn 1)
  have i : Function.Injective A := fun _ _ e => one_ext e
  have s := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=A.toLinearMap) (by rw [nt_complex,one_mul,finrank_fin_fun])).mp i
  exact ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr i)
    (LinearMap.range_eq_top.mpr s)
lemma unit_apply (v : Nt 1 l) : unitvec l v = v 1 := rfl

structure Affine (l : ℕ) where
  j : Fin (l+1)
  e : Cn (l+1) ≃L[ℂ] (ℂ × Nt 1 l)
  fst : ∀ z, (e z).1 = z j

def canon (i : Fin (l+1)) (M : Cn (l+1) →L[ℂ] Cn l)
    (h : ∀ v, v i = 0 → M v = 0 → v = 0) : Affine l := by
  let F := (ContinuousLinearMap.proj i : Cn (l+1) →L[ℂ] ℂ).prod
    ((unitvec l).symm.toContinuousLinearMap.comp M)
  have a : F.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v eq
    apply h v (congrArg Prod.fst eq)
    exact (unitvec l).symm.injective ((congrArg Prod.snd eq).trans (map_zero _).symm)
  have d : finrank ℂ (Cn (l+1)) = finrank ℂ (ℂ × Nt 1 l) := by
    rw [finrank_prod,nt_complex,finrank_fin_fun,Module.finrank_self];omega
  have s := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=F.toLinearMap) d).mp (LinearMap.ker_eq_bot.mp a)
  exact ⟨i,ContinuousLinearEquiv.ofBijective F a (LinearMap.range_eq_top.mpr s),fun _ => rfl⟩

lemma canon_snd (i : Fin (l+1)) (M : Cn (l+1) →L[ℂ] Cn l)
    (h : ∀ v, v i = 0 → M v = 0 → v = 0) (v) :
    ((canon i M h).e v).2 1 = M v := (unitvec l).apply_symm_apply (M v)

def standard (i : Fin (l+1)) : Affine l :=
  canon i (ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))) (by
    intro v h e
    funext t
    by_cases q : t = i
    · subst t; exact h
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq q
    exact congrFun e j)

namespace Affine
variable (a : Affine l)

def V := {x : HSpace l | x (a.j,a.j) ≠ 0}
def norm (x : HSpace l) : Cn (l+1) := fun i => x (i,a.j) / x (a.j,a.j)
def up (x : HSpace l) := (a.e (a.norm x)).2
def base (u : Nt 1 l) := a.e.symm (1,u)
def down (u : Nt 1 l) := projPt (a.base u)
lemma first (u) : a.base u a.j = 1 := by
  rw [←a.fst (a.base u),base,a.e.apply_symm_apply]
lemma ne (u) : a.base u ≠ 0 := fun h => one_ne_zero ((a.first u).symm.trans (congrFun h a.j))
lemma proj {z : Cn (l+1)} : projPt z ∈ a.V ↔ z a.j ≠ 0 :=
  ⟨fun h e => h (by simp [projPt,e]),diagonal_ne⟩
lemma normalize {z : Cn (l+1)} (h : z a.j ≠ 0) :
    a.norm (projPt z) = normalized a.j z := funext fun i => (normalized_val h i).symm
lemma project {x} (hx : x ∈ CP l ∩ a.V) : projPt (a.norm x) = x := by
  obtain ⟨⟨z,_,rfl⟩,h⟩ := hx
  rw [a.normalize (a.proj.mp h),normalized_proj (a.proj.mp h)]
lemma normal {x} (hx : x ∈ CP l ∩ a.V) : a.norm x a.j = 1 := div_self hx.2
lemma base_up {x} (hx : x ∈ CP l ∩ a.V) : a.base (a.up x) = a.norm x := by
  unfold base up
  rw [←a.normal hx,←a.fst (a.norm x),Prod.mk.eta,a.e.symm_apply_apply]
lemma dom (u) : a.down u ∈ CP l ∩ a.V :=
  ⟨⟨a.base u,a.ne u,rfl⟩,a.proj.mpr (by rw [a.first];exact one_ne_zero)⟩
lemma left {x} (hx : x ∈ CP l ∩ a.V) : a.down (a.up x) = x := by
  rw [down,a.base_up hx,a.project hx]
lemma right (u) : a.up (a.down u) = u := by
  rw [up,down,a.normalize (by rw [a.first];exact one_ne_zero),normalized,a.first,inv_one,one_smul,
    base,a.e.apply_symm_apply]
lemma cn : ContinuousOn a.norm (CP l ∩ a.V) := by
  apply continuousOn_pi.mpr
  intro i
  exact (continuous_apply _).continuousOn.div (continuous_apply _).continuousOn
    (fun _ h => h.2)
lemma db : Differentiable ℂ a.base := a.e.symm.differentiable.comp
    (differentiable_const _ |>.prodMk differentiable_id)
lemma cd : Continuous a.down :=
  continuous_iff_continuousAt.mpr fun u => (proj_diff (a.ne u)).continuousAt.comp
    a.db.continuous.continuousAt
def plate : Plate (CP l) (Nt 1 l) where
  V := a.V
  T := univ
  up := a.up
  down := a.down
  ov := isOpen_ne_fun (continuous_apply _) continuous_const
  ot := isOpen_univ
  df := continuous_snd.comp_continuousOn (a.e.continuous.comp_continuousOn a.cn)
  dg := a.cd.continuousOn
  ft := fun _ _ => trivial
  gt := fun _ _ => a.dom _
  left := fun _ => a.left
  right := fun _ _ => a.right _
end Affine
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence Filter
open scoped Topology
noncomputable section
namespace FrameRank
variable {l : ℕ}

namespace Affine
variable (a b : Affine l)

lemma around {u} (h : a.down u ∈ b.V) : ∀ᶠ y in 𝓝 u, a.down y ∈ b.V :=
  a.cd.continuousAt.eventually (b.plate.ov.eventually_mem h)

lemma diff {u} (h : a.down u ∈ b.V) : DifferentiableAt ℂ (b.up ∘ a.down) u := by
  have d := a.db u
  have c := ((differentiableAt_pi.mp d b.j).inv (b.proj.mp h)).smul d
  have g : DifferentiableAt ℂ (fun v => (b.e (normalized b.j (a.base v))).2) u :=
    differentiableAt_snd.comp _ (b.e.differentiableAt.comp _ c)
  apply g.congr_of_eventuallyEq
  filter_upwards [a.around b h] with v hv
  exact congrArg (fun z => (b.e z).2) (b.normalize (b.proj.mp hv))

lemma compat {x} (hx : x ∈ a.plate.dom) (hy : x ∈ b.plate.dom) :
    CompatibleAt x a.plate b.plate := by
  have p : a.down (a.up x) ∈ b.V := by rw [a.left hx];exact hy.2
  have q : b.down (b.up x) ∈ a.V := by rw [b.left hy];exact hx.2
  have d := (a.diff b p).hasFDerivAt
  have e := (b.diff a q).hasFDerivAt
  have z : (b.up ∘ a.down) (a.up x) = b.up x := congrArg b.up (a.left hx)
  have g : HasFDerivAt (a.up ∘ b.down) (fderiv ℂ (a.up ∘ b.down) (b.up x))
      ((b.up ∘ a.down) (a.up x)) := by rw [z]; exact e
  have id_eq : id =ᶠ[𝓝 (a.up x)] (a.up ∘ b.down) ∘ (b.up ∘ a.down) := by
    filter_upwards [a.around b p] with u hu
    simp only [Function.comp_apply,b.left (x:=a.down u) ⟨(a.dom u).1,hu⟩,a.right,id]
  have inv := ((g.comp _ d).congr_of_eventuallyEq id_eq).unique (hasFDerivAt_id _)
  refine ⟨_,d,?_⟩
  apply Function.LeftInverse.injective (g:=fderiv ℂ (a.up ∘ b.down) (b.up x))
  intro u
  exact congrArg (fun Q : Nt 1 l →L[ℂ] Nt 1 l => Q u) inv

def real (l : ℕ) : Nt 1 l ≃L[ℝ] (Fin (2*l) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [nt_real,one_mul,finrank_fin_fun])
def window : Window (CP l) (Fin (2*l) → ℝ) where
  O := a.V
  op := a.plate.ov
  f := real l ∘ a.up
  g := a.down ∘ (real l).symm
  df := (real l).continuous.comp_continuousOn a.plate.df
  dg := a.cd.comp (real l).symm.continuous
  hits := fun _ => a.dom _
  left := fun x hx => by simp only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,
    a.left hx]
  right := fun u => by simp only [Function.comp_apply,a.right,ContinuousLinearEquiv.apply_symm_apply]
end Affine

def affineFamily (l : ℕ) := Set.range (Affine.plate (l:=l))

lemma affine_cover {x} (hx : x ∈ CP l) : ∃ a : Affine l, x ∈ a.plate.dom := by
  obtain ⟨z,nz,rfl⟩ := hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  exact ⟨standard i,⟨_,nz,rfl⟩,diagonal_ne (show z i ≠ 0 from hi)⟩

lemma cp_atlas (l : ℕ) : Atlas (CP l) (2*l) := by
  intro x hx
  obtain ⟨a,h⟩ := affine_cover hx
  exact ⟨a.window,h⟩

lemma cp_positive {z : Chain (2*l+2) (Nt 1 (l+1))} (h : Rel univ {0} z) :
    ∃ c, Positive (CP (l+1)) (affineFamily (l+1)) z c := by
  refine Incidence.positive (cp_atlas _) (cpcompact _) (cpnonempty _) _ ?_ ?_ _ h
  · intro x hx
    obtain ⟨a,h⟩ := affine_cover hx
    exact ⟨a.plate,⟨_,rfl⟩,h⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ x hx
  exact a.compat b hx.1 hx.2

end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set Finset
noncomputable section
namespace FrameRank

variable {I : Type} [Fintype I] [DecidableEq I] {l : ℕ} {m : I → ℕ}

abbrev Leaves (m : I → ℕ) := Σ i, Fin (m i)
abbrev Select (m : I → ℕ) (J : Finset I) := ∀ i : J, Fin (m i.val)
abbrev Config (m : I → ℕ) (l : ℕ) := Σ J : powersetCard l (univ : Finset I), Select m J.val

def selected (J : Finset I) (a : Select m J) : Finset (Leaves m) :=
  Finset.univ.image (fun i : J => (⟨i.val,a i⟩ : Leaves m))

lemma card_selected (J : Finset I) (a : Select m J) : (selected J a).card = J.card := by
  unfold selected
  rw [Finset.card_image_of_injective,Finset.card_univ,Fintype.card_coe]
  exact fun _ _ e => Subtype.ext (congrArg Sigma.fst e)

lemma selected_iff {J : Finset I} (a : Select m J) {i : I} {j : Fin (m i)} :
    (⟨i,j⟩ : Leaves m) ∈ selected J a ↔ ∃ h : i ∈ J, a ⟨i,h⟩ = j := by
  constructor
  · intro h
    obtain ⟨⟨k,hk⟩,_,e⟩ := Finset.mem_image.mp h
    have f : k = i := congrArg Sigma.fst e
    subst k
    exact ⟨hk,eq_of_heq (Sigma.mk.inj e).2⟩
  rintro ⟨h,rfl⟩
  exact Finset.mem_image.mpr ⟨⟨i,h⟩,Finset.mem_univ _,rfl⟩

namespace Config
variable (c : Config m l)
def rows : Finset I := c.1.val
def sel : Select m (rows c) := c.2
def leaves : Finset (Leaves m) := selected (rows c) (sel c)
lemma card_rows : (rows c).card = l := (mem_powersetCard.mp c.1.property).2
lemma card_leaves : (leaves c).card = l := (card_selected _ _).trans (card_rows c)
lemma row_iff (i : I) : i ∈ rows c ↔ ∃ j, (⟨i,j⟩ : Leaves m) ∈ leaves c :=
  ⟨fun h => ⟨_,(selected_iff (sel c)).mpr ⟨h,rfl⟩⟩,fun ⟨_,h⟩ => ((selected_iff (sel c)).mp h).choose⟩

lemma inj : Function.Injective (leaves (l:=l) (m:=m)) := by
  intro a b e
  have eq : rows a = rows b := by
    ext i
    rw [row_iff,row_iff,e]
  obtain ⟨u,f⟩ := a
  obtain ⟨v,g⟩ := b
  have uv : u = v := Subtype.ext eq
  subst v
  have fg : f = g := by
    funext i
    have p : (⟨i.val,f i⟩ : Leaves m) ∈ selected u.val g := by
      change selected _ f = selected _ g at e
      rw [← e]
      exact (selected_iff f).mpr ⟨i.property,rfl⟩
    obtain ⟨_,h⟩ := (selected_iff g).mp p
    exact h.symm
  rw [fg]

lemma count : Fintype.card (Config m l) =
    ∑ J ∈ powersetCard l (univ : Finset I), ∏ i ∈ J, m i := by
  rw [Fintype.card_sigma]
  simp only [Select,Fintype.card_pi,Fintype.card_fin,Finset.prod_coe_sort]
  exact Finset.sum_attach (powersetCard l (univ : Finset I)) (fun J => ∏ i ∈ J, m i)
end Config
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence Finset
noncomputable section
namespace FrameRank
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} {l : ℕ}
  {f : Leaves m → Cn (l+1) →L[ℂ] ℂ}

def monomial (f : Leaves m → Cn (l+1) →L[ℂ] ℂ) (z : Cn (l+1)) (i : I) :=
  ∏ j, f ⟨i,j⟩ z

def zeros (f : Leaves m → Cn (l+1) →L[ℂ] ℂ) (z : Cn (l+1)) : Finset I :=
  univ.filter (fun i => monomial f z i = 0)

lemma zeros_iff {z : Cn (l+1)} {i : I} :
    i ∈ zeros f z ↔ ∃ j, f ⟨i,j⟩ z = 0 := by
  simp [zeros,monomial,Finset.prod_eq_zero_iff]

lemma choose_zero (z : Cn (l+1)) (f : Leaves m → Cn (l+1) →L[ℂ] ℂ) :
    ∃ a : Select m (zeros f z), ∀ i ∈ selected (zeros f z) a, f i z = 0 := by
  choose a h using (fun i : zeros f z => (zeros_iff.mp i.property))
  refine ⟨a,?_⟩
  intro i hi
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
  exact h t

lemma zeros_le (h : General l f) {z} (n : z ≠ 0) : (zeros f z).card ≤ l := by
  obtain ⟨a,e⟩ := choose_zero z f
  by_contra! g
  exact n (h _ (g.trans_eq (card_selected _ a).symm) z e)

namespace Strong
variable (h : Strong l f)

def rep (c : Config m l) : Cn (l+1) := (h.solution c.card_leaves).choose
def point (c : Config m l) : HSpace l := projPt (h.rep c)
lemma nonzero (c : Config m l) : h.rep c ≠ 0 := (h.solution c.card_leaves).choose_spec.1
lemma exactly (c : Config m l) (t) : f t (h.rep c) = 0 ↔ t ∈ c.leaves :=
  (h.solution c.card_leaves).choose_spec.2 _
lemma zeros_rep (c : Config m l) : zeros f (h.rep c) = c.rows := by
  ext i
  rw [zeros_iff,c.row_iff]
  exact exists_congr (fun _ => h.exactly c _)

lemma inj : Function.Injective h.point := by
  intro a b e
  obtain ⟨j,n⟩ := Function.ne_iff.mp (h.nonzero a)
  have p := normalized_eq (show h.rep a j ≠ 0 from n) e
  have n' := same_coord (show h.rep a j ≠ 0 from n) e
  apply Config.inj
  ext i
  have eq := congrArg (f i) p
  rw [normalized,normalized,map_smul,map_smul] at eq
  rw [← h.exactly,← h.exactly]
  have u : (h.rep a j)⁻¹ • f i (h.rep a) = 0 ↔ f i (h.rep a) = 0 := by
    rw [smul_eq_zero,or_iff_right (inv_ne_zero n)]
  have v : (h.rep b j)⁻¹ • f i (h.rep b) = 0 ↔ f i (h.rep b) = 0 := by
    rw [smul_eq_zero,or_iff_right (inv_ne_zero n')]
  rw [←u,←v,eq]

def points := Finset.univ.image h.point

lemma card_points : h.points.card = ∑ J ∈ powersetCard l (univ : Finset I), ∏ i ∈ J, m i := by
  rw [points,Finset.card_image_of_injective _ h.inj,Finset.card_univ,Config.count]

lemma few {z} (nz : z ≠ 0) (n : projPt z ∉ h.points) : (zeros f z).card < l := by
  apply lt_of_le_of_ne (zeros_le h.1 nz)
  intro eq
  obtain ⟨a,u⟩ := choose_zero z f
  let c : Config m l := ⟨⟨zeros f z,mem_powersetCard.mpr ⟨Finset.subset_univ _,eq⟩⟩,a⟩
  obtain ⟨b,e⟩ := h.unique c.card_leaves (h.nonzero c) (fun i hi => (h.exactly c i).mpr hi) u
  have nb : b ≠ 0 := fun t => nz (e.trans (by rw [t,zero_smul]))
  apply n
  exact mem_image.mpr ⟨c,mem_univ _,(BertiniGeometry.projPt_smul nb (h.rep c)).symm.trans (congrArg projPt e.symm)⟩
end Strong
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence
noncomputable section
namespace FrameRank
variable {I V T : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {m : I → ℕ} {l d n q : ℕ}

abbrev Block (I : Type) (l : ℕ) := I → ℂ × Cn (l+1)

def sections (f : Leaves m → Cn (l+1) →L[ℂ] ℂ) (z : Cn (l+1)) :
    Block I l →L[ℂ] (I → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    (monomial f z i • (ContinuousLinearMap.fst ℂ ℂ (Cn (l+1))) +
      ∑ j : Fin (l+1), z j ^ (m i) • ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.snd ℂ ℂ (Cn (l+1))))).comp (ContinuousLinearMap.proj i)

variable (f : Leaves m → Cn (l+1) →L[ℂ] ℂ)

lemma sections_eval (z v i) :
    sections f z v i = monomial f z i * (v i).1 +
      ∑ j : Fin (l+1), z j ^ (m i) * (v i).2 j := by
  simp only [sections,ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,
    smul_eq_mul] <;> rfl

lemma sections_cont : Continuous (sections f) := by
  apply continuous_clm_apply.mpr
  intro v
  apply continuous_pi
  intro i
  simp only [sections_eval,monomial]
  exact ((continuous_finsetProd _ (fun j _ => (f ⟨i,j⟩).continuous)).mul continuous_const).add
    (continuous_finsetSum _ (fun j _ => ((continuous_apply j).pow _).mul continuous_const))

lemma sections_sur {z : Cn (l+1)} (n : z ≠ 0) : Function.Surjective (sections f z) := by
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp n
  intro v
  refine ⟨fun i => (0,Pi.single j (v i / (z j ^ m i))),?_⟩
  funext i
  rw [sections_eval,mul_zero,zero_add,Finset.sum_eq_single j]
  · dsimp only; rw [Pi.single_eq_same,mul_div_cancel₀ _ (pow_ne_zero _ hj)]
  · intro b _ h
    dsimp only; rw [Pi.single_eq_of_ne h,mul_zero]
  simp

lemma sections_hom (a : ℂ) (z v i) :
    sections f (a • z) v i = a^(m i) * sections f z v i := by
  have e : monomial f (a • z) i = a^(m i) * monomial f z i := by
    simp [monomial,map_smul,Finset.prod_mul_distrib]
  rw [sections_eval,sections_eval,e,mul_add,Finset.mul_sum,mul_assoc]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [Pi.smul_apply,smul_eq_mul,mul_pow,mul_assoc])

def bundle (B : V →L[ℂ] Block I l) (s : Function.Surjective B) : RowBundle V m l where
  D z := (sections f z).comp B
  cont := (sections_cont f).clm_comp continuous_const
  sur _ n := (sections_sur f n).comp s
  hom a z v i := sections_hom f a z (B v) i

def test (g : I → T →L[ℂ] ℂ) (l : ℕ) : T →L[ℂ] Block I l :=
  ContinuousLinearMap.pi (fun i => (g i).prod (0 : T →L[ℂ] Cn (l+1)))

lemma bundle_eval {B : V →L[ℂ] Block I l} (s : Function.Surjective B)
    {g : I → T →L[ℂ] ℂ} {S : T →L[ℂ] V} (h : B.comp S = test g l) (z t i) :
    (bundle f B s).D z (S t) i = monomial f z i * g i t := by
  change sections f z ((B.comp S) t) i = _
  rw [h,sections_eval]
  simp [test]
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence Finset
noncomputable section
namespace FrameRank
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} {l : ℕ}
  {f : Leaves m → Cn (l+1) →L[ℂ] ℂ}

namespace Config
variable (c : Config m l)

def enum : c.leaves ≃ Fin l := Finset.equivFinOfCardEq c.card_leaves

def marked (i : I) (h : i ∈ c.rows) : c.leaves :=
  ⟨⟨i,c.sel ⟨i,h⟩⟩,(selected_iff c.sel).mpr ⟨h,rfl⟩⟩

def index [NeZero l] (i : I) := if h : i ∈ c.rows then c.enum (c.marked i h) else 0

lemma enum_index [NeZero l] {i} (h : i ∈ c.rows) :
    c.enum.symm (c.index i) = c.marked i h := by
  rw [index,dif_pos h,Equiv.symm_apply_apply]

lemma onto [NeZero l] (t : Fin l) : ∃ i ∉ c.rowsᶜ, c.index i = t := by
  obtain ⟨⟨⟨i,j⟩,u⟩,rfl⟩ := c.enum.surjective t
  obtain ⟨b,a⟩ := (selected_iff c.sel).mp u
  refine ⟨i,notMem_compl.mpr b,?_⟩
  rw [index,dif_pos b]
  exact congrArg c.enum (Subtype.ext (show (⟨i,c.sel ⟨i,b⟩⟩:Leaves m) = ⟨i,j⟩ by rw [a]))
end Config

namespace Strong
variable (h : Strong l f) (c : Config m l)

def chosen : Fin (l+1) := (Function.ne_iff.mp (h.nonzero c)).choose
lemma nchosen : h.rep c (h.chosen c) ≠ 0 := (Function.ne_iff.mp (h.nonzero c)).choose_spec

def pickmap (f : Leaves m → Cn (l+1) →L[ℂ] ℂ) (c : Config m l) : Cn (l+1) →L[ℂ] Cn l :=
  ContinuousLinearMap.pi (fun i => f (c.enum.symm i))

lemma pickker (z : Cn (l+1)) (e : z (h.chosen c) = (0:ℂ)) (a : pickmap f c z = 0) : z = 0 := by
  have u : ∀ i ∈ c.leaves, f i z = 0 := by
    intro i hi
    have eq := congrFun a (c.enum ⟨i,hi⟩)
    change f (c.enum.symm (c.enum ⟨i,hi⟩)) z = 0 at eq
    rwa [Equiv.symm_apply_apply] at eq
  obtain ⟨b,rfl⟩ := h.unique c.card_leaves (h.nonzero c) (fun i hi => (h.exactly c i).mpr hi) u
  rw [Pi.smul_apply,smul_eq_mul] at e
  rw [(mul_eq_zero.mp e).resolve_right (h.nchosen c),zero_smul]

def chart := canon (h.chosen c) (pickmap f c) (h.pickker c)

lemma center : h.point c ∈ (h.chart c).plate.dom :=
  ⟨⟨_,h.nonzero c,rfl⟩,diagonal_ne (h.nchosen c)⟩

lemma center_iff (i) : f i ((h.chart c).norm (h.point c)) = 0 ↔ i ∈ c.leaves := by
  rw [point,(h.chart c).normalize (show h.rep c (h.chart c).j ≠ 0 from h.nchosen c),
    normalized,map_smul,smul_eq_zero,or_iff_right (inv_ne_zero (show h.rep c (h.chart c).j ≠ 0 from h.nchosen c))]
  exact h.exactly c _

lemma val (x) (j : Fin l) :
    (h.chart c).plate.up x 1 j = f (c.enum.symm j) ((h.chart c).norm x) :=
  congrFun (canon_snd _ _ (h.pickker c) ((h.chart c).norm x)) j

lemma value (x) (j : Fin l) :
    (h.chart c).plate.coords (h.point c) x 1 j = f (c.enum.symm j) ((h.chart c).norm x) := by
  change (h.chart c).plate.up x 1 j - (h.chart c).plate.up (h.point c) 1 j = _
  rw [h.val,h.val,(h.center_iff c _).mpr (c.enum.symm j).property,sub_zero]

lemma live (i) (hi : i ∈ c.rowsᶜ) : monomial f ((h.chart c).norm (h.point c)) i ≠ 0 := by
  intro e
  obtain ⟨j,p⟩ := (Finset.prod_eq_zero_iff.mp e)
  exact mem_compl.mp hi ((c.row_iff _).mpr ⟨j,(h.center_iff c _).mp p.2⟩)
end Strong
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence Finset
noncomputable section
namespace FrameRank
variable {I : Type} [Fintype I] [DecidableEq I] {m : I → ℕ} {l : ℕ}
  {f : Leaves m → Cn (l+1) →L[ℂ] ℂ}

namespace Strong
variable (h : Strong l f) (c : Config m l)

def extra (i : I) (x : HSpace l) := if a : i ∈ c.rows then
  ∏ j ∈ Finset.univ.erase (c.sel ⟨i,a⟩), f ⟨i,j⟩ ((h.chart c).norm x) else (0:ℂ)

lemma extra_cont (i) (n : i ∉ c.rowsᶜ) : ContinuousOn (h.extra c i) (h.chart c).plate.dom := by
  have e := notMem_compl.mp n
  unfold extra
  simp only [dif_pos e]
  exact continuousOn_finsetProd _ fun j _ =>
    (f ⟨i,j⟩).continuous.comp_continuousOn (h.chart c).cn

lemma extra_ne (i) (n : i ∉ c.rowsᶜ) : h.extra c i (h.point c) ≠ 0 := by
  have e := notMem_compl.mp n
  rw [extra,dif_pos e]
  apply Finset.prod_ne_zero_iff.mpr
  intro j a g
  obtain ⟨_,u⟩ := (selected_iff c.sel).mp ((h.center_iff c _).mp g)
  exact (Finset.mem_erase.mp a).1 u.symm

lemma extra_factor [NeZero l] (i) (n : i ∉ c.rowsᶜ) (x) :
    monomial f ((h.chart c).norm x) i =
      h.extra c i x * (h.chart c).plate.coords (h.point c) x 1 (c.index i) := by
  have e := notMem_compl.mp n
  rw [extra,dif_pos e,h.value,c.enum_index e]
  exact (Finset.prod_erase_mul _ (fun j => f ⟨i,j⟩ ((h.chart c).norm x)) (mem_univ _)).symm
end Strong

variable {V T : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {k : ℕ} {S : T →L[ℂ] V} {g : I → T →L[ℂ] ℂ} {A : HSpace l → V →L[ℂ] V}

structure SplitModel (S : T →L[ℂ] V) (k : ℕ) (g : I → T →L[ℂ] ℂ)
    (f : Leaves m → Cn (l+1) →L[ℂ] ℂ) (A : HSpace l → V →L[ℂ] V) : Prop where
  inj : Function.Injective S
  dim : finrank ℂ T = k+1
  card : Fintype.card I = k+l
  gen : General k g
  strong : Strong l f
  cont : ContinuousOn A (CP l)
  rank_eq : ∀ x ∈ CP l, rank (A x) = k+l
  split : ∀ a : Affine l, ∃ B : HSpace l → V →L[ℂ] (I → ℂ), ContinuousOn B a.plate.dom ∧
    (∀ y ∈ a.plate.dom, ∀ t u, A y t = A y u ↔ B y t = B y u) ∧
    ∀ y ∈ a.plate.dom, ∀ t i, B y (S t) i = monomial f (a.norm y) i * g i t

namespace SplitModel
variable (M : SplitModel S k g f A)

lemma simple [NeZero l] : ∀ x ∈ M.strong.points, Spot S k (affineFamily l) A x := by
  intro x hx
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
  let h := M.strong
  obtain ⟨B,cb,ker,e⟩ := M.split (h.chart c)
  have d : c.rowsᶜ.card = k := by
    rw [Finset.card_compl,M.card,c.card_rows];omega
  exact simple_spot M.inj M.dim M.gen M.card d ⟨h.chart c,rfl⟩ (h.center c) M.rank_eq M.cont
    cb ker e (h.live c) c.index c.onto (h.extra_cont c) (h.extra_ne c)
    (fun i n x _ => h.extra_factor c i n x)

lemma regular (x) (hx : x ∈ CP l) (n : x ∉ M.strong.points) : A x ∉ locus S k := by
  obtain ⟨a,ha⟩ := affine_cover hx
  have p := M.strong.few (z:=a.norm x) (by
    intro e
    exact one_ne_zero ((a.normal ha).symm.trans (congrFun e a.j))) (by rwa [a.project ha])
  obtain ⟨B,cb,ker,e⟩ := M.split a
  apply M.gen.regular M.dim (J:=(zeros f (a.norm x))ᶜ)
    (by rw [Finset.card_compl,M.card];omega)
  intro t u i hi
  have b := (ker x ha (S t) 0).mp (u.trans (map_zero _).symm)
  have q := congrFun b i
  rw [e x ha,map_zero,Pi.zero_apply] at q
  exact (mul_eq_zero.mp q).resolve_left
    (fun eq => Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨mem_univ _,eq⟩))

include M in
lemma count [NeZero l] {j : ℕ}
    {z : Chain (j+1) (HSpace l)} {q : Chain (j+1) (Nt 1 l)}
    {ψ : Dual ℚ (Chain (j+1) (Nt 1 l))} {F : Dual ℚ (Chain (j+1) (V →L[ℂ] V))}
    (hz : Positive (CP l) (affineFamily l) q z) (hψ : form Set.univ {0} ψ) (unit : ψ q = 1)
    (hF : form (stage S (k+l) 0) (locus S k) F)
    (eval : ∀ x (p : Pivot S x k l 1) c, Rel (stage S (k+l) k ∩ p.O) (locus S k) c →
      F c = ψ (send p.f (j+1) c)) :
    F (send A (j+1) z) = ∑ J ∈ powersetCard l (Finset.univ : Finset I), ∏ i ∈ J, (m i : ℚ) := by
  rw [count_pos hz hψ unit hF eval M.cont M.rank_eq M.regular M.simple,M.strong.card_points]
  push_cast <;> rfl
end SplitModel
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence
noncomputable section
namespace FrameRank
variable {I J V T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
  {m : I → ℕ} {l d n q k : ℕ}

lemma test_inj [NeZero l] {g : I → T →L[ℂ] ℂ} (h : General k g)
    (card : Fintype.card I = k+l) : Function.Injective (test g l) := by
  intro u v e
  have p := NeZero.ne l
  refine sub_eq_zero.mp (h Finset.univ (by rw [Finset.card_univ,card];omega) _ ?_)
  intro i _
  rw [map_sub,sub_eq_zero]
  exact congrArg Prod.fst (congrFun e i)

lemma frame_choose [NeZero l] {g : I → Cn (k+1) →L[ℂ] ℂ} (h : General k g)
    (card : Fintype.card I = k+l)
    (g' : J → Cn (k+1) →L[ℂ] ℂ)
    {B : PosForm.V n q →L[ℂ] Block I l} {C : PosForm.V n q →L[ℂ] Block J l}
    (sur : Function.Surjective (B.prod C)) :
    ∃ S : PosForm.Param n (k+1) q, Function.Injective S.flip ∧
      B.comp S.flip = test g l ∧ C.comp S.flip = test g' l := by
  obtain ⟨R,e⟩ := FrameRank.right sur
  let A := (test g l).prod (test g' l)
  let S := R.comp A
  have a : B.comp S = test g l :=
    ContinuousLinearMap.ext (fun t => congrArg Prod.fst (e (A t)))
  have b : C.comp S = test g' l :=
    ContinuousLinearMap.ext (fun t => congrArg Prod.snd (e (A t)))
  refine ⟨S.flip,?_,a,b⟩
  intro u v uv
  apply test_inj h card
  rw [←a]
  exact congrArg B uv

abbrev model (B : RowBundle (PosForm.V n q) m l) :
    C(HSpace l,PosForm.V n q → ℝ) := ⟨B.Q,B.contQ⟩

lemma split_of_bundle (B : RowBundle (PosForm.V n q) m l) (E : Cn d ≃L[ℂ] PosForm.V n q)
    {S : PosForm.Param n (k+1) q} (h : Function.Injective S.flip)
    {g : I → Cn (k+1) →L[ℂ] ℂ} (hg : General k g)
    {f : Leaves m → Cn (l+1) →L[ℂ] ℂ} (hf : Strong l f)
    (card : Fintype.card I = k+l)
    (e : ∀ z t i, B.D z (S.flip t) i = monomial f z i * g i t) :
    SplitModel S.flip k g f (lift E ∘ B.Q) := by
  refine ⟨h,finrank_fin_fun ℂ,card,hg,hf,((lift_cont E).comp B.contQ).continuousOn,?_,?_⟩
  · rintro x ⟨z,nz,rfl⟩
    exact (lift_rank E (B.in_space nz)).trans card
  intro a
  refine ⟨B.D ∘ a.norm,B.cont.comp_continuousOn a.cn,?_,fun y _ => e (a.norm y)⟩
  intro y hy t u
  have n : a.norm y ≠ 0 := fun h => one_ne_zero ((a.normal hy).symm.trans (congrFun h a.j))
  have k := B.kernel E n t u
  rw [a.project hy] at k
  exact k

lemma send_act {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [Zero Z]
    {j : ℕ} (f : C(Y,Z)) (z : Chain j Y) : send f j z = HodgeMove.act j f z := by
  apply WordPrism.agree _ _ z
  intro s _
  rw [send_one,HodgeMove.act_one]
  congr 1
  apply ContinuousMap.ext
  intro x
  exact send_eval f.continuous.continuousOn (s:=s) (X:=univ) (fun _ => trivial) x
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence HodgeMove PosForm LinkCap
noncomputable section
namespace FrameRank
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {m : I → ℕ} {u : J → ℕ} {l n q k : ℕ}

theorem split_detect
    {B : PosForm.V n q →L[ℂ] Block I (l+1)} {C : PosForm.V n q →L[ℂ] Block J (l+1)}
    (b : Function.Surjective B) (c : Function.Surjective C) (sur : Function.Surjective (B.prod C))
    (card : Fintype.card I = k+(l+1)) (card' : Fintype.card J = k+(l+1))
    {f : Leaves m → Cn (l+2) →L[ℂ] ℂ} (hf : Strong (l+1) f)
    {f' : Leaves u → Cn (l+2) →L[ℂ] ℂ} (hf' : Strong (l+1) f')
    (neq : KoszulDegree.count (fun i => (m i:ℚ)) (l+1) ≠
      KoszulDegree.count (fun i => (u i:ℚ)) (l+1)) :
    ∃ (S : Param n (k+1) q) (z : Chain (2*l+2) (HSpace (l+1))),
      Function.Injective S.flip ∧ On (CP (l+1)) z ∧ IsCycle z ∧
      act (2*l+2) (model (bundle f B b)) z - act (2*l+2) (model (bundle f' C c)) z ∉
        vanish (2*l+2) (space n q (k+(l+1))) (space n q (k+(l+1)) ∩ regular S) := by
  let E : Cn (finrank ℂ (PosForm.V n q)) ≃L[ℂ] PosForm.V n q :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℂ)
  obtain ⟨g,hg⟩ := general_exists I k
  obtain ⟨g',hg'⟩ := general_exists J k
  obtain ⟨S,h,sg,sg'⟩ := frame_choose hg card g' sur
  obtain ⟨a,ψ,F,ha,hψ,d,hF,kill,charts⟩ := positive E h l
  obtain ⟨z,hz⟩ := cp_positive ha
  refine ⟨S,z,h,hz.1,hz.2.1,?_⟩
  let P := bundle f B b
  let Q := bundle f' C c
  have e := split_of_bundle P E h hg hf card (bundle_eval f b sg)
  have e' := split_of_bundle Q E h hg' hf' card' (bundle_eval f' c sg')
  have p := e.count hz hψ d hF (fun x r => (charts x r).2)
  have p' := e'.count hz hψ d hF (fun x r => (charts x r).2)
  intro bad
  have a := kill bad
  change F (send (lift E) (2*l+2) (act _ (model P) z - act _ (model Q) z)) = 0 at a
  rw [←send_act,←send_act,map_sub,map_sub,sub_eq_zero] at a
  have a₁ := compose_send (f:=P.Q) (g:=lift E) P.contQ.continuousOn (lift_cont E).continuousOn (fun _ _ => mem_univ _) hz.1
  have a₂ := compose_send (f:=Q.Q) (g:=lift E) Q.contQ.continuousOn (lift_cont E).continuousOn (fun _ _ => mem_univ _) hz.1
  exact neq (p.symm.trans ((congrArg F a₁.symm).trans (a.trans ((congrArg F a₂).trans p'))))

def weights (b l : ℕ) (s : ℤ) (m : I → ℕ) : KoszulDegree.Rows l s ⊕ I → ℕ :=
  Sum.elim (fun i => b+i.1.val) m

lemma koszul_neq (b l : ℕ) (m : I → ℕ) :
    KoszulDegree.count (fun i => (weights b (l+1) 1 m i:ℚ)) (l+1) ≠
      KoszulDegree.count (fun i => (weights b (l+1) (-1) m i:ℚ)) (l+1) := by
  have e (s : ℤ) : (fun i => (weights b (l+1) s m i:ℚ)) =
      Sum.elim (KoszulDegree.weight ((b:ℚ) + (l+1)) (l+1) s) (fun i => (m i:ℚ)) := by
    funext i
    cases i <;> simp [weights,KoszulDegree.weight]
  rw [e,e,← sub_ne_zero,KoszulDegree.koszul_padded _ _ (by omega)]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
end FrameRank
end
end

section
open Module Matrix
noncomputable section
namespace FrameRank.Bott
variable {I : Type} [Fintype I] [DecidableEq I] {c : ℕ} (P : Bott I c)

def lifts (m n : I → ℕ) := Sum.elim (fun i => m i+1) n

lemma inl (m n : I → ℕ) (a : ℂ) (v : I ⊕ I → ℂ) :
    grade (lifts m n) a v ∘ Sum.inl = a • grade m a (v ∘ Sum.inl) := by
  funext i
  simp [grade,lifts,pow_succ]
  ring

lemma inr (m n : I → ℕ) (a : ℂ) (v : I ⊕ I → ℂ) :
    grade (lifts m n) a v ∘ Sum.inr = grade n a (v ∘ Sum.inr) := rfl

lemma degplus (a : ℂ) (h : a ≠ 0) (x : Pair (c+1)) (v : I ⊕ I → ℂ) :
    P.plus (scale a x) *ᵥ grade (lifts P.m P.n) a v = grade (lifts P.n P.m) a (P.plus x *ᵥ v) := by
  rw [P.plus_eval,P.plus_eval,inl,inr,mulVec_smul,scale_tail,P.degU _ h,P.degW _ h]
  funext i
  cases i <;> simp [scale,grade,lifts,pow_succ] <;> field_simp <;> ring

lemma degminus (a : ℂ) (h : a ≠ 0) (x : Pair (c+1)) (v : I ⊕ I → ℂ) :
    P.minus (scale a x) *ᵥ grade (lifts P.n P.m) a v = grade (lifts P.m P.n) a (P.minus x *ᵥ v) := by
  rw [P.minus_eval,P.minus_eval,inl,inr,mulVec_smul,scale_tail,P.degW _ h,P.degU _ h]
  funext i
  cases i <;> simp [scale,grade,lifts,pow_succ] <;> field_simp <;> ring

lemma step_moments (b : ℚ) (j : ℕ) :
    (∑ i, (b+lifts P.m P.n i)^j) - (∑ i, (b+lifts P.n P.m i)^j) =
    (fwdDiff (1:ℚ))^[c+1] (fun t => t^j) b := by
  rw [Function.iterate_succ_apply',fwdDiff,← P.moments,← P.moments]
  simp only [Fintype.sum_sum_type,lifts,Sum.elim_inl,Sum.elim_inr,Nat.cast_add,Nat.cast_one,
    show ∀ a : ℚ, b+(a+1) = b+1+a from fun _ => by ring]
  abel

def step : Bott (I ⊕ I) (c+1) :=
  ⟨lifts P.m P.n,lifts P.n P.m,P.plus,P.minus,P.cplus,P.cminus,P.invplus,P.invminus,
    P.degplus,P.degminus,P.step_moments⟩

theorem exists_bott (c : ℕ) :
    ∃ (I : Type) (i : Fintype I), Fintype.card I = 2^c ∧ Nonempty (Bott I (c+1)) := by
  induction c with
  | zero => exact ⟨Unit,inferInstance,by simp,⟨first⟩⟩
  | succ c ih =>
    obtain ⟨I,i,d,⟨P⟩⟩ := ih
    classical
    exact ⟨I ⊕ I,inferInstance,by rw [Fintype.card_sum,d,pow_succ,Nat.mul_two],⟨P.step⟩⟩

end FrameRank.Bott
end
end

section
open Module Matrix
noncomputable section
namespace FrameRank.Bott
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c : ℕ} (P : Bott I c)

def block (M : Matrix I I ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  fromBlocks M 0 0 1

lemma block_eval (M : Matrix I I ℂ) (v : I ⊕ J → ℂ) :
    block M *ᵥ v = Sum.elim (M *ᵥ (v ∘ Sum.inl)) (v ∘ Sum.inr) := by
  simp [block,fromBlocks_mulVec]

def pad (m : J → ℕ) : Bott (I ⊕ J) c where
  m := Sum.elim P.m m
  n := Sum.elim P.n m
  U x := fromBlocks (P.U x) 0 0 (pair x • 1)
  W x := block (P.W x)
  contU := by
    have a := P.contU
    have b : Continuous (pair (c:=c)) := by unfold pair;fun_prop
    apply continuous_matrix
    intro i j
    cases i <;> cases j <;> simp <;> fun_prop
  contW := by
    have a := P.contW
    apply continuous_matrix
    intro i j
    cases i <;> cases j <;> simp [block] <;> fun_prop
  invU x v := by
    rw [block_eval,fromBlocks_mulVec]
    simp only [zero_mulVec,add_zero,zero_add,smul_mulVec,one_mulVec,
      Sum.elim_comp_inl,Sum.elim_comp_inr,P.invU]
    funext i
    cases i <;> rfl
  invW x v := by
    rw [fromBlocks_mulVec,block_eval]
    simp only [zero_mulVec,add_zero,zero_add,smul_mulVec,one_mulVec,
      Sum.elim_comp_inl,Sum.elim_comp_inr,P.invW]
    funext i
    cases i <;> rfl
  degU a ha x v := by
    have e : pair (scale a x) = pair x := by
      unfold pair scale
      exact Finset.sum_congr rfl fun i _ => by simp;field_simp
    rw [fromBlocks_mulVec,fromBlocks_mulVec,e]
    simp only [zero_mulVec,add_zero,zero_add,smul_mulVec,one_mulVec]
    funext i
    cases i with
    | inl i => exact congrFun (P.degU a ha x (v ∘ Sum.inl)) i
    | inr i => simp [grade,mul_left_comm]
  degW a ha x v := by
    rw [block_eval,block_eval]
    funext i
    cases i with
    | inl i => exact congrFun (P.degW a ha x (v ∘ Sum.inl)) i
    | inr i => rfl
  moments b j := by simp [Fintype.sum_sum_type,P.moments]

lemma different (h : 0 < c) :
    KoszulDegree.count (fun i => (P.m i:ℚ)) c ≠ KoszulDegree.count (fun i => (P.n i:ℚ)) c := by
  have d (j) : KoszulDegree.moment (fun i => (P.m i:ℚ)) j -
      KoszulDegree.moment (fun i => (P.n i:ℚ)) j =
      (fwdDiff (1:ℚ))^[c] (fun t => t^j) 0 := by
    simpa only [zero_add,KoszulDegree.moment] using P.moments 0 j
  have e := KoszulDegree.diff (fun i => (P.m i:ℚ)) (fun i => (P.n i:ℚ)) c h (by
    intro i _ lt
    rw [← sub_eq_zero,d,fwdDiff_iter_pow_eq_zero_of_lt lt]
    rfl)
  rw [d,fwdDiff_iter_eq_factorial] at e
  intro eq
  rw [eq,sub_self,mul_zero] at e
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) e
end FrameRank.Bott
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm
noncomputable section
namespace FrameRank
variable {I V : Type} [Fintype I]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {m : I → ℕ} {l : ℕ}

def den (z : Cn (l+1)) := ∑ i, z i * star (z i)
def dual (z : Cn (l+1)) (i : Fin (l+1)) := star (z i) / den z
lemma den_nonzero {z : Cn (l+1)} (hz : z ≠ 0) : den z ≠ 0 :=
  BertiniGeometry.projPt_denom_ne_zero hz
lemma col_dual (z : Cn (l+1)) (i) : col (projPt z) i = dual z i • z := by
  ext j
  simp only [col,projPt,dual,den,Pi.smul_apply,smul_eq_mul]
  ring
lemma dual_cont (i : Fin (l+1)) : ContinuousOn (fun z : Cn (l+1) => dual z i) {0}ᶜ := by
  have d : Continuous (den (l:=l)) := by unfold den;fun_prop
  exact (continuous_apply i).star.continuousOn.div d.continuousOn (fun _ h => den_nonzero h)
lemma dual_scale (z : Cn (l+1)) (i) {a : ℂ} (n : a ≠ 0) :
    dual (a • z) i = a⁻¹ * dual z i := by
  have e : den (a • z) = a * star a * den z := by
    rw [den,den,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.smul_apply,smul_eq_mul,star_mul]
    ring
  rw [dual,dual,e,Pi.smul_apply,smul_eq_mul,star_mul]
  have na := star_ne_zero.mpr n
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

def encode (m : I → ℕ) (z : Cn (l+1)) : (I → ℂ) →L[ℂ] (I × Fin (l+1) → ℂ) :=
  ContinuousLinearMap.pi fun i => dual z i.2 ^ (m i.1) • (ContinuousLinearMap.proj i.1)
lemma encode_val (z : Cn (l+1)) (v i) :
    encode m z v i = dual z i.2 ^ (m i.1) * v i.1 := rfl

lemma encode_inj (m : I → ℕ) {z : Cn (l+1)} (h : z ≠ 0) :
    Function.Injective (encode m z) := by
  obtain ⟨j,p⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp h
  have u : dual z j ≠ 0 := div_ne_zero (star_ne_zero.mpr p) (den_nonzero h)
  intro v w e
  exact funext (fun i => mul_left_cancel₀ (pow_ne_zero (m i) u) (congrFun e (i,j)))

lemma encode_cont (m : I → ℕ) :
    ContinuousOn (encode m (l:=l)) {0}ᶜ := by
  apply continuousOn_clm_apply.mpr
  intro v
  apply continuousOn_pi.mpr
  intro i
  exact ((dual_cont _).pow _).mul continuousOn_const

lemma encode_scale {a : ℂ} (h : a ≠ 0) (z : Cn (l+1)) (v) :
    encode m (a • z) (grade m a v) = encode m z v := by
  funext i
  rw [encode_val,encode_val,dual_scale z _ h,mul_pow,grade,inv_pow]
  field_simp

lemma encode_all (P : RowBundle V m l) (z) :
    P.all (projPt z) = (encode m z).comp (P.D z) := by
  apply ContinuousLinearMap.ext
  intro v
  funext i
  change P.D (col (projPt z) i.2) v i.1 = dual z i.2 ^ (m i.1) * P.D z v i.1
  rw [col_dual,P.hom]

def coordinates (z : Cn (l+1)) : Pair l :=
  (fun i => z i.succ,fun i => dual z i.succ)

lemma coordinates_cont : ContinuousOn (coordinates (l:=l)) {0}ᶜ :=
  (continuousOn_pi.mpr (fun _ => (continuous_apply _).continuousOn)).prodMk
    (continuousOn_pi.mpr (fun _ => dual_cont _))

lemma coordinate_scale {a : ℂ} (h : a ≠ 0) (z : Cn (l+1)) :
    coordinates (a • z) = scale a (coordinates z) :=
  Prod.ext rfl (funext fun i => dual_scale z i.succ h)

def pole (l : ℕ) : HSpace l := projPt (n:=l) (Pi.single 0 1)

lemma pole_of_zero {z : Cn (l+1)} (nz : z ≠ 0) (u : ∀ i : Fin l, z i.succ = 0) :
    projPt z = pole l := by
  have e : z = z 0 • (Pi.single 0 1 : Cn (l+1)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [u j,Fin.succ_ne_zero]
  have n : z 0 ≠ 0 := fun h => nz (e.trans (by rw [h,zero_smul]))
  exact (congrArg projPt e).trans (BertiniGeometry.projPt_smul n _)

lemma pair_ne {z : Cn (l+1)} (nz : z ≠ 0) (n : projPt z ≠ pole l) :
    pair (coordinates z) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin l, z i.succ ≠ 0 := by
    by_contra! e
    exact n (pole_of_zero nz e)
  have p : (0:ℝ) < ∑ i : Fin l, ‖z i.succ‖^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hi)⟩
  have e : pair (coordinates z) = ((∑ i : Fin l, ‖z i.succ‖^2:ℝ):ℂ) / den z := by
    simp only [pair,coordinates,dual,mul_div_assoc',← Finset.sum_div,Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [e]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr p.ne') (den_nonzero nz)
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap GradedImage
noncomputable section
namespace FrameRank
variable {I J V : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {r n q : ℕ}

abbrev MapTo (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (I : Type) [Fintype I] :=
  V →L[ℂ] (I → ℂ)

def value (P : MapTo V I) (v : V) := ∑ i, ‖P v i‖^2
lemma cont_value : Continuous (value (V:=V) (I:=I)) := by
  apply continuous_pi
  intro v
  exact continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp (continuous_id.clm_apply continuous_const)).norm.pow 2)

lemma value_space {P : MapTo (PosForm.V n q) I} (rank_eq : rank P = r) :
    value P ∈ PosForm.space n q r := by
  let e := (Fintype.equivFin I).symm
  let B := LinearMap.pi (fun i => (LinearMap.proj (e i)).comp P.toLinearMap)
  have eq : B.ker = P.toLinearMap.ker := by
    apply Submodule.ext
    intro v
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro h
      funext j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact congrFun h i
    intro h
    funext i
    exact congrFun h (e i)
  refine ⟨_,B,1,zero_lt_one,?_,?_⟩
  · have a := B.finrank_range_add_finrank_ker
    rw [eq] at a
    exact (Nat.add_right_cancel (a.trans P.toLinearMap.finrank_range_add_finrank_ker.symm)).trans rank_eq
  intro v
  rw [one_mul]
  exact (Equiv.sum_comp e (fun j => ‖P v j‖^2)).symm

def stacked (P : MapTo V I) (Q : MapTo V J) : MapTo V (I ⊕ J) :=
  ContinuousLinearMap.pi (Sum.elim
    (fun i : I => (ContinuousLinearMap.proj i).comp P)
    (fun j : J => (ContinuousLinearMap.proj j).comp Q))

lemma stack_zero (P : MapTo V I) (Q : MapTo V J) (v) :
    stacked P Q v = 0 ↔ P v = 0 ∧ Q v = 0 := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i),funext fun i => congrFun h (Sum.inr i)⟩
  rintro ⟨h,g⟩
  funext i
  cases i with
  | inl i => exact congrFun h i
  | inr i => exact congrFun g i

lemma rank_ker {P : MapTo V I} {Q : MapTo V J} (h : ∀ v, P v = 0 ↔ Q v = 0) :
    rank P = rank Q := by
  have e : P.toLinearMap.ker = Q.toLinearMap.ker :=
    Submodule.ext fun v => h v
  have a := P.toLinearMap.finrank_range_add_finrank_ker
  rw [e] at a
  exact Nat.add_right_cancel (a.trans Q.toLinearMap.finrank_range_add_finrank_ker.symm)

structure Bridge (P : MapTo V I) (Q : MapTo V J) (T : MapTo V I) (r : ℕ) : Prop where
  p : rank P = r
  q : rank Q = r
  same : T.toLinearMap.range = P.toLinearMap.range
  zero : ∀ v, T v = 0 ↔ Q v = 0
  both : ∀ x y, ∃ v, P v = P x ∧ T v = T y

def transition (P : MapTo V I) (Q : MapTo V J) (T : MapTo V I) (t : unitInterval) :=
  value (α t • P + β t • T) + value (γ t • Q)

lemma Bridge.mix {P : MapTo V I} {Q : MapTo V J} {T : MapTo V I}
    (h : Bridge P Q T r) {a b : ℂ} (s : a+b=1) :
    rank (a • P + b • T) = r := by
  have e : (a • P + b • T).toLinearMap.range = P.toLinearMap.range := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      have m : T v ∈ P.toLinearMap.range := by rw [←h.same];exact ⟨v,rfl⟩
      exact P.toLinearMap.range.add_mem (P.toLinearMap.range.smul_mem a ⟨v,rfl⟩)
        (P.toLinearMap.range.smul_mem b m)
    rintro _ ⟨v,rfl⟩
    have m : P v ∈ T.toLinearMap.range := by rw [h.same];exact ⟨v,rfl⟩
    obtain ⟨u,hu⟩ := m
    obtain ⟨w,e,g⟩ := h.both v u
    refine ⟨w,?_⟩
    change a • P w + b • T w = P v
    rw [e,g,show T u = _ from hu,← add_smul,s,one_smul]
  exact (congrArg (fun A : Submodule ℂ (I → ℂ) => finrank ℂ A) e).trans h.p

lemma Bridge.in_space {P : MapTo (PosForm.V n q) I} {Q : MapTo (PosForm.V n q) J}
    {T : MapTo (PosForm.V n q) I} (h : Bridge P Q T r) (t : unitInterval) :
    transition P Q T t ∈ PosForm.space n q r := by
  let U := α t • P + β t • T
  let W := γ t • Q
  have e : transition P Q T t = value (stacked U W) := by
    funext v
    change value U v + value W v = _
    rw [value,value,value,Fintype.sum_sum_type]
    rfl
  rw [e]
  apply value_space
  rcases exclusive t with a|c
  · refine (rank_ker (Q:=Q) ?_).trans h.q
    intro v
    rw [stack_zero]
    simp only [U,W,a,ContinuousLinearMap.add_apply,zero_smul,zero_add,ContinuousLinearMap.smul_apply,smul_eq_zero,h.zero]
    have ne : β t ≠ 0 ∨ γ t ≠ 0 := by
      by_cases n : γ t = 0
      · left;simp [β,a,n]
      exact Or.inr n
    tauto
  · have s : α t + β t = 1 := by rw [β,c,sub_zero,add_sub_cancel]
    refine (rank_ker (Q:=U) ?_).trans (h.mix s)
    intro v
    simp [stack_zero,W,c]

lemma transition_start (P : MapTo V I) (Q : MapTo V J) (T : MapTo V I) :
    transition P Q T 0 = value P := by
  funext v
  simp [transition,α,β,γ,value]
lemma transition_end (P : MapTo V I) (Q : MapTo V J) (T : MapTo V I) :
    transition P Q T 1 = value Q := by
  funext v
  norm_num [transition,α,β,γ,value]
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Filter Matrix
open scoped Topology
noncomputable section
namespace FrameRank
variable {I V : Type} [Fintype I]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {l : ℕ}

open scoped Classical in
def rep (x : HSpace l) : Cn (l+1) := if h : x ∈ CP l then h.choose else 0
lemma rep_spec {x : HSpace l} (h : x ∈ CP l) : rep x ≠ 0 ∧ projPt (rep x) = x := by
  rw [rep,dif_pos h]
  exact h.choose_spec

namespace Bott
variable [DecidableEq I]
variable (P : Bott I l) (Q : RowBundle V P.n l)

def odd (z : Cn (l+1)) : MapTo V I :=
  (P.W (coordinates z)).toLin'.toContinuousLinearMap.comp (Q.D z)

lemma odd_val (z v) : P.odd Q z v = P.W (coordinates z) *ᵥ (Q.D z v) := rfl

lemma odd_cont : ContinuousOn (P.odd Q) {0}ᶜ := by
  apply continuousOn_clm_apply.mpr
  intro v
  simp only [odd_val]
  apply continuousOn_pi.mpr
  intro i
  simp only [Matrix.mulVec,dotProduct]
  refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_ ?_
  · exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn
      (P.contW.comp_continuousOn coordinates_cont)
  exact ((continuous_apply j).comp (Q.cont.clm_apply continuous_const)).continuousOn

lemma odd_zero {z} (n : z ≠ 0) (u : projPt z ≠ pole l) (v) :
    P.odd Q z v = 0 ↔ Q.D z v = 0 := by
  rw [odd_val]
  constructor
  · intro e
    have a := P.invW (coordinates z) (Q.D z v)
    rw [e,mulVec_zero,eq_comm,smul_eq_zero,or_iff_right (pair_ne n u)] at a
    exact a
  intro e
  rw [e,mulVec_zero]

lemma odd_sur {z} (n : z ≠ 0) (u : projPt z ≠ pole l) : Function.Surjective (P.odd Q z) := by
  intro v
  obtain ⟨w,h⟩ := Q.sur z n ((pair (coordinates z))⁻¹ • (P.U (coordinates z) *ᵥ v))
  refine ⟨w,?_⟩
  rw [odd_val,h,Matrix.mulVec_smul,P.invU,inv_smul_smul₀ (pair_ne n u)]

def clutcher (x : HSpace l) := (encode P.m (rep x)).comp (P.odd Q (rep x))

lemma clutcher_eq {z : Cn (l+1)} (nz : z ≠ 0) :
    P.clutcher Q (projPt z) = (encode P.m z).comp (P.odd Q z) := by
  have h : projPt z ∈ CP l := ⟨z,nz,rfl⟩
  let w := rep (projPt z)
  obtain ⟨j,p⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp nz
  have e : projPt z = projPt w := (rep_spec h).2.symm
  have nw := same_coord p e
  let a := w j * (z j)⁻¹
  have n : a ≠ 0 := mul_ne_zero nw (inv_ne_zero p)
  have q : w = a • z := by
    unfold a
    rw [mul_smul,show (z j)⁻¹ • z = normalized j w from normalized_eq p e]
    rw [normalized,smul_inv_smul₀ nw]
  change (encode P.m w).comp (P.odd Q w) = _
  rw [q]
  apply ContinuousLinearMap.ext
  intro v
  have t : Q.D (a • z) v = grade P.n a (Q.D z v) := funext fun i => Q.hom a z v i
  simp only [ContinuousLinearMap.comp_apply,odd_val,t,coordinate_scale n,P.degW _ n,encode_scale n]

lemma clutcher_cont : ContinuousOn (P.clutcher Q) (CP l) := by
  intro x hx
  obtain ⟨a,h⟩ := affine_cover hx
  have n : ∀ y ∈ a.plate.dom, a.norm y ≠ 0 :=
    fun y hy u => one_ne_zero ((a.normal hy).symm.trans (congrFun u a.j))
  have d : ContinuousOn (fun z => (encode P.m z).comp (P.odd Q z)) {0}ᶜ :=
    (encode_cont _).clm_comp (P.odd_cont Q)
  have c : ContinuousOn (P.clutcher Q) a.plate.dom := by
    apply (d.comp a.cn (show MapsTo a.norm a.plate.dom {0}ᶜ from fun _ h => n _ h)).congr
    intro y hy
    exact (congrArg (P.clutcher Q) (a.project hy).symm).trans (P.clutcher_eq Q (n y hy))
  exact (c x h).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (a.plate.ov.mem_nhds h.2))
end Bott
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Filter GradedImage
open scoped Topology
noncomputable section
namespace FrameRank
variable {I J V : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {m : I → ℕ} {u : J → ℕ} {l : ℕ}

def DisjointRows (P : RowBundle V m l) (Q : RowBundle V u l) : Prop :=
  ∀ z, z ≠ 0 → Function.Surjective ((P.D z).prod (Q.D z))

lemma disjoint_bundle [DecidableEq I] [DecidableEq J] {B : V →L[ℂ] Block I l} {C : V →L[ℂ] Block J l}
    {f : Leaves m → Cn (l+1) →L[ℂ] ℂ} {g : Leaves u → Cn (l+1) →L[ℂ] ℂ}
    (b : Function.Surjective B) (c : Function.Surjective C) (sur : Function.Surjective (B.prod C)) :
    DisjointRows (bundle f B b) (bundle g C c) := by
  intro z n v
  obtain ⟨x,hx⟩ := sections_sur f n v.1
  obtain ⟨y,hy⟩ := sections_sur g n v.2
  obtain ⟨t,e⟩ := sur (x,y)
  have a : B t = x := congrArg Prod.fst e
  have d : C t = y := congrArg Prod.snd e
  exact ⟨t,Prod.ext ((congrArg (sections f z) a).trans hx) ((congrArg (sections g z) d).trans hy)⟩

lemma rank_all (P : RowBundle V m l) {z : Cn (l+1)} (n : z ≠ 0) :
    rank (P.all (projPt z)) = Fintype.card I := by
  rw [rank_ker (P.all_kernel n),rank,LinearMap.range_eq_top.mpr (P.sur _ n),
    finrank_top,finrank_pi]

variable {U : Type} [TopologicalSpace U]
lemma transition_cont {P : U → MapTo V I} {Q : U → MapTo V J} {T : U → MapTo V I}
    (p : Continuous P) (q : Continuous Q) (b : Continuous T) :
    Continuous (fun x : unitInterval × U => transition (P x.2) (Q x.2) (T x.2) x.1) := by
  have a : Continuous (fun x : unitInterval × U => α x.1) := by unfold α; fun_prop
  have c : Continuous (fun x : unitInterval × U => γ x.1) := by unfold γ; fun_prop
  have d : Continuous (fun x : unitInterval × U => β x.1) := by unfold β α γ; fun_prop
  exact (cont_value.comp ((a.smul (p.comp continuous_snd)).add
    (d.smul (b.comp continuous_snd)))).add (cont_value.comp (c.smul (q.comp continuous_snd)))

def outside (l : ℕ) := CP l ∩ ({pole l} : Set (HSpace l))ᶜ
namespace Bott
variable [DecidableEq I]
variable (P : Bott I l) (A : RowBundle V P.m l) (B : RowBundle V P.n l)

lemma bridge (h : DisjointRows A B) {x} (hx : x ∈ outside l) :
    Bridge (A.all x) (B.all x) (P.clutcher B x) (Fintype.card I) := by
  obtain ⟨⟨z,n,rfl⟩,u⟩ := hx
  refine ⟨rank_all A n,rank_all B n,?_,?_,?_⟩
  · rw [P.clutcher_eq B n,encode_all A]
    apply Submodule.ext
    intro v
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨b,e⟩ := A.sur z n (P.odd B z a)
      exact ⟨b,congrArg (encode P.m z) e⟩
    rintro ⟨a,rfl⟩
    obtain ⟨b,e⟩ := P.odd_sur B n u (A.D z a)
    exact ⟨b,congrArg (encode P.m z) e⟩
  · intro v
    rw [P.clutcher_eq B n,ContinuousLinearMap.comp_apply,map_eq_zero_iff _ (encode_inj _ n),
      P.odd_zero B n u,B.all_kernel n]
  intro a b
  obtain ⟨v,e⟩ := h z n (A.D z a,B.D z b)
  have e₁ : A.D z v = A.D z a := congrArg Prod.fst e
  have e₂ : B.D z v = B.D z b := congrArg Prod.snd e
  rw [P.clutcher_eq B n,encode_all A]
  exact ⟨v,congrArg (encode P.m z) e₁,congrArg (encode P.m z)
    ((P.odd_val B _ _).trans ((congrArg (P.W (coordinates z)).mulVec e₂).trans (P.odd_val B _ _).symm))⟩

set_option maxHeartbeats 1400000 in
def path : C(unitInterval × ↥(outside l),V → ℝ) :=
  ⟨fun x => transition (A.all x.2.val) (B.all x.2.val) (P.clutcher B x.2.val) x.1,
    transition_cont (U:=↥(outside l)) (P:=fun x => A.all x.val) (Q:=fun x => B.all x.val) (T:=fun x => P.clutcher B x.val) (A.all_cont.comp continuous_subtype_val) (B.all_cont.comp continuous_subtype_val)
      ((P.clutcher_cont B).comp_continuous continuous_subtype_val (fun x => x.property.1))⟩
end Bott
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap Incidence HodgeMove PosForm LinkCap
noncomputable section
namespace FrameRank.Bott
variable {I : Type} [Fintype I] [DecidableEq I] {l n q k : ℕ}

lemma path_start (P : Bott I l) (A : RowBundle (PosForm.V n q) P.m l)
    (B : RowBundle (PosForm.V n q) P.n l) :
    (P.path A B).curry 0 = (model A).comp (incl (outside l)) := by
  apply ContinuousMap.ext
  intro x
  exact transition_start (A.all x.val) (B.all x.val) (P.clutcher B x.val)

lemma path_end (P : Bott I l) (A : RowBundle (PosForm.V n q) P.m l)
    (B : RowBundle (PosForm.V n q) P.n l) :
    (P.path A B).curry 1 = (model B).comp (incl (outside l)) := by
  apply ContinuousMap.ext
  intro x
  exact transition_end (A.all x.val) (B.all x.val) (P.clutcher B x.val)

theorem hit (P : Bott I (l+1))
    {B C : PosForm.V n q →L[ℂ] Block I (l+1)}
    (b : Function.Surjective B) (c : Function.Surjective C) (sur : Function.Surjective (B.prod C))
    (card : Fintype.card I = k+(l+1))
    {f : Leaves P.m → Cn (l+2) →L[ℂ] ℂ} (hf : Strong (l+1) f)
    {g : Leaves P.n → Cn (l+2) →L[ℂ] ℂ} (hg : Strong (l+1) g) :
    let A := bundle f B b
    let D := bundle g C c
    ∃ S : Param n (k+1) q, Function.Injective S.flip ∧
      ∀ O, IsOpen O → pole (l+1) ∈ O →
      ∃ (z : Chain (2*l+2) (HSpace (l+1))) (τ : Chain (2*l+1) ↥(outside (l+1))),
        On (CP (l+1) ∩ O) z ∧ boundary (2*l+1) z = act (2*l+1) (incl (outside (l+1))) τ ∧
        clutch (model A) (model D) (P.path A D) z τ ∉
          vanish (2*l+2) (space n q (k+(l+1))) (space n q (k+(l+1)) ∩ regular S) := by
  intro A D
  obtain ⟨S,v,h,hv,zv,neq⟩ := split_detect b c sur card card hf hg (P.different (Nat.succ_pos _))
  refine ⟨S,h,?_⟩
  intro O op x
  have sub {m : I → ℕ} (Y : RowBundle (PosForm.V n q) m (l+1)) :
      MapsTo (model Y) (CP (l+1)) (space n q (k+(l+1))) := by
    rintro _ ⟨z,nz,rfl⟩
    rw [← card]
    exact Y.in_space nz
  have dis : DisjointRows A D := disjoint_bundle b c sur
  have good : ∀ t y, P.path A D (t,y) ∈ space n q (k+(l+1)) := by
    intro t y
    rw [← card]
    exact (P.bridge A D dis y.property).in_space t
  exact localize_split (sub A) (sub D) (P.path_start A D) (P.path_end A D)
    good hv zv neq op isClosed_singleton (singleton_subset_iff.mpr x)
end FrameRank.Bott
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap GradedImage
noncomputable section
namespace FrameRank
variable {I J R V E U : Type} [Fintype I] [Fintype J] [Fintype R]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace E] [TopologicalSpace U]

structure Triv (V E R I : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace E]
    [Fintype R] [Fintype I] where
  a : E → MapTo V R
  i : E → MapTo (R → ℂ) I
  ca : Continuous a
  ci : Continuous i
  sur : ∀ x, Function.Surjective (a x)
  inj : ∀ x, Function.Injective (i x)

namespace Triv
variable (p : Triv V E R I) (q : Triv V E R J)
def raw (x : E) := (p.i x).comp (p.a x)

lemma cont : Continuous p.raw := p.ci.clm_comp p.ca

lemma rank_raw (x : E) : rank (p.raw x) = Fintype.card R := by
  have k (v : V) : p.raw x v = 0 ↔ p.a x v = 0 := map_eq_zero_iff _ (p.inj x)
  rw [rank_ker k,rank,LinearMap.range_eq_top.mpr (p.sur x),finrank_top,finrank_pi]

def Joint : Prop := ∀ x a b, ∃ v, p.a x v = a ∧ q.a x v = b

abbrev Auto (R : Type) [Fintype R] := MapTo (R → ℂ) R

def viaW (x : E) (w : Auto R) := (p.i x).comp (w.comp (q.a x))

lemma viaW_cont {x : U → E} {w : U → Auto R} (cx : Continuous x) (cw : Continuous w) :
    Continuous (fun u => p.viaW q (x u) (w u)) :=
  (p.ci.comp cx).clm_comp (cw.clm_comp (q.ca.comp cx))

lemma bridge (s : p.Joint q) {x : E} {w : Auto R} (hw : Function.Bijective w) :
    Bridge (p.raw x) (q.raw x) (p.viaW q x w) (Fintype.card R) := by
  refine ⟨p.rank_raw x,q.rank_raw x,?_,?_,?_⟩
  · apply Submodule.ext
    intro v
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨b,e⟩ := p.sur x (w (q.a x a))
      exact ⟨b,congrArg (p.i x) e⟩
    rintro ⟨a,rfl⟩
    obtain ⟨b,e⟩ := hw.2.comp (q.sur x) (p.a x a)
    exact ⟨b,congrArg (p.i x) e⟩
  · intro v
    change p.i x (w (q.a x v)) = 0 ↔ q.i x (q.a x v) = 0
    rw [map_eq_zero_iff _ (p.inj x),map_eq_zero_iff _ hw.1,map_eq_zero_iff _ (q.inj x)]
  intro a b
  obtain ⟨v,e,g⟩ := s x (p.a x a) (q.a x b)
  exact ⟨v,congrArg (p.i x) e,congrArg ((p.i x).comp w) g⟩
end Triv
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap GradedImage
noncomputable section
namespace FrameRank
variable {I J L M R V E : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype R]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace E]

lemma stack_cont {P : E → MapTo V I} {Q : E → MapTo V J}
    (p : Continuous P) (q : Continuous Q) : Continuous (fun x => stacked (P x) (Q x)) := by
  apply continuous_clm_apply.mpr
  intro v
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact (continuous_apply i).comp (p.clm_apply continuous_const)
  | inr i => exact (continuous_apply i).comp (q.clm_apply continuous_const)

lemma stack_val (P : MapTo V I) (Q : MapTo V J) :
    value (stacked P Q) = value P + value Q := by
  funext v
  rw [value,Fintype.sum_sum_type]
  rfl

lemma stack_comp (P : MapTo (R → ℂ) I) (Q : MapTo (R → ℂ) J) (W : MapTo V R) :
    (stacked P Q).comp W = stacked (P.comp W) (Q.comp W) := by
  ext v i
  cases i <;> rfl

lemma stack_smul (a : ℂ) (P : MapTo V I) (Q : MapTo V J) :
    a • stacked P Q = stacked (a • P) (a • Q) := by
  ext v i
  cases i <;> rfl

lemma stack_add (P A : MapTo V I) (Q B : MapTo V J) :
    stacked P Q + stacked A B = stacked (P + A) (Q + B) := by
  ext v i
  cases i <;> rfl

lemma value_zero : value (0 : MapTo V I) = 0 := by
  funext v
  simp [value]

namespace Triv
def weight (t : unitInterval) : ℂ := t.val
lemma weight_cont : Continuous weight := by unfold weight;fun_prop
lemma weight_zero : weight 0 = 0 := by simp [weight]
lemma weight_one : weight 1 = 1 := by simp [weight]

variable {p : Triv V E R I} {q : Triv V E R J} {a : Triv V E R L} {b : Triv V E R M}

def mix (s : p.Joint a) : Triv V (E × unitInterval) R (I ⊕ L) where
  a x := (1-weight x.2) • p.a x.1 + weight x.2 • a.a x.1
  i x := stacked ((1-weight x.2) • p.i x.1) (weight x.2 • a.i x.1)
  ca := ((continuous_const.sub (weight_cont.comp continuous_snd)).smul
    (p.ca.comp continuous_fst)).add ((weight_cont.comp continuous_snd).smul (a.ca.comp continuous_fst))
  ci := stack_cont ((continuous_const.sub (weight_cont.comp continuous_snd)).smul
    (p.ci.comp continuous_fst)) ((weight_cont.comp continuous_snd).smul (a.ci.comp continuous_fst))
  sur x v := by
    obtain ⟨y,e,h⟩ := s x.1 v v
    refine ⟨y,?_⟩
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      e,h,← add_smul,sub_add_cancel,one_smul]
  inj x := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    rw [stack_zero,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_zero,
      smul_eq_zero,map_eq_zero_iff _ (p.inj x.1),map_eq_zero_iff _ (a.inj x.1)] at hv
    rcases hv.2 with e|e
    · simpa [e] using hv.1
    exact e

def Four (p : Triv V E R I) (q : Triv V E R J) (a : Triv V E R L) (b : Triv V E R M) : Prop :=
  ∀ x i j l m, ∃ v, p.a x v = i ∧ q.a x v = j ∧ a.a x v = l ∧ b.a x v = m

lemma Four.left (s : Four p q a b) : p.Joint a := by
  intro x i l
  obtain ⟨v,e,_,f,_⟩ := s x i 0 l 0
  exact ⟨v,e,f⟩
lemma Four.right (s : Four p q a b) : q.Joint b := by
  intro x j m
  obtain ⟨v,_,e,_,f⟩ := s x 0 j 0 m
  exact ⟨v,e,f⟩

lemma Four.joint (s : Four p q a b) : (mix s.left).Joint (mix s.right) := by
  intro x i j
  obtain ⟨v,h,g,e,f⟩ := s x.1 i j i j
  refine ⟨v,?_⟩
  simp only [mix,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,h,g,e,f,← add_smul,
    sub_add_cancel,one_smul,and_self]
end Triv
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap HodgeMove LinkCap
noncomputable section
namespace FrameRank
variable {E F U : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] {j : ℕ}
  {G R : Set F} {ι : C(U,E)} {z : Chain (j+1) E} {τ : Chain j U}

def inPaths {X : Type} [TopologicalSpace X] (g : X × unitInterval → F)
    (c : Continuous g) (h : ∀ x t, g (x,t) ∈ G) : C(X,C(unitInterval,G)) :=
  (⟨fun u => (⟨g u,h u.1 u.2⟩ : G),c.subtype_mk _⟩ : C(X × unitInterval,G)).curry

structure Isotopy (G : Set F) (ι : C(U,E)) where
  f : E × unitInterval → F
  g : E × unitInterval → F
  H : (unitInterval × U) × unitInterval → F
  cf : Continuous f
  cg : Continuous g
  ch : Continuous H
  hf : ∀ x t, f (x,t) ∈ G
  hg : ∀ x t, g (x,t) ∈ G
  hh : ∀ u t, H (u,t) ∈ G
  start : ∀ x t, H ((0,x),t) = f (ι x,t)
  finish : ∀ x t, H ((1,x),t) = g (ι x,t)

namespace Isotopy
variable (a : Isotopy G ι)
def first (t : unitInterval) : C(E,F) :=
  ⟨fun x => a.f (x,t),a.cf.comp (continuous_id.prodMk continuous_const)⟩
def second (t : unitInterval) : C(E,F) :=
  ⟨fun x => a.g (x,t),a.cg.comp (continuous_id.prodMk continuous_const)⟩
def path (t : unitInterval) : C(unitInterval × U,F) :=
  ⟨fun x => a.H (x,t),a.ch.comp (continuous_id.prodMk continuous_const)⟩

lemma diff (i : Function.Injective ι) (h : boundary j z = act j ι τ) (R : Set F) :
    clutch (a.first 0) (a.second 0) (a.path 0) z τ -
      clutch (a.first 1) (a.second 1) (a.path 1) z τ ∈ vanish (j+1) G R := by
  have s : (inPaths a.H a.ch a.hh).curry 0 = (inPaths a.f a.cf a.hf).comp ι := by
    apply ContinuousMap.ext
    intro x
    exact ContinuousMap.ext (fun t => Subtype.ext (a.start x t))
  have e : (inPaths a.H a.ch a.hh).curry 1 = (inPaths a.g a.cg a.hg).comp ι := by
    apply ContinuousMap.ext
    intro x
    exact ContinuousMap.ext (fun t => Subtype.ext (a.finish x t))
  exact homology i h s e R
end Isotopy
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap GradedImage LinkCap PosForm
noncomputable section
namespace FrameRank.Triv
variable {I J L M R V E U : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype R]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace E] [TopologicalSpace U] {ι : C(U,E)}

structure Realizes (ι : C(U,E)) (p : Triv V E R I) (q : Triv V E R J)
    (w : U → Auto R) (f g : C(E,V → ℝ)) (H : C(unitInterval × U,V → ℝ)) : Prop where
  left : ∀ x, f x = value (p.raw x)
  right : ∀ x, g x = value (q.raw x)
  path : ∀ t u, H (t,u) = transition (p.raw (ι u)) (q.raw (ι u)) (p.viaW q (ι u) (w u)) t

variable {p : Triv V E R I} {q : Triv V E R J} {a : Triv V E R L} {b : Triv V E R M}

lemma zeroMap (P : MapTo V I) : (0:ℂ) • P = 0 := zero_smul ℂ P

lemma mix_zero (s : p.Joint a) (x : E) :
    (mix s).raw (x,0) = stacked (p.raw x) (0 : MapTo V L) := by
  simp only [raw,mix,weight_zero,sub_zero,zeroMap,one_smul,add_zero,stack_comp,
    ContinuousLinearMap.zero_comp]
lemma mix_one (s : p.Joint a) (x : E) :
    (mix s).raw (x,1) = stacked (0 : MapTo V I) (a.raw x) := by
  simp only [raw,mix,weight_one,sub_self,zeroMap,one_smul,zero_add,stack_comp,
    ContinuousLinearMap.zero_comp]
lemma mix_via_zero (s : p.Joint a) (r : q.Joint b) (x : E) (w : Auto R) :
    (mix s).viaW (mix r) (x,0) w = stacked (p.viaW q x w) (0 : MapTo V L) := by
  simp only [viaW,mix,weight_zero,sub_zero,zeroMap,one_smul,add_zero,stack_comp,
    ContinuousLinearMap.zero_comp]
lemma mix_via_one (s : p.Joint a) (r : q.Joint b) (x : E) (w : Auto R) :
    (mix s).viaW (mix r) (x,1) w = stacked (0 : MapTo V I) (a.viaW b x w) := by
  simp only [viaW,mix,weight_one,sub_self,zeroMap,one_smul,zero_add,stack_comp,
    ContinuousLinearMap.zero_comp]

lemma via_cont (ι : C(U,E)) (P : Triv V (E × unitInterval) R I)
    (Q : Triv V (E × unitInterval) R J) {w : U × unitInterval → Auto R} (cw : Continuous w) :
    Continuous (fun x : (unitInterval × U) × unitInterval =>
      transition (P.raw (ι x.1.2,x.2)) (Q.raw (ι x.1.2,x.2))
        (P.viaW Q (ι x.1.2,x.2) (w (x.1.2,x.2))) x.1.1) := by
  let r : (unitInterval × U) × unitInterval → unitInterval × (U × unitInterval) :=
    fun x => (x.1.1,x.1.2,x.2)
  have cr : Continuous r := continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  let y : U × unitInterval → E × unitInterval := fun u => (ι u.1,u.2)
  have cy : Continuous y := (ι.continuous.comp continuous_fst).prodMk continuous_snd
  have t := transition_cont (I:=I) (J:=J) (V:=V) (U:=U × unitInterval)
    (P:=fun u => P.raw (y u)) (Q:=fun u => Q.raw (y u)) (T:=fun u => P.viaW Q (y u) (w u))
    (P.cont.comp cy) (Q.cont.comp cy) (P.viaW_cont Q cy cw)
  have b := t.comp cr
  simp only [Function.comp_def,r,y] at b
  exact b

variable {n d j : ℕ} {P : Triv (PosForm.V n d) E R I} {Q : Triv (PosForm.V n d) E R J}
    {A : Triv (PosForm.V n d) E R L} {B : Triv (PosForm.V n d) E R M}

set_option maxHeartbeats 350000 in
def alignment (ι : C(U,E)) (s : Four P Q A B) {w : U × unitInterval → Auto R}
    (cw : Continuous w) (hw : ∀ u t, Function.Bijective (w (u,t))) :
    Isotopy (space n d (Fintype.card R)) ι where
  f x := value ((mix s.left).raw x)
  g x := value ((mix s.right).raw x)
  H x := transition ((mix s.left).raw (ι x.1.2,x.2)) ((mix s.right).raw (ι x.1.2,x.2))
    ((mix s.left).viaW (mix s.right) (ι x.1.2,x.2) (w (x.1.2,x.2))) x.1.1
  cf := cont_value.comp (mix s.left).cont
  cg := cont_value.comp (mix s.right).cont
  ch := via_cont ι (mix s.left) (mix s.right) cw
  hf x t := value_space ((mix s.left).rank_raw (x,t))
  hg x t := value_space ((mix s.right).rank_raw (x,t))
  hh x t := ((mix s.left).bridge (mix s.right) s.joint (x:=(ι x.2,t)) (hw x.2 t)).in_space x.1
  start _ _ := transition_start _ _ _
  finish _ _ := transition_end _ _ _
end FrameRank.Triv
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix
noncomputable section
namespace FrameRank
variable {I E : Type} [Fintype I] [DecidableEq I] [TopologicalSpace E] {n p q D : ℕ}

structure RowsAt (I E : Type) [Fintype I] [TopologicalSpace E]
    (M : Pol n p q) (z : E → Cn (n+1)) (D : ℕ) where
  j : E → Matrix (Fin p) I ℂ
  c : E → Matrix I (Fin q) ℂ
  cz : Continuous z
  cj : Continuous j
  cc : Continuous c
  nz : ∀ x, z x ≠ 0
  inj : ∀ x, Function.Injective (j x).mulVec
  sur : ∀ x, Function.Surjective (c x).mulVec
  fac : ∀ x, A M (z x) = j x * c x
  deg : ∀ i k, (M i k).IsHomogeneous D

def matrixMap {J : Type} [Fintype J] (M : Matrix I J ℂ) : MapTo (J → ℂ) I :=
  M.mulVecLin.toContinuousLinearMap
lemma matrixMap_cont {J : Type} [Fintype J] {M : E → Matrix I J ℂ} (c : Continuous M) :
    Continuous (fun x => matrixMap (M x)) :=
  continuous_clm_apply.mpr fun _ => c.matrix_mulVec continuous_const

def atLine (z : Cn (n+1)) : MapTo (V n q) (Fin q) :=
  ContinuousLinearMap.apply ℂ (Cn q) z

lemma atLine_sur {z : Cn (n+1)} (nz : z ≠ 0) : Function.Surjective (atLine (q:=q) z) := by
  obtain ⟨f,_,hf⟩ := exists_dual_vector ℂ z (norm_ne_zero_iff.mpr nz)
  intro v
  refine ⟨f.smulRight (((‖z‖ : ℝ) : ℂ)⁻¹ • v),?_⟩
  change f z • _ = v
  rw [hf]
  exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz)) v

namespace RowsAt
variable {M : Pol n p q} {z : E → Cn (n+1)} (P : RowsAt I E M z D)
def localRows : Triv (V n q) E I (Fin p × Fin (n+1)) where
  a x := (matrixMap (P.c x)).comp (atLine (z x))
  i x := (encode (fun _ => D+1) (z x)).comp (matrixMap (P.j x))
  ca := (matrixMap_cont P.cc).clm_comp ((ContinuousLinearMap.apply ℂ (Cn q)).continuous.comp P.cz)
  ci := ((encode_cont _).comp_continuous P.cz (fun x => P.nz x)).clm_comp (matrixMap_cont P.cj)
  sur x := (P.sur x).comp (atLine_sur (P.nz x))
  inj x := (encode_inj (fun _ : Fin p => D+1) (P.nz x)).comp (P.inj x)

lemma at_col (x : E) (v : V n q) (k : Fin (n+1)) :
    A M (PosForm.col (projPt (z x)) k) *ᵥ v (PosForm.col (projPt (z x)) k) =
      dual (z x) k ^ (D+1) • (P.j x *ᵥ P.localRows.a x v) := by
  have h (a : ℂ) : A M (a • z x) = a ^ D • A M (z x) := by
    ext i b
    exact _root_.eval_smul (P.deg i b) _ _
  rw [col_dual,h,map_smul,smul_mulVec,Matrix.mulVec_smul,smul_smul,pow_succ,P.fac,
    ←mulVec_mulVec]
  rfl

lemma raw_val (x : E) (v : V n q) (i k) :
    P.localRows.raw x v (i,k) =
      (A M (PosForm.col (projPt (z x)) k) *ᵥ v (PosForm.col (projPt (z x)) k)) i := by
  rw [P.at_col]
  rfl

lemma form (x : E) : classify M (projPt (z x)) = value (P.localRows.raw x) := by
  funext v
  change PosForm.form M (projPt (z x)) v = _
  rw [PosForm.form,value,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [P.raw_val]
end RowsAt
end FrameRank
end
end

section
open Matrix Module
open scoped ComplexOrder
noncomputable section
namespace FrameRank
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def relax (A : Matrix I I ℂ) (s : unitInterval) :=
  (1-s.val) • A + s.val • (1 : Matrix I I ℂ)

lemma relax_pos {A : Matrix I I ℂ} (h : A.PosDef) (s : unitInterval) :
    (relax A s).PosDef := by
  rcases s.property.1.eq_or_lt with a|a
  · simpa [relax,←a] using h
  exact PosDef.posSemidef_add (h.posSemidef.smul (sub_nonneg.mpr s.property.2)) (PosDef.one.smul a)

lemma posdef_onto {H : Matrix I J ℂ} (h : Function.Surjective H.mulVec) : (H * Hᴴ).PosDef := by
  apply PosDef.mul_conjTranspose_self
  intro x y e
  funext i
  obtain ⟨v,hv⟩ := h (Pi.single i 1)
  have q := congrArg (fun z => z ⬝ᵥ v) e
  change (x ᵥ* H) ⬝ᵥ v = (y ᵥ* H) ⬝ᵥ v at q
  simpa [←dotProduct_mulVec,hv] using q

lemma flex_inj {D B U V : Matrix I I ℂ} (u : U.PosDef) (v : V.PosDef)
    (d : ∀ x, B *ᵥ (D *ᵥ x) = 0) (e : ∀ x, D *ᵥ x = 0 → ∃ y, B *ᵥ y = x) :
    Function.Injective (D + U * Bᴴ * V).mulVec := by
  apply (injective_iff_map_eq_zero (D + U * Bᴴ * V).mulVecLin).mpr
  intro x hx
  rw [mulVecLin_apply,add_mulVec,←mulVec_mulVec,←mulVec_mulVec] at hx
  have w := congrArg (fun y => B *ᵥ y) hx
  simp only [mulVec_add,d,zero_add,mulVec_zero] at w
  have z : Bᴴ *ᵥ (V *ᵥ x) = 0 := by
    by_contra h
    have p := u.dotProduct_mulVec_pos h
    rw [star_mulVec,conjTranspose_conjTranspose,←dotProduct_mulVec,w,dotProduct_zero] at p
    exact lt_irrefl _ p
  rw [z,mulVec_zero,add_zero] at hx
  obtain ⟨y,rfl⟩ := e x hx
  by_contra n
  have p := v.dotProduct_mulVec_pos n
  rw [star_mulVec,←dotProduct_mulVec,z,dotProduct_zero] at p
  exact lt_irrefl _ p

def flex (D B U V : Matrix I I ℂ) (s : unitInterval) :=
  D + relax U s * Bᴴ * relax V s

lemma flex_bij {D B U V : Matrix I I ℂ} (u : U.PosDef) (v : V.PosDef)
    (d : ∀ x, B *ᵥ (D *ᵥ x) = 0) (e : ∀ x, D *ᵥ x = 0 → ∃ y, B *ᵥ y = x)
    (s : unitInterval) :
    Function.Bijective (flex D B U V s).mulVec := by
  have i : Function.Injective (flex D B U V s).mulVecLin :=
    flex_inj (relax_pos u s) (relax_pos v s) d e
  exact ⟨i,LinearMap.injective_iff_surjective.mp i⟩

lemma flex_start (D B U V : Matrix I I ℂ) : flex D B U V 0 = D + U * Bᴴ * V := by simp [flex,relax]
lemma flex_end (D B U V : Matrix I I ℂ) : flex D B U V 1 = D + Bᴴ := by simp [flex,relax]

end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix
noncomputable section
namespace FrameRank
variable {I E U : Type} [Fintype I] [DecidableEq I] [TopologicalSpace E] [TopologicalSpace U]
    {l : ℕ}

def Moves (f g : U → Matrix I I ℂ) : Prop :=
  ∃ w : U × unitInterval → Matrix I I ℂ, Continuous w ∧
    (∀ u t, Function.Bijective (w (u,t)).mulVec) ∧ (∀ u, w (u,0) = f u) ∧ (∀ u, w (u,1) = g u)

namespace Moves
variable {f g h : U → Matrix I I ℂ}
lemma left (e : Moves f g) : Continuous f := by
  obtain ⟨w,c,_,a,_⟩ := e
  exact (c.comp (continuous_id.prodMk continuous_const)).congr a
lemma symm (e : Moves f g) : Moves g f := by
  obtain ⟨w,c,r,a,b⟩ := e
  refine ⟨fun u => w (u.1,unitInterval.symm u.2),c.comp (by fun_prop),fun u t => r _ _,?_,?_⟩
  · simpa using b
  simpa using a
lemma trans (e : Moves f g) (k : Moves g h) : Moves f h := by
  let F : C(U,Matrix I I ℂ) := ⟨f,e.left⟩
  let G : C(U,Matrix I I ℂ) := ⟨g,k.left⟩
  let H : C(U,Matrix I I ℂ) := ⟨h,k.symm.left⟩
  obtain ⟨v,d,r,a,b⟩ := e
  obtain ⟨w,c,s,y,z⟩ := k
  let P : F.Homotopy G := ⟨⟨fun x => v (x.2,x.1),d.comp continuous_swap⟩,a,b⟩
  let Q : G.Homotopy H := ⟨⟨fun x => w (x.2,x.1),c.comp continuous_swap⟩,y,z⟩
  refine ⟨fun x => (P.trans Q) (x.2,x.1),(P.trans Q).continuous.comp continuous_swap,?_,
    (P.trans Q).map_zero_left,(P.trans Q).map_one_left⟩
  intro u t
  change Function.Bijective ((P.trans Q) (t,u)).mulVec
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact r _ _
  exact s _ _

lemma comp (e : Moves f g) {a : E → U} (ca : Continuous a) : Moves (f ∘ a) (g ∘ a) := by
  obtain ⟨v,d,r,p,b⟩ := e
  exact ⟨fun x => v (a x.1,x.2),d.comp ((ca.comp continuous_fst).prodMk continuous_snd),
    fun _ _ => r _ _,fun _ => p _,fun _ => b _⟩
end Moves

namespace Bott
variable (P : Bott I l)
lemma W_bij {p : Pair l} (h : pair p ≠ 0) : Function.Bijective (P.W p).mulVec := by
  constructor
  · intro x y e
    have r := congrArg (P.U p).mulVec e
    rw [P.invW,P.invW] at r
    exact smul_right_injective _ h r
  intro v
  exact ⟨(pair p)⁻¹ • (P.U p *ᵥ v),by rw [Matrix.mulVec_smul,P.invU,inv_smul_smul₀ h]⟩

def realPair (z : Cn l) : Pair l := (z,star z)
def normal (z : Cn (l+1)) : Cn l := fun i => z i.succ

def scaleDen (z : Cn (l+1)) (t : unitInterval) : ℝ :=
  (1 - t.val) * (∑ i, ‖z i‖^2) + t.val
lemma scaleDen_pos {z : Cn (l+1)} (n : z ≠ 0) (t : unitInterval) : 0 < scaleDen z t := by
  have p := _root_.projPt_denom_pos n
  have a := t.property.1
  have b := t.property.2
  unfold scaleDen
  rcases a.eq_or_lt with r|r
  · simpa [←r] using p
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr b) p.le) r

def turn (z : Cn (l+1)) (t : unitInterval) : Pair l :=
  (normal z, (scaleDen z t:ℂ) • (coordinates z).2)

lemma turn_start (z : Cn (l+1)) (n : z ≠ 0) : turn z 0 = realPair (normal z) := by
  refine Prod.ext rfl ?_
  funext i
  have a : (scaleDen z 0:ℂ) = den z := by
    simp [scaleDen]
    simpa [den] using (_root_.projPt_denom_eq_ofReal z).symm
  change (scaleDen z 0:ℂ) * (star (z i.succ) / den z) = star (z i.succ)
  rw [a,mul_div_cancel₀ _ (den_nonzero n)]
lemma turn_end (z : Cn (l+1)) : turn z 1 = coordinates z := by
  simp [turn,scaleDen,coordinates];rfl

lemma turn_moves {x : U → Cn (l+1)} (cx : Continuous x)
    (n : ∀ u, x u ≠ 0) (p : ∀ u, projPt (x u) ≠ pole l) :
    Moves (fun u => P.W (realPair (normal (x u)))) (fun u => P.W (coordinates (x u))) := by
  refine ⟨fun u => P.W (turn (x u.1) u.2),P.contW.comp ?_,?_,
    fun u => congrArg P.W (turn_start _ (n u)),fun u => congrArg P.W (turn_end _)⟩
  · have h := coordinates_cont.comp_continuous cx (fun u => n u)
    have c : Continuous (fun u : U × unitInterval => (scaleDen (x u.1) u.2:ℂ)) := by unfold scaleDen;fun_prop
    exact ((h.comp continuous_fst).fst).prodMk
      (c.smul (h.comp continuous_fst).snd)
  intro u t
  apply P.W_bij
  have a : pair (turn (x u) t) = (scaleDen (x u) t:ℂ) * pair (coordinates (x u)) := by
    simp only [pair,turn,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [a]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (scaleDen_pos (n u) t).ne') (pair_ne (n u) (p u))
end Bott
end FrameRank
end
end

section
open Module Matrix
open scoped ComplexOrder
noncomputable section
namespace FrameRank
variable {I : Type} [Fintype I] [DecidableEq I] {l : ℕ}

structure Surgery (D B H K : Matrix I I ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  sq : ∀ x, B *ᵥ (D *ᵥ x) = 0
  hs : ∀ x, K *ᵥ (H *ᵥ x) = 0
  rel : ∀ x, B *ᵥ (H *ᵥ x) + K *ᵥ (D *ᵥ x) = (r:ℂ) • x

def push (D B H : Matrix I I ℂ) (s : unitInterval) :=
  D + Bᴴ * relax (B * H) s

def liftAdj (D B H : Matrix I I ℂ) (s : unitInterval) :=
  D + relax (Bᴴ * B) s * H

lemma mat_bij {A : Matrix I I ℂ} (i : Function.Injective A.mulVec) : Function.Bijective A.mulVec :=
  ⟨i,LinearMap.injective_iff_surjective.mp (show Function.Injective A.mulVecLin from i)⟩

namespace Surgery
variable {D B H K : Matrix I I ℂ} {r : ℝ} (a : Surgery D B H K r)
include a

lemma push_bij (s : unitInterval) : Function.Bijective (push D B H s).mulVec := by
  apply mat_bij
  apply (injective_iff_map_eq_zero (push D B H s).mulVecLin).mpr
  intro x h
  rw [mulVecLin_apply,push,add_mulVec,←mulVec_mulVec] at h
  have t := congrArg (fun y => B *ᵥ y) h
  simp only [mulVec_add,a.sq,zero_add,mulVec_zero] at t
  rw [mulVec_mulVec,self_mul_conjTranspose_mulVec_eq_zero] at t
  rw [t,add_zero] at h
  have e := a.rel x
  rw [h,mulVec_zero,add_zero] at e
  have g : 0 < (1 - s.val) * r + s.val := by
    rcases s.property.1.eq_or_lt with q|q
    · simpa [←q] using a.pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.property.2) a.pos.le) q
  have n := Complex.ofReal_ne_zero.mpr g.ne'
  have u : relax (B * H) s *ᵥ x = (((1 - s.val)*r + s.val : ℝ) : ℂ) • x := by
    rw [relax,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,←mulVec_mulVec,e]
    ext i
    simp [Complex.real_smul,add_mul,mul_assoc]
  rw [u,Matrix.mulVec_smul,smul_eq_zero,or_iff_right n] at t
  have z : Bᴴ *ᵥ (B *ᵥ (H *ᵥ x)) = 0 := by rw [e,mulVec_smul,t,smul_zero]
  rw [mulVec_mulVec,conjTranspose_mul_self_mulVec_eq_zero] at z
  rw [z,eq_comm,smul_eq_zero,
    or_iff_right (Complex.ofReal_ne_zero.mpr a.pos.ne')] at e
  exact e

lemma lift_bij (s : unitInterval) : Function.Bijective (liftAdj D B H s).mulVec := by
  apply mat_bij
  apply (injective_iff_map_eq_zero (liftAdj D B H s).mulVecLin).mpr
  intro x h
  rw [mulVecLin_apply,liftAdj,add_mulVec,←mulVec_mulVec] at h
  have t := congrArg (fun y => B *ᵥ y) h
  simp only [mulVec_add,a.sq,zero_add,mulVec_zero] at t
  have p : B *ᵥ (H *ᵥ x) = 0 := by
    rcases s.property.1.eq_or_lt with q|q
    · simp only [relax,←q,sub_zero,one_smul,zero_smul,add_zero,←mulVec_mulVec] at t
      rw [mulVec_mulVec,self_mul_conjTranspose_mulVec_eq_zero,mulVec_mulVec,
        conjTranspose_mul_self_mulVec_eq_zero] at t
      exact t
    have pos : (relax (B * Bᴴ) s).PosDef :=
      PosDef.posSemidef_add ((posSemidef_self_mul_conjTranspose B).smul
        (sub_nonneg.mpr s.property.2)) (PosDef.one.smul q)
    have e : relax (B * Bᴴ) s *ᵥ (B *ᵥ (H *ᵥ x)) = 0 := by
      simpa only [relax,add_mulVec,smul_mulVec,one_mulVec,mulVec_add,mulVec_smul,←mulVec_mulVec] using t
    by_contra n
    have v := pos.dotProduct_mulVec_pos n
    rw [e,dotProduct_zero] at v
    exact lt_irrefl _ v
  have u := congrArg (fun y => K *ᵥ y) h
  simp only [relax,add_mulVec,smul_mulVec,one_mulVec,←mulVec_mulVec,p,mulVec_zero,smul_zero,
    zero_add,mulVec_add,mulVec_smul,a.hs,add_zero] at u
  have v := a.rel x
  rw [p,u,zero_add,eq_comm,smul_eq_zero,or_iff_right (Complex.ofReal_ne_zero.mpr a.pos.ne')] at v
  exact v
end Surgery
end FrameRank
end
end

section
open Filter Topology
noncomputable section
namespace FrameRank
variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace U]

def drift (F : V → W) (L : V →L[ℝ] W) (t : ℝ) (x : V) : W :=
  L x + t⁻¹ • (F (t • x) - F 0 - L (t • x))
lemma drift_zero (F : V → W) (L : V →L[ℝ] W) (x : V) : drift F L 0 x = L x := by
  simp [drift]
lemma drift_mul (F : V → W) (L : V →L[ℝ] W) (x : V) (t : ℝ) :
    t • drift F L t x = F (t • x) - F 0 := by
  by_cases h : t = 0
  · simp [h]
  rw [drift,smul_add,smul_inv_smul₀ h,map_smul,add_sub_cancel]

lemma drift_cont {F : V → W} {L : V →L[ℝ] W} (d : HasFDerivAt F L 0)
    {t : U → ℝ} {x : U → V} (ct : Continuous t) (cx : Continuous x)
    (c : Continuous (fun u => F (t u • x u))) :
    Continuous (fun u => drift F L (t u) (x u)) := by
  apply (L.continuous.comp cx).add
  rw [continuous_iff_continuousAt]
  intro u
  by_cases h : t u = 0
  · change Tendsto (fun b => (t b)⁻¹ • (F (t b • x b) - F 0 - L (t b • x b))) (𝓝 u)
      (𝓝 ((t u)⁻¹ • (F (t u • x u) - F 0 - L (t u • x u))))
    rw [h,inv_zero,zero_smul,tendsto_zero_iff_norm_tendsto_zero]
    have a := hasFDerivAt_iff_tendsto.mp d
    simp only [sub_zero] at a
    have b : Tendsto (fun v => t v • x v) (𝓝 u) (𝓝 (0 : V)) := by
      have e : t u • x u = (0 : V) := by rw [h,zero_smul]
      rw [←e]
      exact (ct.smul cx).tendsto u
    have f := (a.comp b).mul cx.continuousAt.norm
    rw [zero_mul] at f
    refine f.congr (fun v => ?_)
    simp only [Function.comp_apply,norm_smul,norm_inv]
    by_cases g : x v = 0
    · simp [g]
    rw [mul_inv_rev]
    have nz := norm_ne_zero_iff.mpr g
    field_simp
  exact (ct.continuousAt.inv₀ h).smul
    ((c.continuousAt.sub continuousAt_const).sub (L.continuous.comp (ct.smul cx)).continuousAt)
end FrameRank
end
end

section
open Module Matrix
noncomputable section
namespace FrameRank
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {l : ℕ}

abbrev Family (I : Type) (l : ℕ) := Cn l → Matrix I I ℂ
abbrev Jet (I : Type) (l : ℕ) := I → I → Cn l →L[ℝ] ℂ

def cutoff (t : ℝ) : I ⊕ J → ℂ := Sum.elim (fun _ => 1) (fun _ => t)
lemma cutoff_ne {t : ℝ} (h : t ≠ 0) (i : I ⊕ J) : cutoff t i ≠ 0 := by
  cases i <;> simp [cutoff,h]

variable (F : Family (I ⊕ J) l) (L : Jet (I ⊕ J) l)

def radial (x : Cn l) (t : ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  Matrix.of fun i j => F 0 i j + cutoff t i * drift (fun z => F z i j) (L i j) (t^2) x * cutoff t j

lemma radial_mul (h : F 0 = Bott.block (0 : Matrix I I ℂ)) (x : Cn l) (t : ℝ) :
    (t^2 : ℝ) • radial F L x t = diagonal (cutoff t) * F ((t^2:ℝ) • x) * diagonal (cutoff t) := by
  ext i j
  rw [mul_diagonal,diagonal_mul,Matrix.smul_apply,radial,Matrix.of_apply,smul_add,
    ← smul_mul_assoc,← mul_smul_comm,drift_mul]
  rw [h]
  cases i <;> cases j <;> simp [cutoff,Bott.block,Complex.real_smul] <;> ring

lemma diagonal_cut {t : ℝ} (h : t ≠ 0) :
    Function.Injective (diagonal (cutoff (I:=I) (J:=J) t)).mulVec := by
  intro x y e
  funext i
  apply mul_left_cancel₀ (cutoff_ne h i)
  simpa only [mulVec_diagonal] using congrFun e i

lemma radial_inj (h : F 0 = Bott.block (0 : Matrix I I ℂ)) {x : Cn l} {t : ℝ}
    (n : t ≠ 0) (i : Function.Injective (F ((t^2:ℝ) • x)).mulVec) :
    Function.Injective (radial F L x t).mulVec := by
  intro a b e
  have q := congrArg (fun v => (t^2:ℝ) • v) e
  simp only [← Matrix.smul_mulVec,radial_mul F L h,←Matrix.mulVec_mulVec] at q
  exact diagonal_cut n (i (diagonal_cut n q))

lemma radial_one (h : F 0 = Bott.block (0 : Matrix I I ℂ)) (x : Cn l) :
    radial F L x 1 = F x := by
  have d : (cutoff (I:=I) (J:=J) 1) = fun _ => 1 := by funext i;cases i <;> simp [cutoff]
  simpa [d] using radial_mul F L h x 1

lemma radial_zero (h : F 0 = Bott.block (0 : Matrix I I ℂ)) (x : Cn l)
    {A : Matrix I I ℂ} (s : ∀ i j, L (.inl i) (.inl j) x = A i j) :
    radial F L x 0 = Bott.block A := by
  ext i j
  cases i <;> cases j <;> simp [radial,h,cutoff,Bott.block,drift_zero,s]

lemma block_inj {A : Matrix I I ℂ} (e : Function.Injective A.mulVec) :
    Function.Injective (Bott.block (J:=J) A).mulVec := by
  intro a b h
  rw [Bott.block_eval,Bott.block_eval] at h
  have f : a ∘ Sum.inl = b ∘ Sum.inl := e (funext fun i => congrFun h (.inl i))
  funext i
  cases i with
  | inl i => exact congrFun f i
  | inr j => exact congrFun h (.inr j)
end FrameRank
end
end

section
open Module Matrix
noncomputable section
namespace FrameRank
variable {I J U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [TopologicalSpace U] {l : ℕ}

namespace Moves
lemma pad {F G : U → Matrix I I ℂ} (h : Moves F G) :
    Moves (fun u => Bott.block (J:=J) (F u)) (fun u => Bott.block (G u)) := by
  obtain ⟨w,c,r,a,b⟩ := h
  refine ⟨fun u => Bott.block (w u),?_,fun u t => mat_bij (block_inj (r u t).1),
    fun _ => congrArg Bott.block (a _),fun _ => congrArg Bott.block (b _)⟩
  apply continuous_matrix
  intro i j
  cases i <;> cases j <;> simp [Bott.block] <;> fun_prop

lemma surgery {D B H K : U → Matrix I I ℂ} {r : U → ℝ}
    (d : Continuous D) (b : Continuous B) (h : Continuous H)
    (s : ∀ u, Surgery (D u) (B u) (H u) (K u) (r u)) :
    Moves (fun u => D u + (B u)ᴴ) (fun u => D u + H u) := by
  have a : Moves (fun u => D u + (B u)ᴴ * B u * H u) (fun u => D u + (B u)ᴴ) := by
    refine ⟨fun u => push (D u.1) (B u.1) (H u.1) u.2,?_,fun u t => (s u).push_bij t,?_,?_⟩
    · unfold push relax;fun_prop
    · intro u; simp [push,relax,Matrix.mul_assoc]
    intro u; simp [push,relax]
  refine a.symm.trans ⟨fun u => liftAdj (D u.1) (B u.1) (H u.1) u.2,?_,
    fun u t => (s u).lift_bij t,?_,?_⟩
  · unfold liftAdj relax;fun_prop
  · intro u;simp [liftAdj,relax]
  intro u;simp [liftAdj,relax]
end Moves

namespace Bott
variable (P : Bott I l)

structure Additive : Prop where
  up : ∀ v w, P.U (v,w) = P.U (v,0) + P.U (0,w)
  down : ∀ v w, P.W (v,w) = P.W (v,0) + P.W (0,w)

lemma pair_real (v : Cn l) : pair (realPair v) = ((∑ i, ‖v i‖^2:ℝ):ℂ) := by
  simp [pair,realPair,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma surgery (a : P.Additive) {v : Cn l} (h : v ≠ 0) :
    Surgery (P.W (v,0)) (P.U (v,0)) (P.W (0,star v)) (P.U (0,star v)) (∑ i, ‖v i‖^2) := by
  have e (y) (x) : P.U (v,0) *ᵥ (P.W (v,0) *ᵥ x) = 0 ∧
      P.U (0,y) *ᵥ (P.W (0,y) *ᵥ x) = 0 := by simp [P.invW,pair]
  refine ⟨?_,fun x => (e 0 x).1,fun x => (e (star v) x).2,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hi)⟩
  intro x
  have t := P.invW (realPair v) x
  rw [pair_real,realPair,a.up,a.down,add_mulVec,add_mulVec,mulVec_add,mulVec_add,(e 0 x).1,
    (e (star v) x).2,zero_add,add_zero] at t
  exact t

def principal (v : Cn l) := P.W (v,0) + (P.U (v,0))ᴴ

lemma deforms (a : P.Additive) {v : U → Cn l} (c : Continuous v) (n : ∀ u, v u ≠ 0) :
    Moves (fun u => P.principal (v u)) (fun u => P.W (realPair (v u))) := by
  refine (Moves.surgery (D:=fun u => P.W (v u,0)) (B:=fun u => P.U (v u,0))
    (H:=fun u => P.W (0,star (v u))) (P.contW.comp (c.prodMk continuous_const))
    (P.contU.comp (c.prodMk continuous_const)) (P.contW.comp (continuous_const.prodMk c.star))
    (fun u => P.surgery a (n u))).trans ?_
  refine ⟨fun x => P.W (v x.1,star (v x.1)),P.contW.comp
    ((c.comp continuous_fst).prodMk (c.comp continuous_fst).star),?_,fun _ => a.down _ _,fun _ => rfl⟩
  intro u t
  apply P.W_bij
  rw [show (v u,star (v u)) = realPair (v u) from rfl,pair_real]
  exact Complex.ofReal_ne_zero.mpr (P.surgery a (n u)).pos.ne'

lemma principal_bij (a : P.Additive) {v : Cn l} (h : v ≠ 0) :
    Function.Bijective (P.principal v).mulVec := by
  simpa [principal,push,relax] using (P.surgery a h).push_bij 1
end Bott
end FrameRank
end
end

section
open Module Matrix
noncomputable section
namespace FrameRank
variable {I J U : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [TopologicalSpace U] {l : ℕ}
    {F : Family (I ⊕ J) l} {L : Jet (I ⊕ J) l}

def tube (x : U → Cn l) (u : U × unitInterval) := (u.2.val^2:ℝ) • x u.1

lemma radial_cont (d : ∀ i j, HasFDerivAt (fun y => F y i j) (L i j) 0)
    {x : U → Cn l} (c : Continuous x) (g : Continuous (F ∘ tube x)) :
    Continuous (fun u : U × unitInterval => radial F L (x u.1) u.2.val) := by
  have t : Continuous (fun u : U × unitInterval => u.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have a (i : I ⊕ J) : Continuous (fun u : U × unitInterval => cutoff u.2.val i) := by
    cases i <;> simp [cutoff] <;> fun_prop
  apply continuous_matrix
  intro i j
  have v := drift_cont (d i j) (t.pow 2) (c.comp continuous_fst)
    ((continuous_apply j).comp ((continuous_apply i).comp g))
  exact continuous_const.add (((a i).mul v).mul (a j))

set_option maxHeartbeats 350000 in
theorem linearize (P : Bott I l) (a : P.Additive)
    (d : ∀ i j, HasFDerivAt (fun y => F y i j) (L i j) 0)
    (base : F 0 = Bott.block (0 : Matrix I I ℂ))
    (symbol : ∀ x i j, L (.inl i) (.inl j) x = P.principal x i j)
    {v : U → Cn (l+1)} (c : Continuous v) (n : ∀ u, v u ≠ 0)
    (p : ∀ u, OMA.S_wp_hodge_conjecture.projPt (v u) ≠ pole l)
    (g : Continuous (F ∘ tube (Bott.normal ∘ v)))
    (k : ∀ (u : U × unitInterval), u.2.val ≠ 0 → Function.Injective (F (tube (Bott.normal ∘ v) u)).mulVec) :
    Moves (fun u => F (Bott.normal (v u))) (fun u => Bott.block (P.W (coordinates (v u)))) := by
  let x := Bott.normal ∘ v
  have cv : Continuous x := by unfold x Bott.normal;fun_prop
  have nv (u) : x u ≠ 0 := fun h => p u (pole_of_zero (n u) (fun i => congrFun h i))
  have r : Moves (fun u => Bott.block (J:=J) (P.principal (x u))) (fun u => F (x u)) := by
    refine ⟨fun u => radial F L (x u.1) u.2.val,radial_cont d cv g,?_,
      fun u => radial_zero F L base (x u) (symbol (x u)),fun u => radial_one F L base (x u)⟩
    intro u t
    apply mat_bij
    by_cases h : t.val = 0
    · change Function.Injective (radial F L (x u) t.val).mulVec
      rw [h,radial_zero F L base (x u) (symbol (x u))]
      exact block_inj (P.principal_bij a (nv u)).1
    exact radial_inj F L base h (k (u,t) h)
  exact r.symm.trans (((P.deforms a cv nv).trans (P.turn_moves c n p)).pad)
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm LinkCap Filter Topology
noncomputable section
namespace FrameRank
variable {I : Type} [Fintype I] [DecidableEq I] {l n q : ℕ}

structure ModelDisk (l : ℕ) (O : Set (HSpace l)) where
  v : ↥(CP l ∩ O) → Cn (l+1)
  cont : Continuous v
  nz : ∀ x, v x ≠ 0
  proj : ∀ x, projPt (v x) = x.val

namespace ModelDisk
variable {O : Set (HSpace l)} (M : ModelDisk l O)
abbrev U (l : ℕ) (O : Set (HSpace l)) := ↥((CP l ∩ O) ∩ ({pole l} : Set (HSpace l))ᶜ)
abbrev inclU (l : ℕ) (O : Set (HSpace l)) := insertP (CP l) O {pole l}

def b := Bott.normal ∘ M.v
lemma cb : Continuous M.b := by
  unfold b Bott.normal
  have t := M.cont
  fun_prop

lemma ne (u : U l O) : projPt (M.v (inclU l O u)) ≠ pole l := by
  rw [M.proj];exact u.property.2
lemma puncture (u : U l O) : M.b (inclU l O u) ≠ 0 := fun h =>
  M.ne u (pole_of_zero (M.nz _) (fun i => congrFun h i))

def rows {m : I → ℕ} (A : RowBundle (V n q) m l) :
    Triv (V n q) ↥(CP l ∩ O) I (I × Fin (l+1)) where
  a := A.D ∘ M.v
  i := encode m ∘ M.v
  ca := A.cont.comp M.cont
  ci := (encode_cont _).comp_continuous M.cont M.nz
  sur x := A.sur _ (M.nz x)
  inj x := encode_inj _ (M.nz x)

lemma rows_raw {m : I → ℕ} (A : RowBundle (V n q) m l) (x) :
    (M.rows A).raw x = A.all x.val := by
  have e := encode_all A (M.v x)
  rw [M.proj] at e
  exact e.symm

lemma represents (P : Bott I l) (A : RowBundle (V n q) P.m l)
    (B : RowBundle (V n q) P.n l) :
    Triv.Realizes (inclU l O) (M.rows A) (M.rows B)
      (fun u => matrixMap (P.W (coordinates (M.v (inclU l O u)))))
      ((model A).comp (incl (CP l ∩ O))) ((model B).comp (incl (CP l ∩ O)))
      ((P.path A B).comp (lifted (outsideP (CP l) O {pole l}))) := by
  constructor
  · intro x;rw [M.rows_raw];rfl
  · intro x;rw [M.rows_raw];rfl
  intro t u
  rw [M.rows_raw,M.rows_raw]
  have e := P.clutcher_eq B (M.nz (inclU l O u))
  rw [M.proj] at e
  change transition (A.all (inclU l O u).val) (B.all (inclU l O u).val)
    (P.clutcher B (inclU l O u).val) t = _
  rw [e]
  rfl

lemma exists_small {r : ℝ} (hr : 0 < r) (l : ℕ) : ∃ O, IsOpen O ∧ pole l ∈ O ∧
    ∃ M : ModelDisk l O, ∀ x, ‖M.b x‖ < r := by
  let a := standard (0 : Fin (l+1))
  have p : pole l ∈ CP l ∩ a.V := by
    have t : (Pi.single 0 1 : Cn (l+1)) a.j ≠ 0 := by
      change (Pi.single 0 1 : Cn (l+1)) 0 ≠ 0
      simp
    exact ⟨⟨_,fun h => t (congrFun h a.j),rfl⟩,a.proj.mpr t⟩
  have z : Bott.normal (a.norm (pole l)) = 0 := by
    funext i
    change (pole l) (i.succ,0) / (pole l) (0,0) = 0
    simp [pole,projPt,Fin.succ_ne_zero]
  have t : Continuous (Bott.normal (l:=l)) := by unfold Bott.normal; fun_prop
  have h := ((t.comp_continuousOn a.cn).norm (pole l) p).preimage_mem_nhdsWithin
    (gt_mem_nhds (show ‖Bott.normal (a.norm (pole l))‖ < r by simpa [z]))
  obtain ⟨W,ow,xw,sub⟩ := mem_nhdsWithin.mp h
  let O := W ∩ a.V
  have e : CP l ∩ O ⊆ CP l ∩ a.V := fun _ b => ⟨b.1,b.2.2⟩
  refine ⟨O,ow.inter a.plate.ov,⟨xw,p.2⟩,⟨fun x => a.norm x.val,
    a.cn.comp_continuous continuous_subtype_val (fun x => e x.property),
    fun x h => one_ne_zero ((a.normal (e x.property)).symm.trans (congrFun h a.j)),
    fun x => a.project (e x.property)⟩,?_⟩
  exact fun x => sub (show x.val ∈ W ∩ (CP l ∩ a.V) from ⟨x.property.2.1,e x.property⟩)
end ModelDisk
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage
noncomputable section
namespace FrameRank.RowsAt
variable {I E : Type} [Fintype I] [DecidableEq I] [TopologicalSpace E] {n p p' q D : ℕ}
    {M : Pol n p q} {N : Pol n p' q} {z : E → Cn (n+1)}
    (P : RowsAt I E M z D) (Q : RowsAt I E N z D)
    {T : HChartSpace p' →ₗ[ℂ] HChartSpace p} {w : Triv.Auto I} {x : E}

lemma via_val (h : ∀ y, T (Q.j x *ᵥ y) = P.j x *ᵥ w y)
    (v : V n q) (i k) :
    P.localRows.viaW Q.localRows x w v (i,k) =
      T (A N (PosForm.col (projPt (z x)) k) *ᵥ v (PosForm.col (projPt (z x)) k)) i := by
  rw [Q.at_col,map_smul,h]
  rfl

lemma via_eq (h : ∀ y, T (Q.j x *ᵥ y) = P.j x *ᵥ w y) (t : unitInterval) :
    classify (pencil M N T (α t) (β t) (γ t)) (projPt (z x)) =
      transition (P.localRows.raw x) (Q.localRows.raw x) (P.localRows.viaW Q.localRows x w) t := by
  funext v
  change PosForm.form _ _ _ = _
  simp only [PosForm.form,←Matrix.mulVecLin_apply,pencil_eval,mix,LinearMap.coe_mk,AddHom.coe_mk,
    stack_sq,Finset.sum_add_distrib]
  unfold transition
  rw [Pi.add_apply,value,value,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm,
    Finset.sum_comm (s:=Finset.univ (α:=Fin (n+1))) (t:=Finset.univ (α:=Fin p'))]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,P.raw_val,Q.raw_val,P.via_val Q h,Matrix.mulVecLin_apply]

def columnMatrix (x : E) : Matrix I (Fin (n+1) × Fin q) ℂ :=
  Matrix.of (fun i u => dual (z x) u.1 ^ D * P.c x i u.2)

lemma column_cont : Continuous P.columnMatrix := by
  apply continuous_matrix
  intro i u
  exact (((dual_cont u.1).comp_continuous P.cz (fun x => P.nz x)).pow D).mul
    ((continuous_apply u.2).comp ((continuous_apply i).comp P.cc))

lemma column_eq (x : E) :
    allColumns M (projPt (z x)) = P.j x * P.columnMatrix x := by
  have h (a : ℂ) : A M (a • z x) = a ^ D • A M (z x) := by
    ext i b
    exact _root_.eval_smul (P.deg i b) _ _
  ext i u
  change A M (PosForm.col (projPt (z x)) u.1) i u.2 = _
  rw [col_dual,h,P.fac]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,columnMatrix,Matrix.of_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma column_sur (x : E) : Function.Surjective (P.columnMatrix x).mulVec := by
  intro y
  obtain ⟨v,e⟩ := P.sur x y
  have a := allColumns_range M P.deg (P.nz x)
  rw [P.column_eq,P.fac] at a
  have h := (LinearMap.mem_range_self (P.j x * P.c x).mulVecLin v)
  rw [←a] at h
  obtain ⟨w,hw⟩ := h
  simp only [mulVecLin_apply,←mulVec_mulVec,e] at hw
  exact ⟨w,P.inj x hw⟩
end FrameRank.RowsAt
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage
noncomputable section
namespace FrameRank.Flat
variable {I T E : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [TopologicalSpace E] {n p p' s s' q D l : ℕ}
    {P : Presentation n p s} {Q : Presentation n p' s'} {z : Cn l → Cn (n+1)}
    {O : Set (Cn l)} (A : Flat T P z O) (B : Flat T Q z O)

lemma onmul {U J K L : Type} [TopologicalSpace U] [Fintype K] {X : Set U}
    {M : U → Matrix J K ℂ} {N : U → Matrix K L ℂ} (m : ContinuousOn M X) (n : ContinuousOn N X) :
    ContinuousOn (fun u => M u * N u) X := by
  rw [continuousOn_iff_continuous_restrict] at *
  exact m.matrix_mul n

def adjust (X : (I → ℂ) ≃ₗ[ℂ] (T → ℂ)) : Flat I P z O where
  j x := A.j x * X.toLinearMap.toMatrix'
  c x := X.symm.toLinearMap.toMatrix' * A.c x
  cj := onmul A.cj continuousOn_const
  cc := onmul continuousOn_const A.cc
  inj x h := by
    intro a b e
    rw [←mulVec_mulVec,←mulVec_mulVec,LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec] at e
    exact X.injective (A.inj x h e)
  sur x h := by
    intro y
    obtain ⟨a,e⟩ := A.sur x h (X y)
    refine ⟨a,?_⟩
    rw [←mulVec_mulVec,e,LinearMap.toMatrix'_mulVec]
    exact X.symm_apply_apply _
  fac x h := by
    rw [A.fac _ h]
    apply mulVec_injective
    funext v
    simp only [←mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

def exp (x : Cn l) := (expand P (z x)).toMatrix' * A.j x
def coeff (ι : Slots n s q) (D : ℕ) (x : Cn l) :=
  A.c x * (contract P ι D (z x)).toMatrix'

lemma exp_apply (x v) : A.exp x *ᵥ v = expand P (z x) (A.j x *ᵥ v) := by
  rw [exp,←mulVec_mulVec,LinearMap.toMatrix'_mulVec]
lemma coeff_apply (ι : Slots n s q) (D x v) :
    A.coeff ι D x *ᵥ v = A.c x *ᵥ contract P ι D (z x) v := by
  rw [coeff,←mulVec_mulVec,LinearMap.toMatrix'_mulVec]

variable (ι : Slots n s q) (hD : ∀ a, P.a a ≤ D) {b : E → Cn l}
    (cb : Continuous b) (hb : ∀ x, b x ∈ O) (cz : ContinuousOn z O)
    (nz : ∀ x ∈ O, z x ≠ 0)

def rows : RowsAt T E (inflate P ι D) (z ∘ b) D where
  j := A.exp ∘ b
  c := A.coeff ι D ∘ b
  cz := cz.comp_continuous cb hb
  nz x := nz _ (hb x)
  cj := by
    have t : Continuous (z ∘ b) := cz.comp_continuous cb hb
    refine Continuous.matrix_mul ?_ (A.cj.comp_continuous cb hb)
    apply continuous_matrix
    intro i j
    simp only [LinearMap.toMatrix'_apply,expand,LinearMap.coe_mk,AddHom.coe_mk]
    exact (((continuous_apply _).comp t).pow _).mul continuous_const
  cc := by
    have t : Continuous (z ∘ b) := cz.comp_continuous cb hb
    refine Continuous.matrix_mul (A.cc.comp_continuous cb hb) ?_
    apply continuous_matrix
    intro i j
    simp only [LinearMap.toMatrix'_apply,contract,LinearMap.coe_mk,AddHom.coe_mk]
    exact continuous_finsetSum _ (fun k _ => (((continuous_apply k).comp t).pow _).mul continuous_const)
  inj x := by
    intro v w e
    rw [Function.comp_apply,exp_apply,exp_apply] at e
    exact A.inj _ (hb x) (expand_injective P (nz _ (hb x)) e)
  sur x := by
    intro y
    obtain ⟨v,e⟩ := A.sur _ (hb x) y
    obtain ⟨w,f⟩ := contract_surjective P ι D (nz _ (hb x)) v
    exact ⟨w,by rw [Function.comp_apply,coeff_apply,f,e]⟩
  fac x := by
    apply mulVec_injective
    funext v
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,←mulVec_mulVec,
      exp_apply,coeff_apply,←mulVecLin_apply,factor,LinearMap.comp_apply,LinearMap.comp_apply,
      A.fac _ (hb x),mulVecLin_apply,←mulVec_mulVec]
  deg := homogeneous_inflate P ι hD
end FrameRank.Flat
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage
open scoped ComplexOrder
noncomputable section
namespace FrameRank.RowsAt
variable {I E U : Type} [Fintype I] [DecidableEq I] [TopologicalSpace E] [TopologicalSpace U]
    {n p p' q D : ℕ}
    {M : Pol n p q} {N : Pol n p' q} {z : E → Cn (n+1)}
    (P : RowsAt I E M z D) (Q : RowsAt I E N z D)
    {d : Matrix (Fin p) (Fin p') ℂ} {δ : Matrix (Fin p') (Fin p) ℂ}
    {A B : Matrix I I ℂ} {x : E}

def gram (x : E) := P.columnMatrix x * (P.columnMatrix x)ᴴ
def inner (x : E) := (P.j x)ᴴ * P.j x

lemma gram_pos (x : E) : (P.gram x).PosDef := posdef_onto (P.column_sur x)
lemma inner_pos (x : E) : (P.inner x).PosDef := PosDef.conjTranspose_mul_self _ (P.inj x)
lemma gram_cont : Continuous P.gram := P.column_cont.matrix_mul P.column_cont.matrix_conjTranspose
lemma inner_cont : Continuous P.inner := P.cj.matrix_conjTranspose.matrix_mul P.cj

lemma fold_eq (hd : d * Q.j x = P.j x * A) (hδ : δ * P.j x = Q.j x * B) :
    foldMap (allColumns M (projPt (z x))) d δ * Q.j x =
      P.j x * flex A B (P.gram x) (Q.inner x) 0 := by
  rw [flex_start,foldMap,P.column_eq,←Matrix.mul_assoc δ,hδ,Matrix.add_mul,hd,Matrix.mul_add,
    conjTranspose_mul,conjTranspose_mul,gram,inner]
  simp only [Matrix.mul_assoc]

lemma fold_val (hd : d * Q.j x = P.j x * A) (hδ : δ * P.j x = Q.j x * B) (v) :
    foldMap (allColumns M (projPt (z x))) d δ *ᵥ (Q.j x *ᵥ v) =
      P.j x *ᵥ matrixMap (flex A B (P.gram x) (Q.inner x) 0) v := by
  rw [Matrix.mulVec_mulVec,P.fold_eq Q hd hδ,←Matrix.mulVec_mulVec]
  rfl

def deform (ι : C(U,E)) (F G : U → Matrix I I ℂ) (u : U × unitInterval) :=
  flex (F u.1) (G u.1) (P.gram (ι u.1)) (Q.inner (ι u.1)) u.2

lemma deform_cont {ι : C(U,E)} {F G : U → Matrix I I ℂ} (cf : Continuous F) (cg : Continuous G) :
    Continuous (P.deform Q ι F G) := by
  have g := P.gram_cont
  have h := Q.inner_cont
  unfold deform flex relax
  fun_prop

lemma deform_bij {ι : C(U,E)} {F G : U → Matrix I I ℂ}
    (d : ∀ u v, G u *ᵥ (F u *ᵥ v) = 0) (e : ∀ u v, F u *ᵥ v = 0 → ∃ y, G u *ᵥ y = v)
    (u : U) (t : unitInterval) : Function.Bijective (P.deform Q ι F G (u,t)).mulVec :=
  flex_bij (P.gram_pos _) (Q.inner_pos _) (d u) (e u) t
end FrameRank.RowsAt
end
end

section
open scoped ComplexOrder
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage
noncomputable section
namespace FrameRank
variable {I : Type} [Fintype I] [DecidableEq I]
  {n p p' s s' q D l : ℕ} {P : Presentation n p s} {Q : Presentation n p' s'}
  {d : Pol n p p'} {δ : Pol n p' p} {z : Cn l → Cn (n+1)} {O : Set (Cn l)}

lemma Flat.range (A : Flat I P z O) {x} (h : x ∈ O) :
    (PosForm.A P.A (z x)).mulVecLin.range = (A.j x).mulVecLin.range := by
  rw [A.fac x h]
  apply Submodule.ext
  intro u
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨A.c x *ᵥ v,Matrix.mulVec_mulVec _ _ _⟩
  rintro ⟨v,rfl⟩
  obtain ⟨w,e⟩ := A.sur x h v
  exact ⟨w,by rw [mulVecLin_apply,←mulVec_mulVec,e];rfl⟩

structure PairData (I : Type) [Fintype I]
    (P : Presentation n p s) (Q : Presentation n p' s')
    (d : Pol n p p') (δ : Pol n p' p) (z : Cn l → Cn (n+1)) (O : Set (Cn l)) where
  even : Flat I P z O
  odd : Flat I Q z O
  F : Cn l → Matrix I I ℂ
  G : Cn l → Matrix I I ℂ
  cf : ContinuousOn F O
  cg : ContinuousOn G O
  down : ∀ x ∈ O, A d (z x) * odd.j x = even.j x * F x
  up : ∀ x ∈ O, A δ (z x) * even.j x = odd.j x * G x
  nz : ∀ x ∈ O, z x ≠ 0
  cz : ContinuousOn z O
  exactOff : ∀ x ∈ O, x ≠ 0 → ExactAt P Q d δ (z x)

namespace PairData
variable (L : PairData I P Q d δ z O)
lemma compare {x} (h : x ∈ O) (n : x ≠ 0) (v : I → ℂ) :
    L.G x *ᵥ (L.F x *ᵥ v) = 0 ∧ (L.F x *ᵥ v = 0 → ∃ y, L.G x *ᵥ y = v) := by
  have a : L.odd.j x *ᵥ v ∈ (A Q.A (z x)).mulVecLin.range := by
    rw [L.odd.range h]
    exact LinearMap.mem_range_self _ _
  obtain ⟨_,b,c⟩ := L.exactOff x h n _ a
  rw [mulVec_mulVec _ (A d (z x)) (L.odd.j x),L.down _ h,←mulVec_mulVec,mulVec_mulVec,L.up _ h,←mulVec_mulVec] at b
  refine ⟨L.odd.inj x h (b.trans (mulVec_zero _).symm),?_⟩
  intro e
  obtain ⟨y,g,t⟩ := c (by rw [mulVec_mulVec,L.down _ h,←mulVec_mulVec,e,mulVec_zero])
  rw [L.even.range h] at g
  obtain ⟨u,rfl⟩ := g
  rw [mulVecLin_apply,mulVec_mulVec,L.up _ h,←mulVec_mulVec] at t
  exact ⟨u,L.odd.inj _ h t⟩

def fold (x : Cn l) := L.F x + (L.G x)ᴴ

lemma fold_inj {x} (h : x ∈ O) (n : x ≠ 0) : Function.Injective (L.fold x).mulVec := by
    have t := flex_inj (V:=(1 : Matrix I I ℂ)) (U:=1) PosDef.one PosDef.one
      (fun v => (L.compare h n v).1) (fun v => (L.compare h n v).2)
    simpa only [fold,Matrix.one_mul,Matrix.mul_one] using t

lemma cfold : ContinuousOn L.fold O := by
  rw [continuousOn_iff_continuous_restrict]
  exact (continuousOn_iff_continuous_restrict.mp L.cf).add
    (continuousOn_iff_continuous_restrict.mp L.cg).matrix_conjTranspose

end PairData
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap GradedImage HodgeMove LinkCap PosForm
noncomputable section
namespace FrameRank.Triv
variable {I J L M R E U : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype M] [Fintype R]
  [TopologicalSpace E] [TopologicalSpace U] {ι : C(U,E)}
variable {n d j : ℕ} {P : Triv (V n d) E R I} {Q : Triv (V n d) E R J}
    {A : Triv (V n d) E R L} {B : Triv (V n d) E R M}
    {w : U × unitInterval → Auto R} {F G f g : C(E,V n d → ℝ)}
    {H h : C(unitInterval × U,V n d → ℝ)} {z : Chain (j+1) E} {τ : Chain j U}
    {N : Set (V n d → ℝ)}

lemma zeroStack (a : ℂ) : a • (0 : MapTo (V n d) I) = 0 := by ext x i; simp

set_option maxHeartbeats 1800000 in
lemma transport (s : Four P Q A B) (cw : Continuous w) (hw : ∀ u t, Function.Bijective (w (u,t)))
    (r : Realizes ι P Q (fun u => w (u,0)) F G H)
    (e : Realizes ι A B (fun u => w (u,1)) f g h)
    (i : Function.Injective ι) (c : boundary j z = act j ι τ)
    (a : clutch f g h z τ ∉ vanish (j+1) (space n d (Fintype.card R)) N) :
    clutch F G H z τ ∉ vanish (j+1) (space n d (Fintype.card R)) N := by
  let Y := alignment ι s cw hw
  have a0 : Y.first 0 = F := by
    apply ContinuousMap.ext
    intro x
    change value ((mix s.left).raw (x,0)) = F x
    rw [mix_zero,stack_val,value_zero,add_zero,r.left]
  have b0 : Y.second 0 = G := by
    apply ContinuousMap.ext
    intro x
    change value ((mix s.right).raw (x,0)) = G x
    rw [mix_zero,stack_val,value_zero,add_zero,r.right]
  have c0 : Y.path 0 = H := by
    apply ContinuousMap.ext
    rintro ⟨t,u⟩
    change transition ((mix s.left).raw (ι u,0)) ((mix s.right).raw (ι u,0))
      ((mix s.left).viaW (mix s.right) (ι u,0) (w (u,0))) t = H (t,u)
    rw [mix_zero,mix_zero,mix_via_zero,r.path]
    simp only [transition,stack_smul,stack_add,zeroStack,add_zero,stack_val,value_zero]
  have a1 : Y.first 1 = f := by
    apply ContinuousMap.ext
    intro x
    change value ((mix s.left).raw (x,1)) = f x
    rw [mix_one,stack_val,value_zero,zero_add,e.left]
  have b1 : Y.second 1 = g := by
    apply ContinuousMap.ext
    intro x
    change value ((mix s.right).raw (x,1)) = g x
    rw [mix_one,stack_val,value_zero,zero_add,e.right]
  have c1 : Y.path 1 = h := by
    apply ContinuousMap.ext
    rintro ⟨t,u⟩
    change transition ((mix s.left).raw (ι u,1)) ((mix s.right).raw (ι u,1))
      ((mix s.left).viaW (mix s.right) (ι u,1) (w (u,1))) t = h (t,u)
    rw [mix_one,mix_one,mix_via_one,e.path]
    simp only [transition,stack_smul,stack_add,zeroStack,zero_add,stack_val,value_zero]
  have t := Y.diff i c N
  rw [a0,a1,b0,b1,c0,c1] at t
  intro b
  apply a
  simpa only [sub_sub_cancel] using (vanish _ _ _).sub_mem b t
end FrameRank.Triv
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage
noncomputable section
namespace FrameRank
variable {n p p' q s s' m : ℕ} {I : Type} [Fintype I]

lemma many_slots (n s s' m : ℕ) : ∃ q, ∃ ι : Slots n s q, ∃ κ : Slots n s' q, ∃ r : Fin m ↪ Fin q,
    (∀ i j, ι i ≠ κ j) ∧ (∀ i j, ι i ≠ r j) ∧ (∀ i j, κ i ≠ r j) := by
  obtain ⟨q,a,b,c⟩ := common_slots n s s'
  refine ⟨q+m,a.trans (Fin.castAddEmb m),b.trans (Fin.castAddEmb m),Fin.natAddEmb q,?_,?_,?_⟩
  · exact fun i j e => c i j ((Fin.castAddEmb m).injective e)
  · intro i j e
    have h := congrArg Fin.val e
    change (a i).val = q + j.val at h
    omega
  intro i j e
  have h := congrArg Fin.val e
  change (b i).val = q + j.val at h
  omega

def takeRow (n : ℕ) (r : Fin m ↪ Fin q) : V n q →L[ℂ] Cn m :=
  (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (r i))).comp
    (atLine (1 : Cn (n+1)))

lemma triple_sur {P : Presentation n p s} {Q : Presentation n p' s'}
    {ι : Slots n s q} {κ : Slots n s' q} {r : Fin m ↪ Fin q}
    (h : ∀ i j, ι i ≠ κ j) (a : ∀ i j, ι i ≠ r j) (b : ∀ i j, κ i ≠ r j)
    (D : ℕ) (z : Cn (n+1)) (nz : z ≠ 0)
    (u : Cn s) (v : Cn s') (w : Cn m) :
    ∃ x : V n q, contract P ι D z (x z) = u ∧ contract Q κ D z (x z) = v ∧ takeRow n r x = w := by
  classical
  obtain ⟨u',hu⟩ := contract_surjective P ι D nz u
  obtain ⟨v',hv⟩ := contract_surjective Q κ D nz v
  obtain ⟨A,e⟩ := atLine_sur (q:=q) nz u'
  obtain ⟨B,f⟩ := atLine_sur (q:=q) nz v'
  obtain ⟨C,g⟩ := atLine_sur (q:=q) (z:=(1 : Cn (n+1))) one_ne_zero (Function.extend r w 0)
  change A z = u' at e
  change B z = v' at f
  change C 1 = Function.extend r w 0 at g
  let d : Fin q → V n q := fun j => if ∃ i, ι i = j then A else if ∃ i, κ i = j then B else C
  let x : V n q := ContinuousLinearMap.pi fun j => (ContinuousLinearMap.proj j).comp (d j)
  have eq (y j) : x y j = d j y j := rfl
  refine ⟨x,?_,?_,?_⟩
  · rw [← hu]
    ext i
    simp only [contract,LinearMap.coe_mk,AddHom.coe_mk,eq]
    exact Finset.sum_congr rfl fun j _ => by simp [d,e]
  · rw [← hv]
    ext i
    simp only [contract,LinearMap.coe_mk,AddHom.coe_mk,eq]
    exact Finset.sum_congr rfl fun j _ => by simp [d,h,f]
  ext i
  change x 1 (r i) = _
  rw [eq]
  simp [d,a,b,g,r.injective.extend_apply]

structure Bank (I : Type) [Fintype I] (l : ℕ) (P : Presentation n p s) (Q : Presentation n p' s')
    (D : ℕ) where
  q : ℕ
  ι : Slots n s q
  κ : Slots n s' q
  sep : ∀ i j, ι i ≠ κ j
  X : V n q →L[ℂ] Block I l
  Y : V n q →L[ℂ] Block I l
  sur : ∀ z, z ≠ 0 → ∀ u v a b, ∃ x : V n q,
    contract P ι D z (x z) = u ∧ contract Q κ D z (x z) = v ∧ X x = a ∧ Y x = b

def reserve (I : Type) [Fintype I] (l : ℕ) (P : Presentation n p s) (Q : Presentation n p' s')
    (D : ℕ) : Nonempty (Bank I l P Q D) := by
  let T := Block I l × Block I l
  let e : Cn (finrank ℂ T) ≃L[ℂ] T := ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℂ)
  obtain ⟨q,ι,κ,r,h,a,b⟩ := many_slots n s s' (finrank ℂ T)
  let g := e.toContinuousLinearMap.comp (takeRow n r)
  refine ⟨q,ι,κ,h,(ContinuousLinearMap.fst ℂ _ _).comp g,(ContinuousLinearMap.snd ℂ _ _).comp g,?_⟩
  intro z nz u v y t
  obtain ⟨x,f,i,j⟩ := triple_sur (P:=P) (Q:=Q) h a b D z nz u v (e.symm (y,t))
  have w : g x = (y,t) := (congrArg e j).trans (e.apply_symm_apply _)
  exact ⟨x,f,i,congrArg Prod.fst w,congrArg Prod.snd w⟩
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage LinkCap
noncomputable section
namespace FrameRank
variable {I E U Y : Type} [Fintype I] [DecidableEq I]
    [TopologicalSpace E] [TopologicalSpace U] [TopologicalSpace Y]
    {n p p' s s' q D l : ℕ} {P : Presentation n p s} {Q : Presentation n p' s'}
    {d : Pol n p p'} {δ : Pol n p' p} {z : Cn l → Cn (n+1)} {O : Set (Cn l)}
    {L : PairData I P Q d δ z O}

structure PatchRows (L : PairData I P Q d δ z O) (ι : Slots n s q) (κ : Slots n s' q)
    (i : C(U,E)) (b : E → Cn l) (D : ℕ) where
  cb : Continuous b
  hb : ∀ x, b x ∈ O
  nb : ∀ u, b (i u) ≠ 0
  hD : ∀ a, P.a a ≤ D
  hD' : ∀ a, Q.a a ≤ D
  hd : Graded P Q d
  hδ : Graded Q P δ

namespace PatchRows
variable {ι : Slots n s q} {κ : Slots n s' q} {i : C(U,E)} {b : E → Cn l}
    (R : PatchRows L ι κ i b D)

def even := L.even.rows ι R.hD R.cb R.hb L.cz L.nz
def odd := L.odd.rows κ R.hD' R.cb R.hb L.cz L.nz

lemma expand_down (x) :
    GradedImage.lift P Q d (projPt (z (b x))) * R.odd.j x = R.even.j x * L.F (b x) := by
  apply mulVec_injective
  funext v
  rw [←mulVec_mulVec,←mulVec_mulVec]
  change GradedImage.lift P Q d _ *ᵥ (L.odd.exp (b x) *ᵥ v) =
    L.even.exp (b x) *ᵥ (L.F (b x) *ᵥ v)
  rw [Flat.exp_apply,Flat.exp_apply,lift_expand _ _ R.hd (L.nz _ (R.hb _)),
    mulVec_mulVec,L.down _ (R.hb _),←mulVec_mulVec]

lemma expand_up (x) :
    GradedImage.lift Q P δ (projPt (z (b x))) * R.even.j x = R.odd.j x * L.G (b x) := by
  apply mulVec_injective
  funext v
  rw [←mulVec_mulVec,←mulVec_mulVec]
  change GradedImage.lift Q P δ _ *ᵥ (L.even.exp (b x) *ᵥ v) =
    L.odd.exp (b x) *ᵥ (L.G (b x) *ᵥ v)
  rw [Flat.exp_apply,Flat.exp_apply,lift_expand _ _ R.hδ (L.nz _ (R.hb _)),
    mulVec_mulVec,L.up _ (R.hb _),←mulVec_mulVec]

def motion := R.even.deform R.odd i (L.F ∘ b ∘ i) (L.G ∘ b ∘ i)
def start (u : U) := R.motion (u,0)
lemma moves : Moves R.start (fun u => L.fold (b (i u))) := by
  refine ⟨R.motion,R.even.deform_cont R.odd
    (L.cf.comp_continuous (R.cb.comp i.continuous) (fun u => R.hb _))
    (L.cg.comp_continuous (R.cb.comp i.continuous) (fun u => R.hb _)),?_,fun _ => rfl,
    fun _ => flex_end _ _ _ _⟩
  exact R.even.deform_bij R.odd
    (fun u v => (L.compare (R.hb _) (R.nb u) v).1)
    (fun u v => (L.compare (R.hb _) (R.nb u) v).2)

lemma realizes (f : C(E,HSpace n)) (g : C(U,Y)) (y : C(Y,HSpace n))
    (he : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = y u)
    (eq : ∀ x, f x = projPt (z (b x))) (link : ∀ u, y (g u) = f (i u)) :
    Triv.Realizes i R.even.localRows R.odd.localRows (fun u => matrixMap (R.start u))
      ((classify (inflate P ι D)).comp f) ((classify (inflate Q κ D)).comp f)
      ((clutchPath P Q ι κ d δ y D he).comp (lifted g)) := by
  constructor
  · intro x;rw [ContinuousMap.comp_apply,eq];exact R.even.form x
  · intro x;rw [ContinuousMap.comp_apply,eq];exact R.odd.form x
  intro t u
  change classify (pencil (inflate P ι D) (inflate Q κ D)
    (parity P Q ι d δ D (y (g u))) (α t) (β t) (γ t)) (y (g u)) = _
  rw [link,eq]
  exact R.even.via_eq R.odd (x:=i u) (T:=parity P Q ι d δ D (projPt (z (b (i u)))))
    (w:=matrixMap (R.start u)) (R.even.fold_val R.odd (R.expand_down _) (R.expand_up _)) t
end PatchRows
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage HodgeMove LinkCap
noncomputable section
namespace FrameRank
variable {I J L M T E U : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype M]
    [Fintype T] [DecidableEq T] [TopologicalSpace E] [TopologicalSpace U] {n q j : ℕ}

lemma compare_moves {ι : C(U,E)} {P : Triv (V n q) E T I} {Q : Triv (V n q) E T J}
    {A : Triv (V n q) E T L} {B : Triv (V n q) E T M}
    {W W' : U → Matrix T T ℂ} {F G f g : C(E,V n q → ℝ)}
    {H h : C(unitInterval × U,V n q → ℝ)} {z : Chain (j+1) E} {τ : Chain j U}
    {N : Set (V n q → ℝ)}
    (s : Triv.Four P Q A B) (m : Moves W W')
    (r : Triv.Realizes ι P Q (fun u => matrixMap (W u)) F G H)
    (e : Triv.Realizes ι A B (fun u => matrixMap (W' u)) f g h)
    (i : Function.Injective ι) (c : boundary j z = act j ι τ)
    (a : clutch f g h z τ ∉ vanish (j+1) (space n q (Fintype.card T)) N) :
    clutch F G H z τ ∉ vanish (j+1) (space n q (Fintype.card T)) N := by
  obtain ⟨w,cw,bw,e0,e1⟩ := m
  refine Triv.transport (ι:=ι) (w:=fun u => matrixMap (w u)) (F:=F) (G:=G) (H:=H)
    (f:=f) (g:=g) (h:=h) s (matrixMap_cont cw) bw ?_ ?_ i c a
  · simpa only [e0] using r
  simpa only [e1] using e

variable {p p' s s' D l : ℕ} {P : Presentation n p s} {Q : Presentation n p' s'}
    {d : Pol n p p'} {δ : Pol n p' p} {z : Cn l → Cn (n+1)} {O : Set (Cn l)}
    {R : PairData T P Q d δ z O} {W : Set (HSpace l)}
namespace Bank
open ModelDisk

variable (A : Bank T l P Q D)

lemma both : Function.Surjective (A.X.prod A.Y) := by
  intro x
  obtain ⟨v,_,_,a,b⟩ := A.sur 1 one_ne_zero 0 0 x.1 x.2
  exact ⟨v,Prod.ext a b⟩

lemma left : Function.Surjective A.X := by
  intro x
  obtain ⟨v,h⟩ := A.both (x,0)
  exact ⟨v,congrArg Prod.fst h⟩

lemma right : Function.Surjective A.Y := by
  intro x
  obtain ⟨v,h⟩ := A.both (0,x)
  exact ⟨v,congrArg Prod.snd h⟩

lemma four {m u : T → ℕ} (M : ModelDisk l W)
    (r : PatchRows R A.ι A.κ (inclU l W) M.b D)
    (f : Leaves m → Cn (l+1) →L[ℂ] ℂ) (g : Leaves u → Cn (l+1) →L[ℂ] ℂ) :
    Triv.Four r.even.localRows r.odd.localRows (M.rows (bundle f A.X A.left))
      (M.rows (bundle g A.Y A.right)) := by
  intro x h i j k
  obtain ⟨a,ha⟩ := R.even.sur _ (r.hb x) h
  obtain ⟨b,hb⟩ := R.odd.sur _ (r.hb x) i
  obtain ⟨c,hc⟩ := sections_sur f (M.nz x) j
  obtain ⟨e,he⟩ := sections_sur g (M.nz x) k
  obtain ⟨v,p,q,g1,g2⟩ := A.sur _ (R.nz _ (r.hb x)) a b c e
  refine ⟨v,?_,?_,?_,?_⟩
  · change R.even.coeff A.ι D (M.b x) *ᵥ v (z (M.b x)) = h
    rw [Flat.coeff_apply,p,ha]
  · change R.odd.coeff A.κ D (M.b x) *ᵥ v (z (M.b x)) = i
    rw [Flat.coeff_apply,q,hb]
  · exact (congrArg (sections f (M.v x)) g1).trans hc
  exact (congrArg (sections g (M.v x)) g2).trans he
end Bank
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage HodgeMove LinkCap
noncomputable section
namespace FrameRank.Bank
open ModelDisk
variable {T : Type} [Fintype T] [DecidableEq T]
    {n p p' s s' D l k : ℕ} {P : Presentation n p s} {Q : Presentation n p' s'}
    {d : Pol n p p'} {δ : Pol n p' p} {z : Cn (l+1) → Cn (n+1)} {O : Set (Cn (l+1))}
    {R : PairData T P Q d δ z O} {W : Set (HSpace (l+1))}
    (A : Bank T (l+1) P Q D)

set_option maxHeartbeats 600000 in
theorem local_hit (P₀ : Bott T (l+1)) (card : Fintype.card T = k+(l+1))
    (M : ModelDisk (l+1) W) (o : IsOpen W) (p₀ : pole (l+1) ∈ W)
    (r : PatchRows R A.ι A.κ (inclU (l+1) W) M.b D)
    (m : Moves (fun u => R.fold (M.b (inclU (l+1) W u)))
      (fun u => P₀.W (coordinates (M.v (inclU (l+1) W u)))))
    {F G : C(↥(CP (l+1) ∩ W),V n A.q → ℝ)}
    {H : C(unitInterval × U (l+1) W,V n A.q → ℝ)}
    (e : Triv.Realizes (inclU (l+1) W) r.even.localRows r.odd.localRows
      (fun u => matrixMap (r.start u)) F G H) :
    ∃ (S : Param n (k+1) A.q) (u : Chain (2*l+2) ↥(CP (l+1) ∩ W))
      (v : Chain (2*l+1) (U (l+1) W)),
      Function.Injective S.flip ∧ boundary (2*l+1) u = act (2*l+1) (inclU (l+1) W) v ∧
      clutch F G H u v ∉ vanish (2*l+2) (space n A.q (Fintype.card T))
        (space n A.q (Fintype.card T) ∩ regular S) := by
  obtain ⟨f,hf⟩ := strong_exists (Leaves P₀.m) (l+1)
  obtain ⟨g,hg⟩ := strong_exists (Leaves P₀.n) (l+1)
  obtain ⟨S,s,t⟩ := P₀.hit A.left A.right A.both card hf hg
  obtain ⟨z,τ,hz,b,h⟩ := t W o p₀
  rw [← card] at h
  obtain ⟨u,v,uv,nu⟩ := pull_disk hz b h
  refine ⟨S,u,v,s,uv,?_⟩
  exact compare_moves (A.four M r f g) (r.moves.trans m) e
    (M.represents P₀ (bundle f A.X A.left) (bundle g A.Y A.right))
    (restrict_inj _) uv nu
end FrameRank.Bank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage HodgeMove LinkCap
noncomputable section
namespace FrameRank
variable {E U Y : Type} [TopologicalSpace E] [TopologicalSpace U] [TopologicalSpace Y]
    {n j : ℕ} {X K W : Set (HSpace n)} {ι : C(U,E)} {f : C(E,HSpace n)}
    {g : C(U,↥(X ∩ Kᶜ))}

lemma push_disk {a b : C(HSpace n,Y)} {H : C(unitInterval × ↥(X ∩ Kᶜ),Y)}
    {G R : Set Y}
    (h : ∀ x, f x ∈ X ∩ W) (l : ∀ u, incl (X ∩ Kᶜ) (g u) = f (ι u))
    {v : Chain (j+1) E} {u : Chain j U} (e : boundary j v = act j ι u)
    (t : clutch (a.comp f) (b.comp f) (H.comp (lifted g)) v u ∉ vanish (j+1) G R) :
    ∃ (z : Chain (j+1) (HSpace n)) (τ : Chain j ↥(X ∩ Kᶜ)),
      On (X ∩ W) z ∧ boundary j z = act j (incl (X ∩ Kᶜ)) τ ∧
      clutch a b H z τ ∉ vanish (j+1) G R := by
  refine ⟨act (j+1) f v,act j g u,act_in _ (fun x _ => h x) _ (On.univ _),?_,?_⟩
  · have eq : (incl (X ∩ Kᶜ)).comp g = f.comp ι := ContinuousMap.ext l
    rw [show boundary j = WordPrism.edge j from rfl,←act_boundary,
      show WordPrism.edge j v = _ from e,←comp_act,←comp_act,eq]
  rw [clutch_act]; exact t

open ModelDisk
lemma push_chart {l : ℕ} {O : Set (Cn l)} {D : Set (HSpace l)}
    {z : Cn l → Cn (n+1)} (M : ModelDisk l D) (h : ∀ x, M.b x ∈ O)
    (cz : ContinuousOn z O) (nz : ∀ x ∈ O, z x ≠ 0)
    (inside : ∀ x ∈ O, projPt (z x) ∈ X ∩ W)
    (outside : ∀ x ∈ O, x ≠ 0 → projPt (z x) ∉ K) :
    ∃ (f : C(↥(CP l ∩ D),HSpace n)) (g : C(ModelDisk.U l D,↥(X ∩ Kᶜ))),
      (∀ x, f x = projPt (z (M.b x))) ∧ (∀ x, f x ∈ X ∩ W) ∧
      ∀ u, incl (X ∩ Kᶜ) (g u) = f (inclU l D u) := by
  have c : Continuous (projPt ∘ z ∘ M.b) := continuous_iff_continuousAt.mpr fun x =>
    (proj_diff (nz _ (h x))).continuousAt.comp (f:=z ∘ M.b) (cz.comp_continuous M.cb h).continuousAt
  let F : C(↥(CP l ∩ D),HSpace n) := ⟨_,c⟩
  have hf : ∀ x, F x ∈ X ∩ W := fun x => inside _ (h x)
  let Y := F.comp (inclU l D)
  have mem : ∀ u, Y u ∈ X ∩ Kᶜ := fun u =>
    ⟨(hf _).1,outside _ (h _) (M.puncture u)⟩
  exact ⟨F,⟨fun u => ⟨Y u,mem u⟩,Y.continuous.subtype_mk _⟩,fun _ => rfl,hf,fun _ => rfl⟩
end FrameRank
end
end

section
open Module Matrix
noncomputable section
namespace FrameRank
variable {I V W : Type} [Fintype I] [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- Split representatives for homology and boundary vectors on one side of a two-periodic complex. -/
structure Side (D : V →ₗ[ℂ] W) (B : W →ₗ[ℂ] V)
    (π : V →ₗ[ℂ] (I → ℂ)) (s : (I → ℂ) →ₗ[ℂ] V) : Prop where
  ps : ∀ x, π (s x) = x
  cycle : ∀ x, D (s x) = 0
  bdy : ∀ x, π (B x) = 0
  square : ∀ x, D (B x) = 0
  ker : ∀ x, D x = 0 → π x = 0 → ∃ y, B y = x

namespace Side
variable {D : V →ₗ[ℂ] W} {B : W →ₗ[ℂ] V}
    {π : V →ₗ[ℂ] (I → ℂ)} {s : (I → ℂ) →ₗ[ℂ] V}

abbrev Idx (D : V →ₗ[ℂ] W) := Fin (finrank ℂ D.range)
def coord (D : V →ₗ[ℂ] W) : (Idx D → ℂ) ≃ₗ[ℂ] D.range :=
  LinearEquiv.ofFinrankEq _ _ (finrank_fin_fun ℂ)
def rep (D : V →ₗ[ℂ] W) := D.range.subtype.comp (coord D).toLinearMap
lemma rep_inj (D : V →ₗ[ℂ] W) : Function.Injective (rep D) :=
  Subtype.val_injective.comp (coord D).injective
lemma rep_hit (D : V →ₗ[ℂ] W) (x : V) : ∃ u, rep D u = D x := by
  obtain ⟨v,e⟩ := (coord D).surjective (D.rangeRestrict x)
  exact ⟨v,congrArg Subtype.val e⟩

def lift (D : V →ₗ[ℂ] W) (π : V →ₗ[ℂ] (I → ℂ)) (s : (I → ℂ) →ₗ[ℂ] V) :
    (Idx D → ℂ) →ₗ[ℂ] V :=
  (LinearMap.id - s.comp π).comp
    ((D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict).choose.comp
      (coord D).toLinearMap)

variable (h : Side D B π s)
include h

lemma lift_eq (u) : D (lift D π s u) = rep D u := by
  dsimp only [lift,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]
  rw [map_sub,h.cycle,sub_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun
    (D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict).choose_spec (coord D u))

lemma kill_lift (u) : π (lift D π s u) = 0 := by
  dsimp only [lift,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]
  rw [map_sub,h.ps,sub_self]
lemma kill_rep (u) : π (rep B u) = 0 := by
  obtain ⟨v,hv⟩ := (coord B u).property
  change π (coord B u).val = 0
  rw [←hv,h.bdy]
lemma cycle_rep (u) : D (rep B u) = 0 := by
  obtain ⟨v,hv⟩ := (coord B u).property
  change D (coord B u).val = 0
  rw [←hv,h.square]

lemma dec_zero {x y z} (e : s x + rep B y + lift D π s z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have a := congrArg π e
  rw [map_add,map_add,h.ps,h.kill_rep,h.kill_lift,map_zero,add_zero,add_zero] at a
  have b := congrArg D e
  rw [map_add,map_add,h.cycle,h.cycle_rep,h.lift_eq,map_zero,zero_add,zero_add] at b
  have q : z = 0 := rep_inj D (b.trans (map_zero _).symm)
  rw [a,q,map_zero,map_zero,zero_add,add_zero] at e
  exact ⟨a,rep_inj B (e.trans (map_zero _).symm),q⟩

lemma dec_hit (v : V) : ∃ x y z, s x + rep B y + lift D π s z = v := by
  obtain ⟨z,hz⟩ := rep_hit D v
  obtain ⟨b,e⟩ := h.ker (v - s (π v) - lift D π s z)
    (by rw [map_sub,map_sub,h.cycle,h.lift_eq,hz,sub_zero,sub_self])
    (by rw [map_sub,map_sub,h.ps,h.kill_lift,sub_self,sub_zero])
  obtain ⟨y,hy⟩ := rep_hit B b
  exact ⟨π v,y,z,by rw [hy,e]; abel⟩
end Side
end FrameRank
end
end

section
open Module Matrix
noncomputable section
namespace FrameRank.Symbols
variable {I T : Type} [Fintype I] [Fintype T] {l : ℕ} {P : Bott I l} {F G : Cn l → Matrix T T ℂ}
    (S : Symbols P F G)
open Side
lemma even : Side (G 0).mulVecLin (F 0).mulVecLin S.πE S.sE :=
  ⟨S.pE,S.cE,S.bE,S.sqE,S.exE⟩
lemma odd : Side (F 0).mulVecLin (G 0).mulVecLin S.πO S.sO :=
  ⟨S.pO,S.cO,S.bO,S.sqO,S.exO⟩

abbrev Spare (F G : Cn l → Matrix T T ℂ) := Idx (F 0).mulVecLin ⊕ Idx (G 0).mulVecLin
abbrev Total (I : Type) (F G : Cn l → Matrix T T ℂ) := I ⊕ Spare F G

def e : (Total I F G → ℂ) →ₗ[ℂ] (T → ℂ) where
  toFun u := S.sE (u ∘ Sum.inl) + Side.rep (F 0).mulVecLin (fun j => u (.inr (.inl j))) +
    Side.lift (G 0).mulVecLin S.πE S.sE (fun j => u (.inr (.inr j)))
  map_add' a b := by
    simp only [Pi.add_comp,Pi.add_apply,← Pi.add_def,map_add]
    abel
  map_smul' a b := by
    simp only [Pi.smul_comp,Pi.smul_apply,← Pi.smul_def,map_smul,RingHom.id_apply,smul_add]

def o : (Total I F G → ℂ) →ₗ[ℂ] (T → ℂ) where
  toFun u := S.sO (u ∘ Sum.inl) + Side.rep (G 0).mulVecLin (fun j => u (.inr (.inr j))) +
    Side.lift (F 0).mulVecLin S.πO S.sO (fun j => u (.inr (.inl j)))
  map_add' a b := by
    simp only [Pi.add_comp,Pi.add_apply,← Pi.add_def,map_add]
    abel
  map_smul' a b := by
    simp only [Pi.smul_comp,Pi.smul_apply,← Pi.smul_def,map_smul,RingHom.id_apply,smul_add]

lemma e_val (u) : S.e u = S.sE (u ∘ Sum.inl) +
    Side.rep (F 0).mulVecLin (fun j => u (.inr (.inl j))) +
    Side.lift (G 0).mulVecLin S.πE S.sE (fun j => u (.inr (.inr j))) := rfl
lemma o_val (u) : S.o u = S.sO (u ∘ Sum.inl) +
    Side.rep (G 0).mulVecLin (fun j => u (.inr (.inr j))) +
    Side.lift (F 0).mulVecLin S.πO S.sO (fun j => u (.inr (.inl j))) := rfl

lemma e_bij : Function.Bijective S.e := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v h
    obtain ⟨a,b,c⟩ := S.even.dec_zero h
    funext i
    rcases i with i|i|i
    · exact congrFun a i
    · exact congrFun b i
    exact congrFun c i
  intro v
  obtain ⟨x,y,z,h⟩ := S.even.dec_hit v
  exact ⟨Sum.elim x (Sum.elim y z),h⟩

lemma o_bij : Function.Bijective S.o := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v h
    obtain ⟨a,b,c⟩ := S.odd.dec_zero h
    funext i
    rcases i with i|i|i
    · exact congrFun a i
    · exact congrFun c i
    exact congrFun b i
  intro v
  obtain ⟨x,y,z,h⟩ := S.odd.dec_hit v
  exact ⟨Sum.elim x (Sum.elim z y),h⟩

def E := LinearEquiv.ofBijective S.e S.e_bij
def O := LinearEquiv.ofBijective S.o S.o_bij
lemma E_val (v) : S.E v = S.e v := rfl
lemma O_val (v) : S.O v = S.o v := rfl
lemma E_inv (v i) : S.E.symm v (.inl i) = S.πE v i := by
  obtain ⟨u,rfl⟩ := S.E.surjective v
  rw [LinearEquiv.symm_apply_apply,S.E_val,S.e_val,map_add,map_add,S.pE,
    S.even.kill_rep,S.even.kill_lift,add_zero,add_zero]
  rfl
lemma O_inv (v i) : S.O.symm v (.inl i) = S.πO v i := by
  obtain ⟨u,rfl⟩ := S.O.surjective v
  rw [LinearEquiv.symm_apply_apply,S.O_val,S.o_val,map_add,map_add,S.pO,
    S.odd.kill_rep,S.odd.kill_lift,add_zero,add_zero]
  rfl
end FrameRank.Symbols
end
end

section
open Module Matrix
noncomputable section
namespace FrameRank.Symbols
variable {I T : Type} [Fintype I] [Fintype T] {l : ℕ} {P : Bott I l} {F G : Cn l → Matrix T T ℂ}
    (S : Symbols P F G)

lemma fold_down (u : Total I F G → ℂ) : S.E.symm (F 0 *ᵥ S.O u) =
    Sum.elim (0 : I → ℂ) (Sum.elim (fun i => u (.inr (.inl i))) (0 : Side.Idx (G 0).mulVecLin → ℂ)) := by
  apply S.E.injective
  rw [LinearEquiv.apply_symm_apply,S.E_val,S.O_val,S.o_val,S.e_val]
  change (F 0).mulVecLin _ = S.sE 0 +
    Side.rep (F 0).mulVecLin (fun i => u (.inr (.inl i))) +
    Side.lift (G 0).mulVecLin S.πE S.sE 0
  rw [map_add,map_add,S.odd.cycle,S.odd.cycle_rep,S.odd.lift_eq,map_zero,map_zero,
    zero_add,zero_add,add_zero]

lemma fold_up (u : Total I F G → ℂ) : S.O.symm (G 0 *ᵥ S.E u) =
    Sum.elim (0 : I → ℂ) (Sum.elim (0 : Side.Idx (F 0).mulVecLin → ℂ) (fun i => u (.inr (.inr i)))) := by
  apply S.O.injective
  rw [LinearEquiv.apply_symm_apply,S.O_val,S.E_val,S.e_val,S.o_val]
  change (G 0).mulVecLin _ = S.sO 0 +
    Side.rep (G 0).mulVecLin (fun i => u (.inr (.inr i))) +
    Side.lift (F 0).mulVecLin S.πO S.sO 0
  rw [map_add,map_add,S.even.cycle,S.even.cycle_rep,S.even.lift_eq,map_zero,map_zero,
    zero_add,zero_add,add_zero]

variable [DecidableEq I] [DecidableEq T]
def mat (X : (Total I F G → ℂ) ≃ₗ[ℂ] (T → ℂ)) := X.toLinearMap.toMatrix'
def inv (X : (Total I F G → ℂ) ≃ₗ[ℂ] (T → ℂ)) := X.symm.toLinearMap.toMatrix'

lemma mat_apply (X : (Total I F G → ℂ) ≃ₗ[ℂ] (T → ℂ)) (v) : mat X *ᵥ v = X v := by
  rw [mat,LinearMap.toMatrix'_mulVec];rfl
lemma inv_apply (X : (Total I F G → ℂ) ≃ₗ[ℂ] (T → ℂ)) (v) : inv X *ᵥ v = X.symm v := by
  rw [inv,LinearMap.toMatrix'_mulVec];rfl

def change (X Y : (Total I F G → ℂ) ≃ₗ[ℂ] (T → ℂ)) (A : Matrix T T ℂ) :=
  inv X * A * mat Y
lemma change_apply (X Y : (Total I F G → ℂ) ≃ₗ[ℂ] (T → ℂ)) (A : Matrix T T ℂ) (v) :
    change X Y A *ᵥ v = X.symm (A *ᵥ Y v) := by
  rw [change,←mulVec_mulVec,←mulVec_mulVec,inv_apply,mat_apply]
lemma change_entry (X Y : (Total I F G → ℂ) ≃ₗ[ℂ] (T → ℂ)) (A : Matrix T T ℂ) (i j) :
    change X Y A i j = X.symm (A *ᵥ Y (Pi.single j 1)) i := by
  rw [← change_apply,mulVec_single_one]
  rfl

def down (x) := change S.E S.O (F x)
def up (x) := change S.O S.E (G x)

lemma split_coordinate {J K : Type} [DecidableEq J] [DecidableEq K]
    (i j : I ⊕ (J ⊕ K)) :
    Sum.elim (0 : I → ℂ)
      (Sum.elim (fun r : J => (Pi.single j 1 : I ⊕ (J ⊕ K) → ℂ) (.inr (.inl r))) (0 : K → ℂ)) i +
    star (Sum.elim (0 : I → ℂ)
      (Sum.elim (0 : J → ℂ) (fun r : K => (Pi.single i 1 : I ⊕ (J ⊕ K) → ℂ) (.inr (.inr r)))) j) =
    (Bott.block (0 : Matrix I I ℂ)) i j := by
  rcases i with i|i|i <;> rcases j with j|j|j <;>
    simp [Bott.block,Pi.single_apply,Matrix.one_apply,eq_comm]

lemma split_base : S.down 0 + (S.up 0)ᴴ = Bott.block (0 : Matrix I I ℂ) := by
  ext i j
  rw [Matrix.add_apply,conjTranspose_apply,down,up,change_entry,change_entry,S.fold_down,S.fold_up]
  exact split_coordinate i j

lemma e_unit (j : I) : S.E (Pi.single (.inl j) 1) = S.sE (Pi.single j 1) := by
  rw [S.E_val,S.e_val]
  have t : (Pi.single (Sum.inl j) (1:ℂ) : Total I F G → ℂ) ∘ Sum.inl = Pi.single j 1 := by
    funext i; simp [Pi.single_apply]
  simp [t,Pi.single_apply,show (fun _ : Side.Idx (F 0).mulVecLin => (0:ℂ)) = 0 from rfl,
    show (fun _ : Side.Idx (G 0).mulVecLin => (0:ℂ)) = 0 from rfl]

lemma o_unit (j : I) : S.O (Pi.single (.inl j) 1) = S.sO (Pi.single j 1) := by
  rw [S.O_val,S.o_val]
  have t : (Pi.single (Sum.inl j) (1:ℂ) : Total I F G → ℂ) ∘ Sum.inl = Pi.single j 1 := by
    funext i; simp [Pi.single_apply]
  simp [t,Pi.single_apply,show (fun _ : Side.Idx (F 0).mulVecLin => (0:ℂ)) = 0 from rfl,
    show (fun _ : Side.Idx (G 0).mulVecLin => (0:ℂ)) = 0 from rfl]

lemma jac_down (v i j) : change S.E S.O (S.dF v) (.inl i) (.inl j) = P.W (v,0) i j := by
  rw [change_entry,S.E_inv,S.o_unit,S.symbolF,mulVec_single_one];rfl
lemma jac_up (v i j) : change S.O S.E (S.dG v) (.inl i) (.inl j) = P.U (v,0) i j := by
  rw [change_entry,S.O_inv,S.e_unit,S.symbolG,mulVec_single_one];rfl
end FrameRank.Symbols
end
end

section
open Module Matrix
noncomputable section
namespace FrameRank
variable {I T : Type} [Fintype I] [Fintype T] {l : ℕ}

lemma jet_mat {F G : Family T l} (A : Matrix I T ℂ) (B : Matrix T I ℂ)
    (d : ∀ i j, DifferentiableAt ℂ (fun z => F z i j) 0)
    (e : ∀ v i j, fderiv ℂ (fun z => F z i j) 0 v = G v i j) :
    ∃ L : Jet I l, (∀ i j, HasFDerivAt (fun z => (A * F z * B) i j) (L i j) 0) ∧
      ∀ v i j, L i j v = (A * G v * B) i j := by
  let L (i j) := ∑ k, ∑ h, (A i h * B k j) • fderiv ℂ (fun z => F z h k) 0
  have formula (X : Matrix T T ℂ) (i j) :
      (A * X * B) i j = ∑ k, ∑ h, (A i h * B k j) • X h k := by
    simp only [Matrix.mul_apply,Finset.sum_mul,smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by ring
  refine ⟨fun i j => (L i j).restrictScalars ℝ,?_,?_⟩
  · intro i j
    have q : HasFDerivAt (fun z => (A * F z * B) i j) (L i j) 0 := by
      simp only [formula]
      exact HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun h _ =>
        (d h k).hasFDerivAt.const_smul (A i h * B k j)
    exact q.restrictScalars ℝ
  intro v i j
  change L i j v = _
  simp only [L,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,e,formula]

lemma jet_sum {F G : Family T l} {L M : Jet T l}
    (d : ∀ i j, HasFDerivAt (fun z => F z i j) (L i j) 0)
    (e : ∀ i j, HasFDerivAt (fun z => G z i j) (M i j) 0) :
    ∃ N : Jet T l, (∀ i j, HasFDerivAt (fun z => (F z + (G z)ᴴ) i j) (N i j) 0) ∧
      ∀ v i j, N i j v = L i j v + star (M j i v) := by
  let u := Complex.conjCLE.toContinuousLinearMap
  refine ⟨fun i j => L i j + u.comp (M j i),?_,fun _ _ _ => rfl⟩
  intro i j
  exact (d i j).add (u.hasFDerivAt.comp 0 (e j i))
end FrameRank
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage
noncomputable section
namespace FrameRank.ChartData
open Symbols
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    {n p p' s s' l : ℕ} {P : Presentation n p s} {Q : Presentation n p' s'}
    {d : Pol n p p'} {δ : Pol n p' p} {z : Cn l → Cn (n+1)} {O : Set (Cn l)}
    {B : Bott I l} (C : ChartData T B P Q d δ z O)
    (nz : ∀ x ∈ O, z x ≠ 0) (cz : ContinuousOn z O)
    (ex : ∀ x ∈ O, x ≠ 0 → ExactAt P Q d δ (z x))

lemma changed {T' : Type} [Fintype T'] [DecidableEq T']
    {J : Matrix (Fin p) T ℂ} {K : Matrix (Fin p') T ℂ} {M : Matrix (Fin p) (Fin p') ℂ}
    {N : Matrix T T ℂ} (h : M * K = J * N)
    (X Y : (T' → ℂ) ≃ₗ[ℂ] (T → ℂ)) :
    M * (K * Y.toLinearMap.toMatrix') =
      J * X.toLinearMap.toMatrix' *
        (X.symm.toLinearMap.toMatrix' * N * Y.toLinearMap.toMatrix') := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mul_assoc,h]
  simp only [←mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

def adapted : PairData (Total I C.F C.G) P Q d δ z O where
  even := C.even.adjust C.symbol.E
  odd := C.odd.adjust C.symbol.O
  F := C.symbol.down
  G := C.symbol.up
  cf := Flat.onmul (Flat.onmul continuousOn_const C.cf) continuousOn_const
  cg := Flat.onmul (Flat.onmul continuousOn_const C.cg) continuousOn_const
  down x h := changed (C.down x h) C.symbol.E C.symbol.O
  up x h := changed (C.up x h) C.symbol.O C.symbol.E
  nz := nz
  cz := cz
  exactOff := ex

theorem jet :
    ∃ L : Jet (Total I C.F C.G) l,
      (∀ i j, HasFDerivAt (fun x => (C.adapted nz cz ex).fold x i j) (L i j) 0) ∧
      ∀ x i j, L (.inl i) (.inl j) x = B.principal x i j := by
  obtain ⟨a,da,ea⟩ := jet_mat (inv C.symbol.E) (mat C.symbol.O)
    (G:=C.symbol.dF) C.symbol.diffF C.symbol.jacF
  obtain ⟨b,db,eb⟩ := jet_mat (inv C.symbol.O) (mat C.symbol.E)
    (G:=C.symbol.dG) C.symbol.diffG C.symbol.jacG
  obtain ⟨L,dL,e⟩ := jet_sum (F:=C.symbol.down) (G:=C.symbol.up) da db
  refine ⟨L,dL,fun x i j => ?_⟩
  rw [e,ea,eb]
  exact congrArg₂ (· + ·) (C.symbol.jac_down x i j)
    (congrArg star (C.symbol.jac_up x j i))

lemma card : Fintype.card (Total I C.F C.G) = Fintype.card T := by
  simpa only [finrank_pi] using C.symbol.E.finrank_eq
end FrameRank.ChartData
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage
noncomputable section
namespace FrameRank.ChartData
open Symbols ModelDisk
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    {n p p' s s' l : ℕ} {P : Presentation n p s} {Q : Presentation n p' s'}
    {d : Pol n p p'} {δ : Pol n p' p} {z : Cn l → Cn (n+1)} {O : Set (Cn l)}
    {B : Bott I l} (C : ChartData T B P Q d δ z O)
    (nz : ∀ x ∈ O, z x ≠ 0) (cz : ContinuousOn z O)
    (ex : ∀ x ∈ O, x ≠ 0 → ExactAt P Q d δ (z x))

lemma tube_mem {U : Type} {x : U → Cn l} {r : ℝ}
    (sub : Metric.ball (0 : Cn l) r ⊆ O) (small : ∀ u, ‖x u‖ < r) (u : U × unitInterval) :
    tube x u ∈ O := by
  apply sub
  rw [Metric.mem_ball,dist_zero_right,tube,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ u.2.property.1 u.2.property.2)) (small u.1)

def padded (C : ChartData T B P Q d δ z O) := B.pad (fun _ : Spare C.F C.G => 0)

lemma tube_moves (a : B.Additive) {W : Set (HSpace l)} (M : ModelDisk l W)
    {r : ℝ} (sub : Metric.ball (0 : Cn l) r ⊆ O) (small : ∀ u, ‖M.b u‖ < r) :
    Moves (fun u => (C.adapted nz cz ex).fold (M.b (inclU l W u)))
      (fun u => C.padded.W (coordinates (M.v (inclU l W u)))) := by
  obtain ⟨L,dL,s⟩ := C.jet nz cz ex
  have h := C.symbol.split_base
  let x := M.b ∘ inclU l W
  have ct : Continuous (tube x) :=
    ((continuous_subtype_val.comp continuous_snd).pow 2).smul
      ((M.cb.comp (inclU l W).continuous).comp continuous_fst)
  have t := tube_mem (x:=x) sub (fun u => small (inclU l W u))
  refine linearize B a dL h s (v:=M.v ∘ inclU l W)
    (M.cont.comp (inclU l W).continuous) (fun _ => M.nz _) M.ne
    ((C.adapted nz cz ex).cfold.comp_continuous ct t) ?_
  intro u p
  exact (C.adapted nz cz ex).fold_inj (t u) (smul_ne_zero (pow_ne_zero _ p) (M.puncture _))
end FrameRank.ChartData
end
end

section
open Module OMA.S_wp_hodge_conjecture Set LocalCap PosForm Matrix GradedImage HodgeMove LinkCap Filter Topology
noncomputable section
namespace FrameRank
open ModelDisk Symbols
set_option maxHeartbeats 1200000 in
theorem ChartData.matrixDisk {n p p' s s' l k : ℕ} {I T : Type} [Fintype I] [Fintype T]
    {X K V : Set (HSpace n)} {O : Set (Cn (l+1))}
    {B : Bott I (l+1)} {P : Presentation n p s} {Q : Presentation n p' s'}
    {d : Pol n p p'} {δ : Pol n p' p} {z : Cn (l+1) → Cn (n+1)}
    (C : ChartData T B P Q d δ z O)
    (aU : ∀ v w, B.U (v,w) = B.U (v,0) + B.U (0,w))
    (aW : ∀ v w, B.W (v,w) = B.W (v,0) + B.W (0,w))
    (size : l+1 ≤ Fintype.card T)
    (o : O ∈ 𝓝 0) (cz : ContinuousOn z O) (nz : ∀ x ∈ O, z x ≠ 0)
    (inside : ∀ x ∈ O, projPt (z x) ∈ X ∩ V)
    (outside : ∀ x ∈ O, x ≠ 0 → projPt (z x) ∉ K)
    (he : ∀ u, ∃ z, z ≠ 0 ∧ projPt z = incl (X ∩ Kᶜ) u)
    (hd : Graded P Q d) (hδ : Graded Q P δ)
    (hp : ∀ y, y ≠ 0 → projPt y ∈ X → (A P.A y).rank = Fintype.card T)
    (hq : ∀ y, y ≠ 0 → projPt y ∈ X → (A Q.A y).rank = Fintype.card T)
    (hex : ∀ y, y ≠ 0 → projPt y ∈ X ∩ Kᶜ → ExactAt P Q d δ y) :
    LinkCap.matrixDisk (l+k) k (2*l+1) X K V := by
  classical
  let D := (∑ i, P.a i) + ∑ i, Q.a i
  have hD (i) : P.a i ≤ D+1 := by
    have h := Finset.single_le_sum (f:=P.a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    unfold D;omega
  have hD' (i) : Q.a i ≤ D+1 := by
    have h := Finset.single_le_sum (f:=Q.a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    unfold D;omega
  have x : ∀ v ∈ O, v ≠ 0 → ExactAt P Q d δ (z v) := fun v h n =>
    hex _ (nz _ h) ⟨(inside _ h).1,outside _ h n⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp o
  obtain ⟨W,op,poleW,M,small⟩ := ModelDisk.exists_small hr (l+1)
  have hh (u) : M.b u ∈ O := sub (by rw [Metric.mem_ball,dist_zero_right];exact small u)
  obtain ⟨f,g,eq,hf,link⟩ := push_chart M hh cz nz inside outside
  obtain ⟨A⟩ := reserve (Total I C.F C.G) (l+1) P Q (D+1)
  let R := C.adapted nz cz x
  let R' : PatchRows R A.ι A.κ (inclU (l+1) W) M.b (D+1) :=
    ⟨M.cb,hh,M.puncture,hD,hD',hd,hδ⟩
  let t := Fintype.card T - (l+1)
  have c : Fintype.card (Total I C.F C.G) = Fintype.card T := C.card
  have dim : l+1 ≤ Fintype.card T := size
  have card : Fintype.card (Total I C.F C.G) = t+(l+1) := by unfold t;omega
  have m := C.tube_moves nz cz x ⟨aU,aW⟩ M sub small
  obtain ⟨S,u,v,sS,b,hit⟩ := A.local_hit C.padded card M op poleW R' m
    (R'.realizes f g (incl (X ∩ Kᶜ)) he eq link)
  rw [c] at hit
  obtain ⟨y,τ,hy,ey,h⟩ := push_disk hf link b hit
  exact ⟨p,p',s,s',A.q,t+1,Fintype.card T,D,P,Q,A.ι,A.κ,d,δ,he,S,y,τ,
    hD,hD',A.sep,hd,hδ,hp,hq,hex,Nat.succ_pos _,by unfold t;omega,sS,hy,ey,h⟩
end FrameRank
end
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  FrameSyz.finalH1 FrameRank.ChartData.matrixDisk
