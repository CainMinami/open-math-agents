import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R2.H3.R3.H1.R2.H2.R1.H2.R1 of step
-- wp-hodge-conjecture.R2.H3.R3.H1.R2.H2.R1.H2

/-!
Weil-Parity Simultaneous Deligne Lift Reduction on Smooth (j + 1)-Folds

Defeats the alternating Hodge-Riemann sign barrier (-1)^(a - k) on
higher-dimensional smooth projective (j + 1)-folds (2 <= k, k + 1 <= j,
j + 1 <= 2k) via the Weil-Parity Reflection Functional

  P(c) = sum_r (-1)^(a_r + k + 1) * Re(period (omega_r) c)

which turns both odd-parity components (e.g. (3,1) on k = 2) and
even-parity components (e.g. (4,0) on k = 2) uniformly negative-definite
on the kernel of the sum of pushforwards.

Splits OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1.H2 into three
single-variety classical inputs:
1. H1: Hironaka smooth (j + 1)-fold resolution and single-component
   proper image SmallSupport bound.
2. H2: Single-variety parity-tagged Hodge decomposition of a rational
   homology functional L.
3. H3: Single-variety parity-split Hodge-Riemann real coordinates
   (D, O_odd, O_even) in degree 2k on a smooth projective (j + 1)-fold.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1_H2_R1

open OMA.S_wp_hodge_conjecture Set
open OMA.R_wp_hodge_conjecture_R2 (chainIn_add chainIn_mono)
open scoped Classical BigOperators

section InlinedHelpers
open MeasureTheory
open scoped Topology
open OMA.R_wp_hodge_conjecture_R2 (chainIn_zero' isCycle_zero')
section Correction
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The ambient space and the kernel may be infinite dimensional. All that
matters is the finite space of covectors obtained by pairing with the kernel. -/
lemma normal_correction (K : Submodule ℚ V) (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (rank : FiniteDimensional ℚ B.range) (sym : ∀ u v, B u v = B v u)
    (rad : ∀ u ∈ K, (∀ v ∈ K, B u v = 0) → B u = 0)
    (x : V) : ∃ u ∈ K, ∀ v ∈ K, B (x-u) v = 0 := by
  let A := B.comp K.subtype
  let : FiniteDimensional ℚ A.range :=
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range K.subtype B)
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let g := K.subtype.comp s
  have lift (a : A.range) : B (g a) = a.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs a)
  have copy (z : V) (v : K) : B z v.val = B z (g (A.rangeRestrict v)) := by
    rw [sym, sym z (g _), lift]
    rfl
  let T : A.range →ₗ[ℚ] Module.Dual ℚ A.range :=
    (g.lcomp ℚ ℚ).comp A.range.subtype
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    apply Subtype.ext
    change a.val = 0
    rw [← lift]
    apply rad (g a) (s a).property
    intro v hv
    change B (g a) (⟨v,hv⟩ : K).val = 0
    rw [copy,lift]
    exact LinearMap.congr_fun ha (A.rangeRestrict ⟨v,hv⟩)
  have onto : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj
  obtain ⟨a,ha⟩ := onto ((B x).comp g)
  refine ⟨g a,(s a).property,?_⟩
  intro v hv
  change B (x-g a) (⟨v,hv⟩ : K).val = 0
  rw [copy, map_sub, LinearMap.sub_apply, lift]
  exact sub_eq_zero.mpr (LinearMap.congr_fun ha (A.rangeRestrict ⟨v,hv⟩)).symm

/-- Extend a functional from cycles to the ambient chain space while
annihilating the entire subspace of ambient boundaries. -/
lemma through_ambient (S : Submodule ℚ V) (D : Submodule ℚ W) (f : V →ₗ[ℚ] W)
    (q : V →ₗ[ℚ] ℚ)
    (hq : ∀ v ∈ S ⊓ D.comap f, q v = 0) :
    ∃ L : W →ₗ[ℚ] ℚ, (∀ w ∈ D, L w = 0) ∧ ∀ v ∈ S, L (f v) = q v := by
  let A := D.mkQ.comp (f.comp S.subtype)
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let p := q.comp (S.subtype.comp s)
  obtain ⟨l,hl⟩ := p.exists_extend
  refine ⟨l.comp D.mkQ,?_,?_⟩
  · intro w hw
    exact (congrArg l (Submodule.Quotient.mk_eq_zero D |>.mpr hw)).trans (map_zero l)
  intro v hv
  let a : S := ⟨v,hv⟩
  let b := s (A.rangeRestrict a)
  have eq : A b = A a := congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict a))
  have ker : A (b-a) = 0 := by rw [map_sub,eq,sub_self]
  have nul := hq (b-a).val ⟨(b-a).property,(Submodule.Quotient.mk_eq_zero D).mp ker⟩
  change q (b.val-a.val) = 0 at nul
  rw [map_sub] at nul
  exact (LinearMap.congr_fun hl (A.rangeRestrict a)).trans (sub_eq_zero.mp nul)

end Correction
section RationalForm
variable {V E : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup E] [Module ℝ E]

/-- A rational array with a real representation in finitely many
coordinates has finite rational rank, even on an infinite chain space. -/
lemma real_rank (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    [FiniteDimensional ℝ E] (g : V → E) (R : V → E →ₗ[ℝ] ℝ)
    (eq : ∀ u v, (B u v : ℝ) = R u (g v)) :
    FiniteDimensional ℚ B.range := by
  classical
  obtain ⟨b,hb,span,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range g)
  choose z hz using hb
  let A : B.range →ₗ[ℚ] (Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range g))) → ℚ) :=
    LinearMap.pi fun i => (LinearMap.applyₗ (z i)).comp B.range.subtype
  refine Module.Finite.of_injective A ?_
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨f,u,rfl⟩ zero
  have incl : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker (R u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change R u (b i) = 0
    have t : B u (z i) = 0 := congrFun zero i
    rw [← hz,← eq,t,Rat.cast_zero]
  rw [span] at incl
  apply Subtype.ext
  change B u = 0
  ext v
  have t : R u (g v) = 0 := incl (Submodule.subset_span (Set.mem_range_self v))
  rw [←eq] at t
  exact_mod_cast t

variable {a b : ℕ}

/-- Construct a rational pairing from an identity about real-valued periods. -/
lemma from_periods (D : Fin a → V →ₗ[ℚ] ℝ) (O : Fin b → V →ₗ[ℚ] ℝ)
    (rat : ∀ u v, ∃ q : ℚ, (q : ℝ) =
      (∑ i, D i u * D i v) - ∑ j, O j u * O j v) :
    ∃ B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ, FiniteDimensional ℚ B.range ∧
      (∀ u v, B u v = B v u) ∧ ∀ u v, (B u v : ℝ) =
      (∑ i, D i u * D i v) - ∑ j, O j u * O j v := by
  choose Q hQ using rat
  have sym (u v : V) : Q u v = Q v u := by
    apply Rat.cast_injective (α := ℝ)
    rw [hQ,hQ]
    simp only [mul_comm]
  have add (u v w : V) : Q u (v+w) = Q u v + Q u w := by
    apply Rat.cast_injective (α := ℝ)
    simp only [Rat.cast_add,hQ,map_add,mul_add,Finset.sum_add_distrib]
    ring
  have smul (u : V) (q : ℚ) (v : V) : Q u (q • v) = q • Q u v := by
    apply Rat.cast_injective (α := ℝ)
    simp only [smul_eq_mul,Rat.cast_mul,hQ,map_smul,Rat.smul_def,
      mul_sub,Finset.mul_sum,mul_left_comm]
  let B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
    { toFun := fun u => { toFun := Q u
                          map_add' := add u
                          map_smul' := smul u }
      map_add' := fun u v => LinearMap.ext fun w => by
        change Q (u+v) w = Q u w + Q v w
        rw [sym,add,sym w u,sym w v]
      map_smul' := fun q u => LinearMap.ext fun w => by
        change Q (q • u) w = q • Q u w
        rw [sym,smul,sym w u] }
  refine ⟨B,?_,sym,hQ⟩
  let g (v : V) := ((fun i => D i v),(fun j => O j v))
  let R (u : V) : ((Fin a → ℝ) × (Fin b → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun y => (∑ i, D i u * y.1 i) - ∑ j, O j u * y.2 j
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro q y
        simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
          RingHom.id_apply,mul_sub,Finset.mul_sum,mul_left_comm] }
  exact real_rank B g R hQ

end RationalForm
lemma squares_zero {ι : Type} [Fintype ι] (f : ι → ℝ)
    (h : (∑ i, (f i)^2) = 0) : ∀ i, f i = 0 := by
  intro i
  have k := Finset.single_le_sum (f := fun i => (f i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [h,k]

section Pull
variable {n m k d j : ℕ}

-- The evaluation induction is from William7743's local simplex Stokes proof.
lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

lemma smooth_by_values {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {r : WithTop ℕ∞} {η : U → HSpace m [⋀^Fin j]→L[ℝ] ℂ}
    (h : ∀ v : Fin j → HSpace m, ContDiff ℝ r (fun x => η x v)) :
    ContDiff ℝ r η := by
  let b := Module.finBasis ℝ (HSpace m)
  let A : (HSpace m [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ]
      ((Fin j → Fin (Module.finrank ℝ (HSpace m))) → ℂ) :=
    LinearMap.pi fun v => (ContinuousAlternatingMap.apply ℝ (HSpace m) ℂ
      (fun i => b (v i))).toLinearMap
  have inj : Function.Injective A := by
    intro f g he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply Module.Basis.ext_alternating b
    exact fun v _ => congrFun he v
  have smooth : ContDiff ℝ r (A ∘ η) := contDiff_pi.mpr fun v => h (fun i => b (v i))
  have hleft := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr inj)
  have eq : η = A.leftInverse.toContinuousLinearMap ∘ (A ∘ η) := by
    funext x
    exact (LinearMap.congr_fun hleft (η x)).symm
  rw [eq]
  exact A.leftInverse.toContinuousLinearMap.contDiff.comp smooth

lemma smooth_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    {ω : AmbientForm (HSpace n) j} (hω : ∀ r : ℕ, ContDiff ℝ r ω)
    (r : ℕ) : ContDiff ℝ r (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) := by
  apply smooth_by_values
  intro v
  have dg : ContDiff ℝ r (fderiv ℝ F) := (hF (r+1)).fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ F x (v i))
    ((hω r).comp (hF r)) fun i => dg.clm_apply contDiff_const

-- The simplex interior argument adapts portions of W863 and the local Stokes proof.
theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

lemma convex_domain {n : ℕ} : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae {n : ℕ} : ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex n), x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩


lemma simplex_compute (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace n))
    (g : Param j → HSpace n) (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (he : ∀ t : BarySimplex j, g (fun i => t.val i.succ) = s t) :
    simplexPeriod ω s =
      ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex j,
        ω (g x) (fun i => fderiv ℝ g x (Pi.single i (1:ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g,hg,he⟩
  have on : EqOn (simplexExtension s) g (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
    intro x hx
    let t : BarySimplex j :=
      ⟨Fin.cons (1 - ∑ i, x i) x, fun i => Fin.cases (sub_nonneg.mpr hx.2)
        (fun i => hx.1 i) i, by
          simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          exact sub_add_cancel _ _⟩
    have e : (fun i : Fin j => t.val i.succ) = x := by
      funext i
      exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ i, x i) x i
    rw [simplexExtension,dif_pos hs]
    simpa only [e] using (hs.choose_spec.2 t).trans (he t).symm
  apply integral_congr_ae
  filter_upwards [inside_ae (n := j)] with x hx
  have germ : simplexExtension s =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx)
      fun _ h => on (interior_subset h)
  simp only [germ.eq_of_nhds,germ.fderiv_eq]

lemma simplex_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    (ω : AmbientForm (HSpace n) j) (s : Simplex j (HSpace m)) (hs : IsSmoothSimplex s) :
    simplexPeriod ω (F.comp s) =
      simplexPeriod (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) s := by
  obtain ⟨g,hg,he⟩ := hs
  rw [simplex_compute _ s g hg he, simplex_compute ω (F.comp s) (F ∘ g)
    (fun r => (hF r).comp (hg r)) (fun t => congrArg F (he t))]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x ((hF 1).differentiable (by simp) (g x))
    ((hg 1).differentiable (by simp) x)]
  rfl

lemma chain_pull (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F) (ω : AmbientForm (HSpace n) j)
    (a : Chain j (HSpace m)) (hs : IsSmoothChain a) :
    period ω (Finsupp.mapDomain (fun s : Simplex j (HSpace m) => F.comp s) a) =
      period (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) a := by
  let L := Finsupp.linearCombination ℚ (simplexPeriod ω)
  have eq (b : Chain j (HSpace n)) : period ω b = L b := by
    simp only [L,period,Finsupp.linearCombination_apply,Rat.smul_def]
  rw [eq, ← Finsupp.sum_single a]
  -- expand only the pushed sum
  simp only [Finsupp.sum,Finsupp.mapDomain_finsetSum,map_sum,
    Finsupp.mapDomain_single,L,Finsupp.linearCombination_single]
  rw [show (∑ s ∈ a.support, Finsupp.single s (a s)) = a from Finsupp.sum_single a]
  apply Finset.sum_congr rfl
  intro s h
  rw [simplex_pull _ hF _ _ (hs s (Finsupp.mem_support_iff.mp h)),Rat.smul_def]

/-- Closedness and the exact circle character survive pullback along a
globally smooth extension with complex-linear tangent maps on the variety. -/
lemma character_pull {p a b : ℕ} {Z : Set (HSpace m)} {X : Set (HSpace n)}
    (F : C(HSpace m,HSpace n)) (hF : ∀ r : ℕ, ContDiff ℝ r F)
    (tangent : ∀ (U : Set (HChartSpace p)) (g : HChartSpace p → (Fin (m+1) → ℂ)),
      HolLiftInto Z U g → ∀ u ∈ U,
      ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = F (projPt (g u)) ∧
          ∃ L : HChartSpace p →ₗ[ℂ] HChartSpace d, ∀ v,
            fderiv ℝ F (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
              fderiv ℝ (fun t => projPt (h t)) w (L v))
    (ω : AmbientForm (HSpace n) (2*k)) (hω : (∀ r : ℕ, ContDiff ℝ r ω) ∧
      ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace d,
            extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
            ω (f u) (fun j => D (z • v j)) =
              (z^a * (star z)^b) * ω (f u) (fun j => D (v j))) :
    let β : AmbientForm (HSpace m) (2*k) :=
      fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)
    (∀ r : ℕ, ContDiff ℝ r β) ∧
      ∀ (U : Set (HChartSpace p)) (g : HChartSpace p → (Fin (m+1) → ℂ)),
        HolLiftInto Z U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          (∀ v : Fin (2*k+1) → HChartSpace p,
            extDeriv β (f u) (fun j => D (v j)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace p,
            β (f u) (fun j => D (z • v j)) =
              (z^a * (star z)^b) * β (f u) (fun j => D (v j)) := by
  refine ⟨smooth_pull F hF hω.1,?_⟩
  intro U g hg u hu
  obtain ⟨V,h,hh,w,hw,hwf,L,hL⟩ := tangent U g hg u hu
  obtain ⟨cl,ch⟩ := hω.2 V h hh w hw
  dsimp only
  constructor
  · intro v
    rw [extDeriv_pullback ((hω.1 1).differentiable (by simp) (F (projPt (g u))))
      ((hF 2).contDiffAt) (by simp)]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,hL,← hwf]
    exact cl (fun i => L (v i))
  · intro z hz v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      Function.comp_def,hL,← hwf,map_smul]
    exact ch z hz (fun i => L (v i))

lemma off_pull {p : ℕ} {Z : Set (HSpace m)} {X : Set (HSpace n)}
    (F : C(HSpace m,HSpace n)) (hF : ∀ r : ℕ, ContDiff ℝ r F)
    (tangent : ∀ (U : Set (HChartSpace p)) (g : HChartSpace p → (Fin (m+1) → ℂ)),
      HolLiftInto Z U g → ∀ u ∈ U,
      ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = F (projPt (g u)) ∧
          ∃ L : HChartSpace p →ₗ[ℂ] HChartSpace d, ∀ v,
            fderiv ℝ F (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
              fderiv ℝ (fun t => projPt (h t)) w (L v))
    (ω : AmbientForm (HSpace n) (2*k)) (hω : OffDiagonalTest X d k ω) :
    OffDiagonalTest Z p k (fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)) := by
  obtain ⟨hs,a,b,hab,hn,h⟩ := hω
  have t := character_pull (a := a) (b := b) F hF tangent ω ⟨hs,h⟩
  exact ⟨t.1,a,b,hab,hn,t.2⟩

end Pull
section OrthogonalLift
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {I : Type} [Fintype I]

lemma tuple_form (B : I → V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (fd : ∀ i, FiniteDimensional ℚ (B i).range)
    (sym : ∀ i u v, B i u v = B i v u) :
    ∃ Q : (I → V) →ₗ[ℚ] (I → V) →ₗ[ℚ] ℚ,
      FiniteDimensional ℚ Q.range ∧ (∀ x y, Q x y = Q y x) ∧
      ∀ x y, Q x y = ∑ i, B i (x i) (y i) := by
  let f : (I → V) →ₗ[ℚ] (∀ i, (B i).range) :=
    LinearMap.pi fun i => (B i).rangeRestrict.comp (LinearMap.proj i)
  let g : (∀ i, (B i).range) →ₗ[ℚ] (I → V) →ₗ[ℚ] ℚ :=
    ∑ i, ((LinearMap.proj i).lcomp ℚ ℚ).comp
      ((B i).range.subtype.comp (LinearMap.proj i))
  let Q := g.comp f
  have eq (x y) : Q x y = ∑ i, B i (x i) (y i) := by
    simp only [Q,LinearMap.comp_apply,g,LinearMap.sum_apply]
    rfl
  have : ∀ i, FiniteDimensional ℚ (B i).range := fd
  refine ⟨Q,Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range f g),?_,eq⟩
  intro x y
  rw [eq,eq]
  exact Finset.sum_congr rfl fun i _ => sym i _ _

/-- To make a rational lift satisfy a constraint it suffices to test the
normal covectors. The test is needed both on the zero fiber and on the
given fiber. It must detect the radical only on the zero fiber. -/
lemma orthogonal_lift (S : Submodule ℚ V) (D : Submodule ℚ W) (f : V →ₗ[ℚ] W)
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (rank : FiniteDimensional ℚ B.range)
    (sym : ∀ u v, B u v = B v u) (H : V → Prop) (c : W)
    (test : ∀ u ∈ S, f u ∈ D ∨ c - f u ∈ D →
      ∀ L : W →ₗ[ℚ] ℚ, (∀ w ∈ D, L w = 0) → (∀ v ∈ S, L (f v) = B u v) →
      H u ∧ (B u u = 0 → B u = 0))
    (x : V) (hx : x ∈ S) (hc : c - f x ∈ D) :
    ∃ u ∈ S, c - f u ∈ D ∧ H u := by
  let K := S ⊓ D.comap f
  have rad : ∀ u ∈ K, (∀ v ∈ K, B u v = 0) → B u = 0 := by
    intro u hu nul
    obtain ⟨L,bd,eq⟩ := through_ambient S D f (B u) nul
    exact (test u hu.1 (.inl hu.2) L bd eq).2 (nul _ hu)
  obtain ⟨z,hz,normal⟩ := normal_correction K B rank sym rad x
  have sub := S.sub_mem hx hz.1
  have mem : c - f (x-z) ∈ D := by
    rw [map_sub,← sub_add]
    exact D.add_mem hc hz.2
  obtain ⟨L,bd,eq⟩ := through_ambient S D f (B (x-z)) normal
  exact ⟨x-z,sub,mem,(test (x-z) sub (.inr mem) L bd eq).1⟩

end OrthogonalLift

section ManySources
variable {I V W : Type} [Fintype I] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- One real functional P has to work on every source for a given L.
Without the common functional the signs on distinct components would not
control a fiber of the sum of the pushforwards. -/
lemma simultaneous (S : I → Submodule ℚ V) (D : Submodule ℚ W)
    (f : I → V →ₗ[ℚ] W) (B : I → V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (fd : ∀ i, FiniteDimensional ℚ (B i).range)
    (sym : ∀ i u v, B i u v = B i v u)
    (H : I → V → Prop) (c : W)
    (test : ∀ L : W →ₗ[ℚ] ℚ, (∀ w ∈ D, L w = 0) →
      ∃ P : W →ₗ[ℚ] ℝ, P c = 0 ∧ (∀ w ∈ D, P w = 0) ∧
        ∀ i, ∀ u ∈ S i, (∀ v ∈ S i, L (f i v) = B i u v) →
          P (f i u) ≤ 0 ∧ (P (f i u) = 0 →
            H i u ∧ 0 ≤ B i u u ∧ (B i u u = 0 → B i u = 0)))
    (x : I → V) (hx : ∀ i, x i ∈ S i) (hc : c - ∑ i, f i (x i) ∈ D) :
    ∃ u : I → V, (∀ i, u i ∈ S i ∧ H i (u i)) ∧ c - ∑ i, f i (u i) ∈ D := by
  classical
  let A : (I → V) →ₗ[ℚ] W := ∑ i, (f i).comp (LinearMap.proj i)
  have sumA (y : I → V) : A y = ∑ i, f i (y i) := by
    simp only [A,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  let M := Submodule.pi (Set.univ : Set I) S
  obtain ⟨Q,rank,comm,eq⟩ := tuple_form B fd sym
  suffices good : ∃ u ∈ M, c - A u ∈ D ∧ ∀ i, H i (u i) by
    obtain ⟨u,hu,hc',h⟩ := good
    rw [sumA] at hc'
    exact ⟨u,fun i => ⟨hu i (Set.mem_univ i),h i⟩,hc'⟩
  apply orthogonal_lift M D A Q rank comm (fun u => ∀ i, H i (u i)) c _
    x (fun i _ => hx i) (by rwa [sumA])
  intro u hu fiber L closed normal
  obtain ⟨P,pc,pd,p⟩ := test L closed
  have signs (i : I) := p i (u i) (hu i (Set.mem_univ i)) (by
    intro v hv
    let y : I → V := Pi.single i v
    have hy : y ∈ M := by
      intro j _
      by_cases h : j = i
      · subst j
        simpa [y] using hv
      · simp [y,Pi.single_eq_of_ne h]
    have one := normal y hy
    rw [sumA,eq,Finset.sum_eq_single i,Finset.sum_eq_single i] at one
    · simpa [y] using one
    · intro j _ h
      simp [y,Pi.single_eq_of_ne h]
    · simp
    · intro j _ h
      simp [y,Pi.single_eq_of_ne h]
    · simp)
  have zero : P (A u) = 0 := by
    rcases fiber with h | h
    · exact pd _ h
    · have t := pd _ h
      rwa [map_sub,pc,zero_sub,neg_eq_zero] at t
  rw [sumA,map_sum] at zero
  have vanish := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => (signs i).1)).mp zero
  have facts (i : I) := (signs i).2 (vanish i (Finset.mem_univ i))
  refine ⟨fun i => (facts i).1,?_⟩
  intro h
  rw [eq] at h
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (facts i).2.1)).mp h
  apply LinearMap.ext
  intro v
  rw [eq]
  exact Finset.sum_eq_zero fun i hi => by rw [(facts i).2.2 (z i hi)]; rfl

end ManySources
section Chains
variable {n m k r j : ℕ} {X : Set (HSpace n)}
-- Source: William7743, #326217 and #325942. The lemmas below do not
-- use either unmerged reduction as an import.
lemma coeff_in {E : Type} [TopologicalSpace E] {Y : Set E} {a : Chain j E}
    (q : ℚ) (h : ChainIn Y a) : ChainIn Y (q • a) := by
  intro s hs
  apply h
  intro e
  exact hs (by rw [Finsupp.smul_apply,e,smul_zero])

lemma coeff_cycle {E : Type} [TopologicalSpace E] {a : Chain j E}
    (q : ℚ) (h : IsCycle a) : IsCycle (q • a) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j a = 0 at h
    change boundary j (q • a) = 0
    rw [map_smul,h,smul_zero]


lemma push_boundary {m n r : ℕ} (F : C(HSpace m, HSpace n)) (b : Chain (r+1) (HSpace m)) :
    boundary r (Finsupp.mapDomain (fun s : Simplex (r+1) (HSpace m) => F.comp s) b) =
      Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) (boundary r b) := by
  induction b using Finsupp.induction with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | single_add s q b _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add]
    congr 1
    rw [Finsupp.mapDomain_single, boundary, Finsupp.linearCombination_single,
      boundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.mapDomain_single]
    rfl

lemma push_in {m n r : ℕ} {Z : Set (HSpace m)} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : ChainIn Z a) :
    ChainIn (F '' Z) (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  classical
  intro s hs t
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact ⟨u t,ha u (Finsupp.mem_support_iff.mp hu) t,rfl⟩

lemma push_cycle {m n r : ℕ} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : IsCycle a) :
    IsCycle (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r _ = 0
    rw [push_boundary, ha, Finsupp.mapDomain_zero]


lemma sum_in {ι : Type} [Fintype ι] {u : ι → Chain j (HSpace n)}
    (h : ∀ i, ChainIn X (u i)) : ChainIn X (∑ i, u i) := by
  intro s hs x
  by_contra hn
  apply hs
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    by_contra hi
    exact hn (h i s hi x)

lemma sum_cycle {ι : Type} [Fintype ι] {u : ι → Chain j (HSpace n)}
    (h : ∀ i, IsCycle (u i)) : IsCycle (∑ i, u i) := by
  cases j with
  | zero => trivial
  | succ j =>
    change ∀ i, boundary j (u i) = 0 at h
    change boundary j _ = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => h i


lemma smooth_space (m j : ℕ) (Z : Set (HSpace m)) :
    ∃ S : Submodule ℚ (Chain j (HSpace m)),
      ∀ v, v ∈ S ↔ ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v := by
  let S : Submodule ℚ (Chain j (HSpace m)) :=
    { carrier := {v | ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v}
      zero_mem' := ⟨chainIn_zero' _, fun _ h => absurd rfl h, isCycle_zero'⟩
      add_mem' := by
        rintro a b ⟨ia,sa,za⟩ ⟨ib,sb,zb⟩
        refine ⟨chainIn_add ia ib,?_,?_⟩
        · intro s h
          by_cases t : a s = 0
          · exact sb _ (by simpa only [Finsupp.add_apply,t,zero_add] using h)
          · exact sa _ t
        · cases j with
          | zero => trivial
          | succ j =>
            change boundary j a = 0 at za
            change boundary j b = 0 at zb
            change boundary j (a+b) = 0
            rw [map_add,za,zb,zero_add]
      smul_mem' := by
        rintro q a ⟨ia,sa,za⟩
        refine ⟨coeff_in _ ia,?_,coeff_cycle _ za⟩
        intro s h
        exact sa _ (fun e => h (by rw [Finsupp.smul_apply,e,smul_zero])) }
  exact ⟨S,fun _ => Iff.rfl⟩

lemma boundary_space (n j : ℕ) (X : Set (HSpace n)) :
    ∃ D : Submodule ℚ (Chain j (HSpace n)),
      ∀ v, v ∈ D ↔ ∃ b, ChainIn X b ∧ boundary j b = v := by
  let D : Submodule ℚ (Chain j (HSpace n)) :=
    { carrier := {v | ∃ b, ChainIn X b ∧ boundary j b = v}
      zero_mem' := ⟨0,chainIn_zero' _,map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨b,hb,rfl⟩ ⟨a,ha,rfl⟩
        exact ⟨b+a,chainIn_add hb ha,map_add _ _ _⟩
      smul_mem' := by
        rintro q _ ⟨b,hb,rfl⟩
        exact ⟨q • b,coeff_in q hb,map_smul _ _ _⟩ }
  exact ⟨D,fun _ => Iff.rfl⟩

lemma smooth_push (F : C(HSpace m,HSpace n))
    (hF : ∀ r : ℕ, ContDiff ℝ r F)
    {a : Chain j (HSpace m)} (ha : IsSmoothChain a) :
    IsSmoothChain (Finsupp.mapDomain (fun s : Simplex j (HSpace m) => F.comp s) a) := by
  classical
  intro s hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  obtain ⟨g,hg,he⟩ := ha u (Finsupp.mem_support_iff.mp hu)
  exact ⟨F ∘ g,fun r => (hF r).comp (hg r),fun t => congrArg F (he t)⟩

end Chains
end InlinedHelpers


private lemma from_parity_periods {V : Type} [AddCommGroup V] [Module ℚ V]
    {p q₁ q₂ : ℕ}
    (D : Fin p → V →ₗ[ℚ] ℝ) (O₁ : Fin q₁ → V →ₗ[ℚ] ℝ) (O₂ : Fin q₂ → V →ₗ[ℚ] ℝ)
    (rat : ∀ u v, ∃ q : ℚ, (q : ℝ) =
      (∑ i, D i u * D i v) - (∑ r, O₁ r u * O₁ r v) + (∑ s, O₂ s u * O₂ s v)) :
    ∃ B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ, FiniteDimensional ℚ B.range ∧
      (∀ u v, B u v = B v u) ∧ ∀ u v, (B u v : ℝ) =
        (∑ i, D i u * D i v) - (∑ r, O₁ r u * O₁ r v) + (∑ s, O₂ s u * O₂ s v) := by
  choose Q hQ using rat
  have sym (u v : V) : Q u v = Q v u := by
    apply Rat.cast_injective (α := ℝ)
    rw [hQ, hQ]
    simp only [mul_comm]
  have add (u v w : V) : Q u (v + w) = Q u v + Q u w := by
    apply Rat.cast_injective (α := ℝ)
    simp only [Rat.cast_add, hQ, map_add, mul_add, Finset.sum_add_distrib]
    ring
  have smul (u : V) (c : ℚ) (v : V) : Q u (c • v) = c • Q u v := by
    apply Rat.cast_injective (α := ℝ)
    simp only [smul_eq_mul, Rat.cast_mul, hQ, map_smul, Rat.smul_def,
      mul_sub, mul_add, Finset.mul_sum, mul_left_comm]
  let B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
    { toFun := fun u => { toFun := Q u, map_add' := add u, map_smul' := smul u }
      map_add' := fun u v => LinearMap.ext fun w => by
        change Q (u + v) w = Q u w + Q v w
        rw [sym, add, sym w u, sym w v]
      map_smul' := fun c u => LinearMap.ext fun w => by
        change Q (c • u) w = c • Q u w
        rw [sym, smul, sym w u] }
  refine ⟨B, ?_, sym, hQ⟩
  let g (v : V) := ((fun i => D i v), ((fun r => O₁ r v), (fun s => O₂ s v)))
  let R (u : V) : ((Fin p → ℝ) × ((Fin q₁ → ℝ) × (Fin q₂ → ℝ))) →ₗ[ℝ] ℝ :=
    { toFun := fun y =>
        (∑ i, D i u * y.1 i) - (∑ r, O₁ r u * y.2.1 r) + (∑ s, O₂ s u * y.2.2 s)
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c y => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_sub, mul_add, Finset.mul_sum, mul_left_comm] }
  exact real_rank B g R hQ

private lemma restrict_parity_form {V : Type} [AddCommGroup V] [Module ℚ V]
    {p q₁ q₂ : ℕ} (S : Submodule ℚ V)
    (D : Fin p → V →ₗ[ℚ] ℝ) (O₁ : Fin q₁ → V →ₗ[ℚ] ℝ) (O₂ : Fin q₂ → V →ₗ[ℚ] ℝ)
    (rat : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, (q : ℝ) =
      (∑ i, D i u * D i v) - (∑ r, O₁ r u * O₁ r v) + (∑ s, O₂ s u * O₂ s v)) :
    ∃ B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ, FiniteDimensional ℚ B.range ∧
      (∀ u v, B u v = B v u) ∧
      (∀ u ∈ S, ∀ v ∈ S, (B u v : ℝ) =
        (∑ i, D i u * D i v) - (∑ r, O₁ r u * O₁ r v) + (∑ s, O₂ s u * O₂ s v)) ∧
      ∀ u ∈ S, (∀ i, D i u = 0) → (∀ r, O₁ r u = 0) → (∀ s, O₂ s u = 0) → B u = 0 := by
  let g := S.subtype.leftInverse
  let pr := S.subtype.comp g
  have pp (u : V) (hu : u ∈ S) : pr u = u := by
    have h := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr S.subtype_injective)
    exact congrArg Subtype.val (LinearMap.congr_fun h ⟨u, hu⟩)
  obtain ⟨B, fd, sym, eq⟩ := from_parity_periods
    (fun i => (D i).comp pr) (fun r => (O₁ r).comp pr) (fun s => (O₂ s).comp pr)
    (fun u v => rat (pr u) (g u).property (pr v) (g v).property)
  refine ⟨B, fd, sym, ?_, ?_⟩
  · intro u hu v hv
    simpa only [LinearMap.comp_apply, pp u hu, pp v hv] using eq u v
  · intro u hu hD hO₁ hO₂
    ext v
    apply Rat.cast_injective (α := ℝ)
    simp only [eq, LinearMap.comp_apply, pp u hu, hD, hO₁, hO₂, zero_mul,
      Finset.sum_const_zero, sub_zero, add_zero, LinearMap.zero_apply, Rat.cast_zero]

private lemma negative_parity_part {V : Type} [AddCommGroup V] [Module ℚ V]
    {p q₁ q₂ : ℕ} (S : Submodule ℚ V)
    (D : Fin p → V →ₗ[ℚ] ℝ) (O₁ : Fin q₁ → V →ₗ[ℚ] ℝ) (O₂ : Fin q₂ → V →ₗ[ℚ] ℝ)
    (ind : ∀ (x : Fin p → ℝ) (y₁ : Fin q₁ → ℝ) (y₂ : Fin q₂ → ℝ),
      (∀ v ∈ S, (∑ i, x i * D i v) + (∑ r, y₁ r * O₁ r v) + (∑ s, y₂ s * O₂ s v) = 0) →
      (∀ r, y₁ r = 0) ∧ (∀ s, y₂ s = 0))
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
    (eq : ∀ u ∈ S, ∀ v ∈ S, (B u v : ℝ) =
      (∑ i, D i u * D i v) - (∑ r, O₁ r u * O₁ r v) + (∑ s, O₂ s u * O₂ s v))
    (u : V) (hu : u ∈ S)
    (x : Fin p → ℝ) (y₁ : Fin q₁ → ℝ) (y₂ : Fin q₂ → ℝ)
    (rep : ∀ v ∈ S, (B u v : ℝ) =
      (∑ i, x i * D i v) + (∑ r, y₁ r * O₁ r v) + (∑ s, y₂ s * O₂ s v)) :
    (∑ r, y₁ r * O₁ r u) - (∑ s, y₂ s * O₂ s u) =
      - (∑ r, (O₁ r u) ^ 2) - (∑ s, (O₂ s u) ^ 2) := by
  have ⟨e₁, e₂⟩ := ind (fun i => D i u - x i) (fun r => - O₁ r u - y₁ r)
    (fun s => O₂ s u - y₂ s) (by
      intro v hv
      simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      linarith only [eq u hu v hv, rep v hv])
  have h1 : (∑ r, y₁ r * O₁ r u) = - ∑ r, (O₁ r u) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have t : y₁ r = - O₁ r u := by linarith only [e₁ r]
    rw [t, neg_mul, pow_two]
  have h2 : (∑ s, y₂ s * O₂ s u) = ∑ s, (O₂ s u) ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have t : y₂ s = O₂ s u := by linarith only [e₂ s]
    rw [t, pow_two]
  rw [h1, h2]

private lemma neg_one_pow_parity_sign (a k : ℕ) :
    (Odd (a + k) ∧ (-1 : ℝ) ^ (a + k + 1) = 1) ∨
    (Even (a + k) ∧ (-1 : ℝ) ^ (a + k + 1) = -1) := by
  by_cases h : Odd (a + k)
  · exact .inl ⟨h, (h.add_odd odd_one).neg_one_pow⟩
  · have he : Even (a + k) := Nat.not_odd_iff_even.mp h
    exact .inr ⟨he, (he.add_odd odd_one).neg_one_pow⟩

private lemma source_parity_sign {m k j p q₁ q₂ : ℕ} {W : Set (HSpace m)}
    (S : Submodule ℚ (Chain (2 * k) (HSpace m)))
    (D : Fin p → Chain (2 * k) (HSpace m) →ₗ[ℚ] ℝ)
    (O₁ : Fin q₁ → Chain (2 * k) (HSpace m) →ₗ[ℚ] ℝ)
    (O₂ : Fin q₂ → Chain (2 * k) (HSpace m) →ₗ[ℚ] ℝ)
    (rat : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, (q : ℝ) =
      (∑ i, D i u * D i v) - (∑ r, O₁ r u * O₁ r v) + (∑ s, O₂ s u * O₂ s v))
    (ind : ∀ (x : Fin p → ℝ) (y₁ : Fin q₁ → ℝ) (y₂ : Fin q₂ → ℝ),
      (∀ v ∈ S, (∑ i, x i * D i v) + (∑ r, y₁ r * O₁ r v) + (∑ s, y₂ s * O₂ s v) = 0) →
      (∀ r, y₁ r = 0) ∧ (∀ s, y₂ s = 0))
    (diag : ∀ η : AmbientForm (HSpace m) (2 * k), ((∀ r : ℕ, ContDiff ℝ r η) ∧
      ∀ (U : Set (HChartSpace (j + 1))) (g : HChartSpace (j + 1) → (Fin (m + 1) → ℂ)),
        HolLiftInto W U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let df := fderiv ℝ f u
          (∀ v : Fin (2 * k + 1) → HChartSpace (j + 1),
            extDeriv η (f u) (fun t => df (v t)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace (j + 1),
            η (f u) (fun t => df (z • v t)) =
              (z ^ k * (star z) ^ k) * η (f u) (fun t => df (v t))) →
      ∃ x : Fin p → ℝ, ∀ v ∈ S, (period η v).re = ∑ i, x i * D i v)
    (offOdd : ∀ (a : ℕ), a ≤ 2 * k → Odd (a + k) →
      ∀ ω : AmbientForm (HSpace m) (2 * k), ((∀ r : ℕ, ContDiff ℝ r ω) ∧
      ∀ (U : Set (HChartSpace (j + 1))) (g : HChartSpace (j + 1) → (Fin (m + 1) → ℂ)),
        HolLiftInto W U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let df := fderiv ℝ f u
          (∀ v : Fin (2 * k + 1) → HChartSpace (j + 1),
            extDeriv ω (f u) (fun t => df (v t)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace (j + 1),
            ω (f u) (fun t => df (z • v t)) =
              (z ^ a * (star z) ^ (2 * k - a)) * ω (f u) (fun t => df (v t))) →
      ∃ y z : Fin q₁ → ℝ, ∀ v ∈ S,
        (period ω v).re = ∑ r, y r * O₁ r v ∧ (period ω v).im = ∑ r, z r * O₁ r v)
    (offEven : ∀ (a : ℕ), a ≤ 2 * k → a ≠ k → Even (a + k) →
      ∀ ω : AmbientForm (HSpace m) (2 * k), ((∀ r : ℕ, ContDiff ℝ r ω) ∧
      ∀ (U : Set (HChartSpace (j + 1))) (g : HChartSpace (j + 1) → (Fin (m + 1) → ℂ)),
        HolLiftInto W U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let df := fderiv ℝ f u
          (∀ v : Fin (2 * k + 1) → HChartSpace (j + 1),
            extDeriv ω (f u) (fun t => df (v t)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace (j + 1),
            ω (f u) (fun t => df (z • v t)) =
              (z ^ a * (star z) ^ (2 * k - a)) * ω (f u) (fun t => df (v t))) →
      ∃ y z : Fin q₂ → ℝ, ∀ v ∈ S,
        (period ω v).re = ∑ s, y s * O₂ s v ∧ (period ω v).im = ∑ s, z s * O₂ s v) :
    ∃ B : Chain (2 * k) (HSpace m) →ₗ[ℚ] Chain (2 * k) (HSpace m) →ₗ[ℚ] ℚ,
      FiniteDimensional ℚ B.range ∧ (∀ u v, B u v = B v u) ∧
      ∀ u ∈ S, ∀ η : AmbientForm (HSpace m) (2 * k), ((∀ r : ℕ, ContDiff ℝ r η) ∧
      ∀ (U : Set (HChartSpace (j + 1))) (g : HChartSpace (j + 1) → (Fin (m + 1) → ℂ)),
        HolLiftInto W U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let df := fderiv ℝ f u
          (∀ v : Fin (2 * k + 1) → HChartSpace (j + 1),
            extDeriv η (f u) (fun t => df (v t)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace (j + 1),
            η (f u) (fun t => df (z • v t)) =
              (z ^ k * (star z) ^ k) * η (f u) (fun t => df (v t))) →
      ∀ (l : ℕ) (a : Fin l → ℕ) (ω : Fin l → AmbientForm (HSpace m) (2 * k)),
        (∀ t, a t ≤ 2 * k ∧ a t ≠ k) →
        (∀ t, (∀ r : ℕ, ContDiff ℝ r (ω t)) ∧
          ∀ (U : Set (HChartSpace (j + 1))) (g : HChartSpace (j + 1) → (Fin (m + 1) → ℂ)),
            HolLiftInto W U g → ∀ u ∈ U,
              let f := fun t' => projPt (g t')
              let df := fderiv ℝ f u
              (∀ v : Fin (2 * k + 1) → HChartSpace (j + 1),
                extDeriv (ω t) (f u) (fun i => df (v i)) = 0) ∧
              ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace (j + 1),
                ω t (f u) (fun i => df (z • v i)) =
                  (z ^ a t * (star z) ^ (2 * k - a t)) * ω t (f u) (fun i => df (v i))) →
        (∀ v ∈ S, (B u v : ℝ) = (period η v).re + ∑ t, (period (ω t) v).re) →
        (∑ t, (-1 : ℝ) ^ (a t + k + 1) * (period (ω t) u).re) ≤ 0 ∧
        ((∑ t, (-1 : ℝ) ^ (a t + k + 1) * (period (ω t) u).re) = 0 →
          (∀ θ, OffDiagonalTest W (j + 1) k θ → period θ u = 0) ∧
          0 ≤ B u u ∧ (B u u = 0 → B u = 0)) := by
  obtain ⟨B, fd, sym, eq, rad⟩ := restrict_parity_form S D O₁ O₂ rat
  refine ⟨B, fd, sym, ?_⟩
  intro u hu η hη l a ω ha hω rep
  obtain ⟨x, hx⟩ := diag η hη
  let oddSet : Finset (Fin l) := Finset.univ.filter fun t => Odd (a t + k)
  let evenSet : Finset (Fin l) := Finset.univ.filter fun t => Even (a t + k)
  have hodd_rep : ∀ t ∈ oddSet, ∃ y : Fin q₁ → ℝ, ∀ v ∈ S,
      (period (ω t) v).re = ∑ r, y r * O₁ r v := by
    intro t ht
    obtain ⟨y, _, hy⟩ := offOdd (a t) (ha t).1 (Finset.mem_filter.mp ht).2 (ω t) (hω t)
    exact ⟨y, fun v hv => (hy v hv).1⟩
  have heven_rep : ∀ t ∈ evenSet, ∃ y : Fin q₂ → ℝ, ∀ v ∈ S,
      (period (ω t) v).re = ∑ s, y s * O₂ s v := by
    intro t ht
    obtain ⟨y, _, hy⟩ := offEven (a t) (ha t).1 (ha t).2 (Finset.mem_filter.mp ht).2 (ω t) (hω t)
    exact ⟨y, fun v hv => (hy v hv).1⟩
  let yO : Fin l → Fin q₁ → ℝ := fun t =>
    if ht : t ∈ oddSet then Classical.choose (hodd_rep t ht) else 0
  let yE : Fin l → Fin q₂ → ℝ := fun t =>
    if ht : t ∈ evenSet then Classical.choose (heven_rep t ht) else 0
  let Y₁ (r : Fin q₁) : ℝ := ∑ t ∈ oddSet, yO t r
  let Y₂ (s : Fin q₂) : ℝ := ∑ t ∈ evenSet, yE t s
  have hdisj : Disjoint oddSet evenSet := by
    rw [Finset.disjoint_filter]
    intro t _ ho he
    exact (Nat.not_odd_iff_even.mpr he) ho
  have hunion : oddSet ∪ evenSet = Finset.univ := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      oddSet, evenSet]
    rcases neg_one_pow_parity_sign (a t) k with ⟨ho, _⟩ | ⟨he, _⟩
    · exact .inl ho
    · exact .inr he
  have hblockO (v) (hv : v ∈ S) :
      (∑ t ∈ oddSet, (period (ω t) v).re) = ∑ r, Y₁ r * O₁ r v := by
    calc ∑ t ∈ oddSet, (period (ω t) v).re
        = ∑ t ∈ oddSet, ∑ r, yO t r * O₁ r v := by
          refine Finset.sum_congr rfl fun t ht => ?_
          simp only [yO, dif_pos ht]
          exact Classical.choose_spec (hodd_rep t ht) v hv
      _ = ∑ r, ∑ t ∈ oddSet, yO t r * O₁ r v := Finset.sum_comm
      _ = ∑ r, Y₁ r * O₁ r v := by simp only [Y₁, Finset.sum_mul]
  have hblockE (v) (hv : v ∈ S) :
      (∑ t ∈ evenSet, (period (ω t) v).re) = ∑ s, Y₂ s * O₂ s v := by
    calc ∑ t ∈ evenSet, (period (ω t) v).re
        = ∑ t ∈ evenSet, ∑ s, yE t s * O₂ s v := by
          refine Finset.sum_congr rfl fun t ht => ?_
          simp only [yE, dif_pos ht]
          exact Classical.choose_spec (heven_rep t ht) v hv
      _ = ∑ s, ∑ t ∈ evenSet, yE t s * O₂ s v := Finset.sum_comm
      _ = ∑ s, Y₂ s * O₂ s v := by simp only [Y₂, Finset.sum_mul]
  have hsum_split (v) (hv : v ∈ S) :
      (∑ t, (period (ω t) v).re) = (∑ r, Y₁ r * O₁ r v) + (∑ s, Y₂ s * O₂ s v) := by
    rw [← hunion, Finset.sum_union hdisj, hblockO v hv, hblockE v hv]
  have hP_split : (∑ t, (-1 : ℝ) ^ (a t + k + 1) * (period (ω t) u).re) =
      (∑ r, Y₁ r * O₁ r u) - (∑ s, Y₂ s * O₂ s u) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hPO : (∑ t ∈ oddSet, (-1 : ℝ) ^ (a t + k + 1) * (period (ω t) u).re) =
        ∑ r, Y₁ r * O₁ r u := by
      rw [← hblockO u hu]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ho := (Finset.mem_filter.mp ht).2
      rw [(ho.add_odd odd_one).neg_one_pow, one_mul]
    have hPE : (∑ t ∈ evenSet, (-1 : ℝ) ^ (a t + k + 1) * (period (ω t) u).re) =
        - ∑ s, Y₂ s * O₂ s u := by
      rw [← hblockE u hu, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have he := (Finset.mem_filter.mp ht).2
      rw [(he.add_odd odd_one).neg_one_pow, neg_one_mul]
    rw [hPO, hPE, sub_eq_add_neg]
  have hneg := negative_parity_part S D O₁ O₂ ind B eq u hu x Y₁ Y₂ (fun v hv => by
    rw [rep v hv, hx v hv, hsum_split v hv, add_assoc])
  rw [hP_split, hneg]
  have hp1 : 0 ≤ ∑ r, (O₁ r u) ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hp2 : 0 ≤ ∑ s, (O₂ s u) ^ 2 := Finset.sum_nonneg fun s _ => sq_nonneg _
  refine ⟨by linarith, fun hz => ?_⟩
  have hz1 : ∑ r, (O₁ r u) ^ 2 = 0 := by linarith
  have hz2 : ∑ s, (O₂ s u) ^ 2 = 0 := by linarith
  have hv1 := squares_zero (fun r => O₁ r u) hz1
  have hv2 := squares_zero (fun s => O₂ s u) hz2
  have hB : (B u u : ℝ) = ∑ i, (D i u) ^ 2 := by
    simp only [eq u hu u hu, hv1, hv2, mul_zero, Finset.sum_const_zero, sub_zero, add_zero, pow_two]
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨hsmθ, aθ, bθ, habθ, hneθ, hcharθ⟩ := hθ
    have hbθ : bθ = 2 * k - aθ := by omega
    have ha_le : aθ ≤ 2 * k := by omega
    have ha_ne : aθ ≠ k := by omega
    subst hbθ
    rcases neg_one_pow_parity_sign aθ k with ⟨ho, _⟩ | ⟨he, _⟩
    · obtain ⟨y, z, hyz⟩ := offOdd aθ ha_le ho θ ⟨hsmθ, hcharθ⟩
      apply Complex.ext
      · simp only [(hyz u hu).1, hv1, mul_zero, Finset.sum_const_zero, Complex.zero_re]
      · simp only [(hyz u hu).2, hv1, mul_zero, Finset.sum_const_zero, Complex.zero_im]
    · obtain ⟨y, z, hyz⟩ := offEven aθ ha_le ha_ne he θ ⟨hsmθ, hcharθ⟩
      apply Complex.ext
      · simp only [(hyz u hu).1, hv2, mul_zero, Finset.sum_const_zero, Complex.zero_re]
      · simp only [(hyz u hu).2, hv2, mul_zero, Finset.sum_const_zero, Complex.zero_im]
  · have hp : 0 ≤ (B u u : ℝ) := hB.symm ▸
      (show 0 ≤ ∑ i, (D i u) ^ 2 from Finset.sum_nonneg fun i _ => sq_nonneg _)
    exact_mod_cast hp
  · intro hBu
    apply rad u hu _ hv1 hv2
    apply squares_zero (fun i => D i u)
    rw [← hB, hBu, Rat.cast_zero]

/-- Hironaka smooth (j + 1)-fold resolution with single-component proper image bound. -/
def H1 : Prop :=
  ∀ (n d k j : ℕ) (X : Set (HSpace n)), 2 ≤ k → k + 1 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k →
    SmoothProj n d X → ∀ Y, Y ⊆ X → SmallSupport n (j + 1) Y →
    ∃ (r m : ℕ) (W : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m, HSpace n)),
      (∀ i, SmoothProj m (j + 1) (W i) ∧ MapsTo (F i) (W i) X ∧
        (∀ l : ℕ, ContDiff ℝ l (F i)) ∧
        ∀ (U : Set (HChartSpace (j + 1))) (g : HChartSpace (j + 1) → (Fin (m + 1) → ℂ)),
        HolLiftInto (W i) U g → ∀ u ∈ U,
        ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → (Fin (n + 1) → ℂ)),
          HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = (F i) (projPt (g u)) ∧
            ∃ L : HChartSpace (j + 1) →ₗ[ℂ] HChartSpace d, ∀ v,
              fderiv ℝ (F i) (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
                fderiv ℝ (fun t => projPt (h t)) w (L v)) ∧
      (∀ i A, A ⊆ W i → SmallSupport m j A → SmallSupport n j ((F i) '' A)) ∧
      ∀ a : Chain (2 * k) (HSpace n), ChainIn Y a → IsCycle a →
        ∃ u : Fin r → Chain (2 * k) (HSpace m),
          (∀ i, ChainIn (W i) (u i) ∧ IsSmoothChain (u i) ∧ IsCycle (u i)) ∧
          ∃ b, ChainIn X b ∧ boundary (2 * k) b = a -
            ∑ i, Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace m) => (F i).comp s) (u i)

/-- Single-variety parity-tagged Hodge decomposition on a smooth projective d-fold. -/
def H2 : Prop :=
  ∀ (n d k : ℕ) (X : Set (HSpace n)), 2 ≤ k → k + 2 ≤ d → SmoothProj n d X →
    ∀ L : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn X b → L (boundary (2 * k) b) = 0) →
    ∃ (P : Chain (2 * k) (HSpace n) →ₗ[ℚ] ℝ) (η : AmbientForm (HSpace n) (2 * k))
      (l : ℕ) (a : Fin l → ℕ) (ω : Fin l → AmbientForm (HSpace n) (2 * k)),
      (∀ b, ChainIn X b → P (boundary (2 * k) b) = 0) ∧
      ((∀ r : ℕ, ContDiff ℝ r η) ∧
      ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let f := fun t => projPt (g t)
          let df := fderiv ℝ f u
          (∀ v : Fin (2 * k + 1) → HChartSpace d,
            extDeriv η (f u) (fun t => df (v t)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace d,
            η (f u) (fun t => df (z • v t)) =
              (z ^ k * (star z) ^ k) * η (f u) (fun t => df (v t))) ∧
      (∀ t, a t ≤ 2 * k ∧ a t ≠ k) ∧
      (∀ t, (∀ r : ℕ, ContDiff ℝ r (ω t)) ∧
        ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let f := fun t' => projPt (g t')
            let df := fderiv ℝ f u
            (∀ v : Fin (2 * k + 1) → HChartSpace d,
              extDeriv (ω t) (f u) (fun i => df (v i)) = 0) ∧
            ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace d,
              ω t (f u) (fun i => df (z • v i)) =
                (z ^ a t * (star z) ^ (2 * k - a t)) * ω t (f u) (fun i => df (v i))) ∧
      ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
        (L c : ℝ) = (period η c).re + ∑ t, (period (ω t) c).re ∧
        P c = ∑ t, (-1 : ℝ) ^ (a t + k + 1) * (period (ω t) c).re

/-- Single-variety parity-split Hodge-Riemann coordinates in degree 2k on a (j + 1)-fold. -/
def H3 : Prop :=
  ∀ (m k j : ℕ) (W : Set (HSpace m)), 2 ≤ k → k + 1 ≤ j → j + 1 ≤ 2 * k →
    SmoothProj m (j + 1) W →
    let S := {v : Chain (2 * k) (HSpace m) | ChainIn W v ∧ IsSmoothChain v ∧ IsCycle v}
    let isT (a : ℕ) (ω : AmbientForm (HSpace m) (2 * k)) : Prop :=
      (∀ r : ℕ, ContDiff ℝ r ω) ∧
      ∀ (U : Set (HChartSpace (j + 1))) (g : HChartSpace (j + 1) → (Fin (m + 1) → ℂ)),
        HolLiftInto W U g → ∀ u ∈ U,
          (∀ v : Fin (2 * k + 1) → HChartSpace (j + 1),
            extDeriv ω (projPt (g u)) (fun t => fderiv ℝ (fun t' => projPt (g t')) u (v t)) = 0) ∧
          ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace (j + 1),
            ω (projPt (g u)) (fun t => fderiv ℝ (fun t' => projPt (g t')) u (z • v t)) =
              (z ^ a * (star z) ^ (2 * k - a)) *
                ω (projPt (g u)) (fun t => fderiv ℝ (fun t' => projPt (g t')) u (v t))
    ∃ (p q₁ q₂ : ℕ) (D : Fin p → Chain (2 * k) (HSpace m) →ₗ[ℚ] ℝ)
      (O₁ : Fin q₁ → Chain (2 * k) (HSpace m) →ₗ[ℚ] ℝ)
      (O₂ : Fin q₂ → Chain (2 * k) (HSpace m) →ₗ[ℚ] ℝ),
      (∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, (q : ℝ) =
        (∑ i, D i u * D i v) - (∑ r, O₁ r u * O₁ r v) + (∑ s, O₂ s u * O₂ s v)) ∧
      (∀ (x : Fin p → ℝ) (y₁ : Fin q₁ → ℝ) (y₂ : Fin q₂ → ℝ),
        (∀ v ∈ S, (∑ i, x i * D i v) + (∑ r, y₁ r * O₁ r v) + (∑ s, y₂ s * O₂ s v) = 0) →
        (∀ r, y₁ r = 0) ∧ (∀ s, y₂ s = 0)) ∧
      (∀ η, isT k η → ∃ x : Fin p → ℝ, ∀ v ∈ S, (period η v).re = ∑ i, x i * D i v) ∧
      (∀ (a : ℕ), a ≤ 2 * k → ∀ ω, isT a ω →
        (Odd (a + k) → ∃ y z : Fin q₁ → ℝ, ∀ v ∈ S,
          (period ω v).re = ∑ r, y r * O₁ r v ∧ (period ω v).im = ∑ r, z r * O₁ r v) ∧
        (a ≠ k → Even (a + k) → ∃ y z : Fin q₂ → ℝ, ∀ v ∈ S,
          (period ω v).re = ∑ s, y s * O₂ s v ∧ (period ω v).im = ∑ s, z s * O₂ s v))

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1.H2 := by
  intro resolve decompose polar n d k j X hX hk2 hkj hjd hj2k c hc sc zc pc Y sy small a ia za hb
  have kd : k + 2 ≤ d := by omega
  obtain ⟨b, ib, eb⟩ := hb
  obtain ⟨r, m, W, F, maps, image, onto⟩ := resolve n d k j X hk2 hkj hjd hj2k hX Y sy small
  obtain ⟨x, hx, b', ib', eb'⟩ := onto a ia za
  choose S mem using fun i => smooth_space m (2 * k) (W i)
  choose B fd sym sign using fun i =>
    let ⟨p, q₁, q₂, D, O₁, O₂, rat, ind, diag, off⟩ := polar m k j (W i) hk2 hkj hj2k (maps i).1
    source_parity_sign (S i) D O₁ O₂
      (fun u hu v hv => rat u ((mem i u).mp hu) v ((mem i v).mp hv))
      (fun xx y₁ y₂ h => ind xx y₁ y₂ (fun v hv => h v ((mem i v).mpr hv)))
      (fun η hη => by
        obtain ⟨xx, hxx⟩ := diag η (by
          refine ⟨hη.1, fun U g hg u hu => ?_⟩
          have ⟨hcl, hch⟩ := hη.2 U g hg u hu
          refine ⟨hcl, fun z hz v => ?_⟩
          have hksub : 2 * k - k = k := by omega
          simpa only [hksub] using hch z hz v)
        exact ⟨xx, fun v hv => hxx v ((mem i v).mp hv)⟩)
      (fun aa ha ho ω hω => by
        obtain ⟨y, z, hyz⟩ := (off aa ha ω hω).1 ho
        exact ⟨y, z, fun v hv => hyz v ((mem i v).mp hv)⟩)
      (fun aa ha hne he ω hω => by
        obtain ⟨y, z, hyz⟩ := (off aa ha ω hω).2 hne he
        exact ⟨y, z, fun v hv => hyz v ((mem i v).mp hv)⟩)
  obtain ⟨Dbd, db⟩ := boundary_space n (2 * k) X
  let f (i : Fin r) : Chain (2 * k) (HSpace m) →ₗ[ℚ] Chain (2 * k) (HSpace n) :=
    Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2 * k) (HSpace m) => (F i).comp s)
  let H (i : Fin r) (v : Chain (2 * k) (HSpace m)) :=
    ∀ θ, OffDiagonalTest (W i) (j + 1) k θ → period θ v = 0
  have initial : c - ∑ i, f i (x i) ∈ Dbd := by
    refine (db _).mpr ⟨b + b', chainIn_add ib ib', ?_⟩
    rw [map_add, eb, eb', sub_add_sub_cancel]
    rfl
  suffices lifted : ∃ u : Fin r → Chain (2 * k) (HSpace m),
      (∀ i, u i ∈ S i ∧ H i (u i)) ∧ c - ∑ i, f i (u i) ∈ Dbd by
    obtain ⟨u, hu, bound⟩ := lifted
    refine ⟨r, m, W, F, u, ?_, image, (db _).mp bound⟩
    intro i
    obtain ⟨hi, si, zi⟩ := (mem i _).mp (hu i).1
    exact ⟨(maps i).1, (maps i).2.1, hi, si, zi, (hu i).2⟩
  apply simultaneous S Dbd f B fd sym H c _ x (fun i => (mem i _).mpr (hx i)) initial
  intro L L0
  obtain ⟨P, η, l, aa, ω, P0, hη, haa, hω, dec⟩ := decompose n d k X hk2 kd hX L
    (fun t ht => L0 _ ((db _).mpr ⟨t, ht, rfl⟩))
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [(dec c hc sc zc).2]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hOff : OffDiagonalTest X d k (ω t) :=
      ⟨(hω t).1, aa t, 2 * k - aa t, by have := (haa t).1; omega,
        by have := (haa t).1; have := (haa t).2; omega, (hω t).2⟩
    rw [pc _ hOff, Complex.zero_re, mul_zero]
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := (db _).mp hv
    exact P0 t ht
  intro i u hu normal
  obtain ⟨_, into, sm, tan⟩ := maps i
  let pull (form : AmbientForm (HSpace n) (2 * k)) : AmbientForm (HSpace m) (2 * k) :=
    fun y => (form (F i y)).compContinuousLinearMap (fderiv ℝ (F i) y)
  have id (v) (hv : v ∈ S i) :
      (L (f i v) : ℝ) = (period (pull η) v).re + ∑ t, (period (pull (ω t)) v).re ∧
      P (f i v) = ∑ t, (-1 : ℝ) ^ (aa t + k + 1) * (period (pull (ω t)) v).re := by
    obtain ⟨iv, sv, zv⟩ := (mem i _).mp hv
    obtain ⟨e1, e2⟩ := dec (f i v) (chainIn_mono into.image_subset (push_in (F i) iv))
      (smooth_push (F i) sm sv) (push_cycle (F i) zv)
    have per (θ : AmbientForm (HSpace n) (2 * k)) :
        period θ (f i v) = period (pull θ) v := chain_pull (F i) sm θ v sv
    rw [per] at e1
    refine ⟨e1.trans (by
      congr 1
      exact Finset.sum_congr rfl fun t _ => congrArg Complex.re (per (ω t))),
      e2.trans (Finset.sum_congr rfl fun t _ =>
        congrArg ((-1 : ℝ) ^ (aa t + k + 1) * ·) (congrArg Complex.re (per (ω t))))⟩
  have hpull_ω (t : Fin l) :=
    character_pull (a := aa t) (b := 2 * k - aa t) (F i) sm tan (ω t) (hω t)
  have result := sign i u hu (pull η)
    (character_pull (a := k) (b := k) (F i) sm tan η hη)
    l aa (fun t => pull (ω t)) haa hpull_ω
    (fun v hv => by rw [← normal v hv, (id v hv).1])
  rw [(id u hu).2]
  exact result

end OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1_H2_R1
