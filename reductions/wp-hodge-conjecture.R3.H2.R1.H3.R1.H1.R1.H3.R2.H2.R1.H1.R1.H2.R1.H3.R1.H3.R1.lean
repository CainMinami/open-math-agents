import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R2.H2.R1.H1.R1.H2.R1.H3.R1.H3.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R2.H2.R1.H1.R1.H2.R1.H3.R1.H3
-- Credit: @drdedge, building on @Zihanbubu's #428532.
-- Credit: @William7743 for signed splitting, polarization, orthogonal correction,
-- regular extension and the chain lemmas in the divisorial detection reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c5b941aac9b09e8ce0485a25f0421c49563558a9/reductions/wp-hodge-conjecture.R3.H2.R3.lean
-- Includes @matthewalbert-tech's chain operations, @AnilAlapati's projective
-- calculations and @tharunekam's simplex work as in that reduction.

/-!
## Lifting a given rational Hodge class along a fixed source

The first input is ordinary homological descent along the given algebraic map.
The other inputs are the single-variety signed decomposition and polarization
already proved on R3.H2.R3. No detection hypothesis from that route is used.

Correct an ordinary lift by an element of the kernel over the rationals.
For the resulting normal covector, the signed period difference vanishes
both on the kernel and over the prescribed Hodge class, forcing the two
off-diagonal blocks of the corrected lift to vanish separately.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
open MeasureTheory Set OMA.S_wp_hodge_conjecture
open scoped BigOperators Topology Classical

def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k, k+2 ≤ d →
    ∀ m Y, SmoothProj m (d-1) Y → ∀ h : C(HSpace m,HSpace n),
      MapsTo h Y X →
      (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Y →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = h (projPt w)) →
      ∀ a : Chain (2*k) (HSpace n), ChainIn (h '' Y) a → IsCycle a →
      ∃ u : Chain (2*k) (HSpace m), ChainIn Y u ∧ IsSmoothChain u ∧ IsCycle u ∧
        ∃ b, ChainIn X b ∧ boundary (2*k) b =
          a - Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) (HSpace m) => h.comp s) u

/-- Hodge decomposition of one ambient covector, together with
a closed real cochain recording odd minus even off-diagonal terms. -/
def H2 : Prop :=
  ∀ (n d k : ℕ) (X : Set (HSpace n)), 1 ≤ k → k < d → SmoothProj n d X →
    ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) →
    let T (a b : ℕ) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      (∀ r : ℕ, ContDiff ℝ r ω) ∧
        ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let f := fun t => projPt (g t)
            let D := fderiv ℝ f u
            (∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
            ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
              ω (f u) (fun j => D (z • v j)) =
                (z^a * (star z)^b) * ω (f u) (fun j => D (v j))
    let block (even : Bool) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      ∃ a b, a+b = 2*k ∧ a ≠ b ∧ (even = true ↔ a%2 = k%2) ∧ T a b ω
    ∃ (P : Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
      (η : AmbientForm (HSpace n) (2*k)) (l h : ℕ)
      (α : Fin l → AmbientForm (HSpace n) (2*k)) (β : Fin h → AmbientForm (HSpace n) (2*k)),
      (∀ b, ChainIn X b → P (boundary (2*k) b) = 0) ∧ T k k η ∧
      (∀ i, block true (α i)) ∧ (∀ i, block false (β i)) ∧
      ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v →
        (L v : ℝ) = (period η v).re + (∑ i, (period (α i) v).re) +
          (∑ i, (period (β i) v).re) ∧
        P v = (∑ i, (period (β i) v).re) - (∑ i, (period (α i) v).re)

/-- One-variety polarization input. D, E and O are real coordinates
for the diagonal, even off-diagonal and odd off-diagonal readings.
Gram values are required to be rational only on smooth cycles. -/
def H3 : Prop :=
  ∀ (n d k : ℕ) (X : Set (HSpace n)), 1 ≤ k → k ≤ d → SmoothProj n d X →
    let T (a b : ℕ) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      (∀ r : ℕ, ContDiff ℝ r ω) ∧
        ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let f := fun t => projPt (g t)
            let D := fderiv ℝ f u
            (∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
            ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
              ω (f u) (fun j => D (z • v j)) =
                (z^a * (star z)^b) * ω (f u) (fun j => D (v j))
    let block (even : Bool) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      ∃ a b, a+b = 2*k ∧ a ≠ b ∧ (even = true ↔ a%2 = k%2) ∧ T a b ω
    let S := {v : Chain (2*k) (HSpace n) | ChainIn X v ∧ IsSmoothChain v ∧ IsCycle v}
    let reads {a : ℕ} (M : Fin a → Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
        (p : Chain (2*k) (HSpace n) → ℝ) : Prop :=
      ∃ x : Fin a → ℝ, ∀ v ∈ S, p v = ∑ i, x i * M i v
    let fits {a : ℕ} (M : Fin a → Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
        (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      reads M (fun v => (period ω v).re) ∧ reads M (fun v => (period ω v).im)
    ∃ (a b c : ℕ) (D : Fin a → Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
      (E : Fin b → Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
      (O : Fin c → Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ),
      (∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, (q : ℝ) =
        (∑ i, D i u * D i v) + (∑ i, E i u * E i v) - ∑ i, O i u * O i v) ∧
      (∀ (x : Fin a → ℝ) (y : Fin b → ℝ) (z : Fin c → ℝ),
         (∀ v ∈ S, (∑ i, x i * D i v) = (∑ i, y i * E i v) + ∑ i, z i * O i v) →
           (∀ i, y i = 0) ∧ ∀ i, z i = 0) ∧
      (∀ η, T k k η → reads D (fun v => (period η v).re)) ∧
      (∀ ω, block true ω → fits E ω) ∧ ∀ ω, block false ω → fits O ω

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
section RestrictForm
variable {V : Type} [AddCommGroup V] [Module ℚ V] {a b : ℕ}

/-- Only the smooth cycles have to satisfy the arithmetic condition.
Extend the form using a common rational projection onto that subspace. -/
lemma restrict_form (S : Submodule ℚ V)
    (D : Fin a → V →ₗ[ℚ] ℝ) (O : Fin b → V →ₗ[ℚ] ℝ)
    (rat : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, (q : ℝ) =
      (∑ i, D i u * D i v) - ∑ j, O j u * O j v) :
    ∃ B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ, FiniteDimensional ℚ B.range ∧
      (∀ u v, B u v = B v u) ∧
      (∀ u ∈ S, ∀ v ∈ S, (B u v : ℝ) =
        (∑ i, D i u * D i v) - ∑ j, O j u * O j v) ∧
      ∀ u ∈ S, (∀ i, D i u = 0) → (∀ j, O j u = 0) → B u = 0 := by
  let g := S.subtype.leftInverse
  let p := S.subtype.comp g
  have pp (u : V) (hu : u ∈ S) : p u = u := by
    have h := LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr S.subtype_injective)
    exact congrArg Subtype.val (LinearMap.congr_fun h ⟨u,hu⟩)
  obtain ⟨B,fd,sym,eq⟩ := from_periods (fun i => (D i).comp p)
    (fun j => (O j).comp p) (fun u v => rat (p u) (g u).property (p v) (g v).property)
  refine ⟨B,fd,sym,?_,?_⟩
  · intro u hu v hv
    simpa only [LinearMap.comp_apply,pp u hu,pp v hv] using eq u v
  · intro u hu hD hO
    ext v
    apply Rat.cast_injective (α := ℝ)
    simp only [eq,LinearMap.comp_apply,pp u hu,hD,hO,zero_mul,Finset.sum_const_zero,
      sub_zero,LinearMap.zero_apply,Rat.cast_zero]

lemma squares_zero {ι : Type} [Fintype ι] (f : ι → ℝ)
    (h : (∑ i, (f i)^2) = 0) : ∀ i, f i = 0 := by
  intro i
  have k := Finset.single_le_sum (f := fun i => (f i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [h,k]

end RestrictForm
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

end Pull

section SingleLift
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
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

end SingleLift

-- Basic chain lemmas adapted from @matthewalbert-tech, R2.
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

section Chains
variable {n m k r j : ℕ}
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

lemma smooth_space (m j : ℕ) (Z : Set (HSpace m)) :
    ∃ S : Submodule ℚ (Chain j (HSpace m)),
      ∀ v, v ∈ S ↔ ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v := by
  let S : Submodule ℚ (Chain j (HSpace m)) :=
    { carrier := {v | ChainIn Z v ∧ IsSmoothChain v ∧ IsCycle v}
      zero_mem' := ⟨OMA.R_wp_hodge_conjecture_R3.zero_in _ _, fun _ h => absurd rfl h, OMA.R_wp_hodge_conjecture_R3.zero_cycle _⟩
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
      zero_mem' := ⟨0,OMA.R_wp_hodge_conjecture_R3.zero_in _ _,map_zero _⟩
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

-- Projector and endpoint calculations from R2, including the proof of
-- @Baseball6438 and the point argument also considered by @AnilAlapati.
section InitialGeometry
open MvPolynomial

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
end InitialGeometry

namespace ProjectiveImages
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

end ProjectiveImages
section Extensions

open scoped Manifold ContDiff
open Set Filter Topology
namespace GeometricExtension

/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (normSum_ne_zero' hz))

open ProjectiveImages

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

set_option maxHeartbeats 2400000 in
/-- Select a smooth ambient extension agreeing on the source.
Verify complex tangent compatibility by padding coordinates. -/
theorem regular_extension :
  ∀ (m n s : ℕ) (Z : Set (HSpace m)) (X : Set (HSpace n)) (F : C(HSpace m,HSpace n)),
    SmoothProj m s Z → SmoothProj n (s+1) X → MapsTo F Z X →
    (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)) →
    ∃ G : C(HSpace m,HSpace n), EqOn F G Z ∧ (∀ j : ℕ, ContDiff ℝ j G) ∧
      (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = G (projPt w)) ∧
      ∀ (U : Set (HChartSpace s)) (g : HChartSpace s → (Fin (m+1) → ℂ)),
        HolLiftInto Z U g → ∀ u ∈ U,
        ∃ (V : Set (HChartSpace (s+1))) (h : HChartSpace (s+1) → (Fin (n+1) → ℂ)),
          HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = G (projPt (g u)) ∧
            ∃ L : HChartSpace s →ₗ[ℂ] HChartSpace (s+1), ∀ v,
              fderiv ℝ G (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
                fderiv ℝ (fun t => projPt (h t)) w (L v) := by
  intro m n s Z X F hz _ into reg
  let RegularOn (Z : Set (HSpace m)) (f : HSpace m → HSpace n) : Prop :=
    ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = f (projPt w)

  have regular_congr {Z : Set (HSpace m)} {f g : HSpace m → HSpace n}
      (reg : RegularOn Z f) (eq : EqOn f g Z) : RegularOn Z g := by
    intro z nz hz
    obtain ⟨e,P,hp,ne,ok⟩ := reg z nz hz
    exact ⟨e,P,hp,ne,fun w nw hw nt => (ok w nw hw nt).trans (eq hw)⟩

  let col (t : Fin (m+1)) (x : HSpace m) : Fin (m+1) → ℂ := fun i => x (i,t)

  have col_eq (t : Fin (m+1)) (z : Fin (m+1) → ℂ) :
      col t (projPt z) = (star (z t) / (∑ j, z j * star (z j))) • z := by
    ext i
    simp only [col,projPt,Pi.smul_apply,smul_eq_mul]
    ring

  have from_col {Z : Set (HSpace m)} (alg : ProjAlg m Z) {x : HSpace m} (hx : x ∈ Z)
      (t : Fin (m+1)) (nc : col t x ≠ 0) : projPt (col t x) = x := by
    obtain ⟨_,_,eq⟩ := alg
    obtain ⟨z,nz,rfl,_⟩ := (eq x).mp hx
    rw [col_eq] at nc ⊢
    apply projPt_smul
    intro e
    exact nc (by rw [e,zero_smul])

  have polynomial_smooth (p : MvPolynomial (Fin (m+1)) ℂ) :
      ContDiff ℂ ∞ (fun z => MvPolynomial.eval z p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact contDiff_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul,MvPolynomial.eval_X]
      exact hp.mul (contDiff_apply ℂ ℂ i)

  have local_smooth {Z : Set (HSpace m)} (alg : ProjAlg m Z)
      {f : HSpace m → HSpace n} (reg : RegularOn Z f) (x : HSpace m) (hx : x ∈ Z) :
      ∃ U ∈ 𝓝 x, ∃ g : HSpace m → HSpace n, ContDiffOn ℝ ∞ g U ∧ EqOn f g (Z ∩ U) := by
    have pick : ∃ t, col t x ≠ 0 := by
      obtain ⟨_,_,eq⟩ := alg
      obtain ⟨z,nz,rfl,_⟩ := (eq x).mp hx
      obtain ⟨t,ht⟩ : ∃ t, z t ≠ 0 := by
        by_contra! h
        exact nz (funext h)
      refine ⟨t,?_⟩
      rw [col_eq]
      exact smul_ne_zero (div_ne_zero (star_ne_zero.mpr ht) (normSum_ne_zero' nz)) nz
    obtain ⟨t,ht⟩ := pick
    have ct : Continuous (col t) := continuous_pi fun i => continuous_apply (i,t)
    have pt := from_col alg hx t ht
    obtain ⟨e,P,_,np,ok⟩ := reg (col t x) ht (by rwa [pt])
    let v : HSpace m → Fin (n+1) → ℂ := fun y i => MvPolynomial.eval (col t y) (P i)
    have cv : Continuous v := continuous_pi fun i => (P i).continuous_eval.comp ct
    have nv : v x ≠ 0 := np
    have loc (y : HSpace m) (hy : y ∈ Z) (hc : col t y ≠ 0) (hv : v y ≠ 0) :
        f y = (projPt ∘ v) y := by
      have py := from_col alg hy t hc
      exact (congrArg f py.symm).trans (ok (col t y) hc (by rwa [py]) hv).symm
    let U := {y | col t y ≠ 0 ∧ v y ≠ 0}
    have hU : U ∈ 𝓝 x := (ct.continuousAt.eventually_ne ht).and
      (cv.continuousAt.eventually_ne nv)
    refine ⟨U,hU,projPt ∘ v,?_,fun y hy => loc y hy.1 hy.2.1 hy.2.2⟩
    have colD : ContDiff ℝ ∞ (col t) := contDiff_pi.mpr fun i => contDiff_apply ℝ ℂ (i,t)
    have vD : ContDiff ℝ ∞ v := contDiff_pi.mpr fun i =>
      ((polynomial_smooth (P i)).restrict_scalars ℝ).comp colD
    intro y hy
    exact ((contDiffAt_projPt hy.2 ∞).comp y vD.contDiffAt).contDiffWithinAt

  have ambient_smooth {Z : Set (HSpace m)} (alg : ProjAlg m Z)
      {f : HSpace m → HSpace n} (reg : RegularOn Z f) :
      ∃ F : C(HSpace m,HSpace n), EqOn f F Z ∧ RegularOn Z F ∧ ContDiff ℝ ∞ F := by
    classical
    let T : HSpace m → Set (HSpace n) := fun x => if x ∈ Z then {f x} else univ
    have cv : ∀ x, Convex ℝ (T x) := by
      intro x
      by_cases hx : x ∈ Z
      · simpa only [T,if_pos hx] using convex_singleton (𝕜 := ℝ) (f x)
      · simpa only [T,if_neg hx] using (convex_univ : Convex ℝ (univ : Set (HSpace n)))
    have localChoice : ∀ x, ∃ U ∈ 𝓝 x, ∃ g : HSpace m → HSpace n,
        ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, g y ∈ T y := by
      intro x
      by_cases hx : x ∈ Z
      · obtain ⟨U,hU,g,hg,eq⟩ := local_smooth alg reg x hx
        refine ⟨U,hU,g,hg,?_⟩
        intro y hy
        by_cases h : y ∈ Z
        · simpa only [T,if_pos h,mem_singleton_iff] using (eq ⟨h,hy⟩).symm
        · simp [T,h]
      · refine ⟨Zᶜ,(projective_compact alg).isClosed.isOpen_compl.mem_nhds hx,
          fun _ => 0,contDiffOn_const,?_⟩
        intro y hy
        simp [T,show y ∉ Z from hy]
    obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
      𝓘(ℝ,HSpace m) (n := ⊤) cv (by simpa only [contMDiffOn_iff_contDiffOn] using localChoice)
    have diff : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp g.contMDiff
    have eq : EqOn f g Z := by
      intro x hx
      exact (show g x = f x by simpa only [T,if_pos hx,mem_singleton_iff] using hg x).symm
    exact ⟨⟨g,diff.continuous⟩,eq,regular_congr reg eq,diff⟩

  have hol_post {r : ℕ} {Z : Set (HSpace m)} {X : Set (HSpace n)} {F : HSpace m → HSpace n}
      (reg : RegularOn Z F) (maps : MapsTo F Z X)
      {U : Set (HChartSpace r)} {g : HChartSpace r → (Fin (m+1) → ℂ)}
      (hg : HolLiftInto Z U g) {u : HChartSpace r} (hu : u ∈ U) :
      ∃ (W : Set (HChartSpace r)) (h : HChartSpace r → (Fin (n+1) → ℂ)),
        HolLiftInto X W h ∧ u ∈ W ∧ ∀ t ∈ W, projPt (h t) = F (projPt (g t)) := by
    obtain ⟨e,P,_,ne,ok⟩ := reg (g u) (hg.2.2 _ hu).1 (hg.2.2 _ hu).2
    let h : HChartSpace r → (Fin (n+1) → ℂ) := fun t i => MvPolynomial.eval (g t) (P i)
    have dh : DifferentiableOn ℂ h U := by
      apply differentiableOn_pi.mpr
      intro i
      exact ((polynomial_smooth (P i)).differentiable (by simp)).comp_differentiableOn hg.2.1
    let W := U ∩ {t | h t ≠ 0}
    have wo : IsOpen W := by
      apply isOpen_iff_mem_nhds.mpr
      rintro t ⟨ht,hn⟩
      have nh := hg.1.mem_nhds ht
      exact inter_mem nh ((dh.continuousOn.continuousAt nh).eventually_ne hn)
    have eq (t : HChartSpace r) (ht : t ∈ W) : projPt (h t) = F (projPt (g t)) :=
      ok (g t) (hg.2.2 t ht.1).1 (hg.2.2 t ht.1).2 ht.2
    exact ⟨W,h,⟨wo,dh.mono inter_subset_left,fun t ht =>
      ⟨ht.2,(eq t ht).symm ▸ maps (hg.2.2 _ ht.1).2⟩⟩,⟨hu,ne⟩,eq⟩

  have padding {r : ℕ} {d : ℕ} (le : r ≤ d) :
      ∃ (E : HChartSpace r →L[ℂ] HChartSpace d)
        (R : HChartSpace d →L[ℂ] HChartSpace r), ∀ u, R (E u) = u := by
    let R : HChartSpace d →L[ℂ] HChartSpace r :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i.castLE le)
    let E : HChartSpace r →ₗ[ℂ] HChartSpace d :=
      { toFun := fun u i => if h : i.val < r then u ⟨i.val,h⟩ else 0
        map_add' := by
          intro a b
          ext i
          by_cases hi : i.val < r <;> simp [hi]
        map_smul' := by
          intro a b
          ext i
          by_cases hi : i.val < r <;> simp [hi] }
    refine ⟨E.toContinuousLinearMap,R,?_⟩
    intro u
    funext i
    change (if h : i.val < r then u ⟨i.val,h⟩ else 0) = u i
    simp [i.isLt]

  have diff_proj {m r : ℕ} {Z : Set (HSpace m)} {U : Set (HChartSpace r)}
      {g : HChartSpace r → (Fin (m+1) → ℂ)} (hg : HolLiftInto Z U g)
      {u : HChartSpace r} (hu : u ∈ U) :
      DifferentiableAt ℝ (fun t => projPt (g t)) u :=
    ((contDiffAt_projPt (hg.2.2 _ hu).1 1).differentiableAt one_ne_zero).comp u
      ((hg.2.1.differentiableAt (hg.1.mem_nhds hu)).restrictScalars ℝ)

  have tangent {r : ℕ} {Z : Set (HSpace m)} {X : Set (HSpace n)} {F : HSpace m → HSpace n}
      (reg : RegularOn Z F) (maps : MapsTo F Z X) (diff : Differentiable ℝ F)
      {d : ℕ} (le : r ≤ d)
      {U : Set (HChartSpace r)} {g : HChartSpace r → (Fin (m+1) → ℂ)}
      (hg : HolLiftInto Z U g) {u : HChartSpace r} (hu : u ∈ U) :
      ∃ (V : Set (HChartSpace d)) (h : HChartSpace d → (Fin (n+1) → ℂ)),
        HolLiftInto X V h ∧ ∃ w ∈ V, projPt (h w) = F (projPt (g u)) ∧
          ∃ L : HChartSpace r →ₗ[ℂ] HChartSpace d, ∀ v,
            fderiv ℝ F (projPt (g u)) (fderiv ℝ (fun t => projPt (g t)) u v) =
              fderiv ℝ (fun t => projPt (h t)) w (L v) := by
    obtain ⟨W,p,hp,uw,eq⟩ := hol_post reg maps hg hu
    obtain ⟨E,R,re⟩ := padding le
    let h := p ∘ R
    let V := R ⁻¹' W
    have hh : HolLiftInto X V h :=
      ⟨hp.1.preimage R.continuous,hp.2.1.comp R.differentiable.differentiableOn (by exact mapsTo_preimage _ _),
        fun t ht => hp.2.2 _ ht⟩
    have hw : E u ∈ V := by change R (E u) ∈ W; rwa [re]
    have loc : (F ∘ (fun t => projPt (g t))) =ᶠ[𝓝 u]
        ((fun t => projPt (h t)) ∘ (E.restrictScalars ℝ)) := by
      filter_upwards [hp.1.mem_nhds uw] with t ht
      change F (projPt (g t)) = projPt (p (R (E t)))
      rw [re,eq t ht]
    refine ⟨V,h,hh,E u,hw,loc.eq_of_nhds.symm,E.toLinearMap,?_⟩
    intro v
    have e := loc.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp u (diff _) (diff_proj hg hu),
      fderiv_comp (f := (E.restrictScalars ℝ)) u (diff_proj hh hw) (E.restrictScalars ℝ).differentiableAt,
      ContinuousLinearMap.fderiv] at e
    exact DFunLike.congr_fun e v
  obtain ⟨G,eq,hg,cd⟩ := ambient_smooth hz.1 (f := F) reg
  have im : MapsTo G Z X := fun _ hx => (eq hx) ▸ into hx
  refine ⟨G,eq,contDiff_infty.mp cd,hg,?_⟩
  intro U g h u hu
  exact tangent hg im (cd.differentiable (by simp)) (Nat.le_succ s) h hu

end GeometricExtension

end Extensions
section Sums
variable {V : Type} [AddCommGroup V] [Module ℚ V] {a b c : ℕ}

theorem read_sum {l : ℕ} {S : Set V} {D : Fin a → V →ₗ[ℚ] ℝ} {p : Fin l → V → ℝ}
    (h : ∀ i, ∃ x : Fin a → ℝ, ∀ v ∈ S, p i v = ∑ j, x j * D j v) :
    ∃ x : Fin a → ℝ, ∀ v ∈ S, (∑ i, p i v) = ∑ j, x j * D j v := by
  choose x hx using h
  refine ⟨fun i => ∑ t, x t i,?_⟩
  intro v hv
  simp only [fun i => hx i v hv,Finset.sum_mul]
  exact Finset.sum_comm

theorem append_gram (D : Fin a → V →ₗ[ℚ] ℝ) (E : Fin b → V →ₗ[ℚ] ℝ) (u v : V) :
    (∑ i, Fin.append D E i u * Fin.append D E i v) =
      (∑ i, D i u * D i v) + ∑ i, E i u * E i v := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem rational (S : Submodule ℚ V) (D : Fin a → V →ₗ[ℚ] ℝ)
    (E : Fin b → V →ₗ[ℚ] ℝ) (O : Fin c → V →ₗ[ℚ] ℝ)
    (rat : ∀ u ∈ S, ∀ v ∈ S, ∃ q : ℚ, (q : ℝ) = ((∑ i, D i u * D i v) + (∑ i, E i u * E i v) - ∑ i, O i u * O i v)) :
    ∃ B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ, FiniteDimensional ℚ B.range ∧
      (∀ u v, B u v = B v u) ∧
      (∀ u ∈ S, ∀ v ∈ S, (B u v : ℝ) = ((∑ i, D i u * D i v) + (∑ i, E i u * E i v) - ∑ i, O i u * O i v)) ∧
      ∀ u ∈ S, (∀ i, D i u = 0) → (∀ i, E i u = 0) → (∀ j, O j u = 0) → B u = 0 := by
  obtain ⟨B,fd,sym,eq,rad⟩ := restrict_form S (Fin.append D E) O (by
    intro u hu v hv
    obtain ⟨q,hq⟩ := rat u hu v hv
    exact ⟨q,by rw [hq,← append_gram]⟩)
  refine ⟨B,fd,sym,?_,?_⟩
  · intro u hu v hv
    rw [← append_gram]
    exact eq u hu v hv
  · intro u hu zd ze zo
    apply rad u hu _ zo
    intro i
    cases i using Fin.addCases with
    | left i => simpa using zd i
    | right i => simpa using ze i

/-- The ordinary sum of the two readings has no fixed sign.
Changing the sign of the even off-diagonal part gives a negative
sum of squares, with equality detecting both vanishing conditions. -/
theorem both_signs {S : Set V} {D : Fin a → V →ₗ[ℚ] ℝ}
    {E : Fin b → V →ₗ[ℚ] ℝ} {O : Fin c → V →ₗ[ℚ] ℝ}
    (sep : ∀ (x : Fin a → ℝ) (y : Fin b → ℝ) (z : Fin c → ℝ),
       (∀ v ∈ S, (∑ i, x i * D i v) = (∑ i, y i * E i v) + ∑ i, z i * O i v) →
         (∀ i, y i = 0) ∧ ∀ i, z i = 0)
    (u : V) (hu : u ∈ S) {p q w : V → ℝ}
    (dp : ∃ x : Fin a → ℝ, ∀ v ∈ S, p v = ∑ i, x i * D i v)
    (eq : ∃ x : Fin b → ℝ, ∀ v ∈ S, q v = ∑ i, x i * E i v)
    (ow : ∃ x : Fin c → ℝ, ∀ v ∈ S, w v = ∑ i, x i * O i v)
    (rep : ∀ v ∈ S, ((∑ i, D i u * D i v) + (∑ i, E i u * E i v) - ∑ i, O i u * O i v) = p v + q v + w v) :
    w u - q u = -((∑ i, (E i u)^2) + ∑ i, (O i u)^2) ∧
    ((∀ i, E i u = 0) → (∀ i, O i u = 0) → ∀ v ∈ S, q v = 0 ∧ w v = 0) := by
  obtain ⟨x,hx⟩ := dp
  obtain ⟨y,hy⟩ := eq
  obtain ⟨z,hz⟩ := ow
  obtain ⟨hE,hO⟩ := sep (fun i => D i u - x i) (fun i => y i - E i u)
    (fun i => z i + O i u) (by
      intro v hv
      have h := rep v hv
      rw [hx v hv,hy v hv,hz v hv] at h
      simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h ⊢
      linarith only [h])
  have valE : q u = ∑ i, (E i u)^2 := by
    rw [hy u hu]
    exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_zero.mp (hE i),pow_two]
  have valO : w u = -(∑ i, (O i u)^2) := by
    rw [hz u hu,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eq_neg_of_add_eq_zero_left (hO i),neg_mul,pow_two]
  refine ⟨by rw [valE,valO]; ring,?_⟩
  intro ze zo v hv
  have ey (i) : y i = 0 := (sub_eq_zero.mp (hE i)).trans (ze i)
  have oz (i) : z i = 0 := by simpa only [zo,add_zero] using hO i
  rw [hy v hv,hz v hv]
  simp [ey,oz]

theorem sign_zero {S : Submodule ℚ V} {D : Fin a → V →ₗ[ℚ] ℝ}
    {E : Fin b → V →ₗ[ℚ] ℝ} {O : Fin c → V →ₗ[ℚ] ℝ}
    {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ}
    (form : ∀ u ∈ S, ∀ v ∈ S, (B u v : ℝ) = ((∑ i, D i u * D i v) + (∑ i, E i u * E i v) - ∑ i, O i u * O i v))
    (rad : ∀ u ∈ S, (∀ i, D i u = 0) → (∀ i, E i u = 0) → (∀ i, O i u = 0) → B u = 0)
    (u : V) (hu : u ∈ S) {t : ℝ} (ht : t = -((∑ i, (E i u)^2) + ∑ i, (O i u)^2)) :
    t ≤ 0 ∧ (t = 0 → ((∀ i, E i u = 0) ∧ ∀ i, O i u = 0) ∧
      0 ≤ B u u ∧ (B u u = 0 → B u = 0)) := by
  have e : 0 ≤ ∑ i, (E i u)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have o : 0 ≤ ∑ i, (O i u)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith only [e,o,ht],fun z => ?_⟩
  have ze := squares_zero (fun i => E i u) (by linarith only [e,o,ht,z])
  have zo := squares_zero (fun i => O i u) (by linarith only [e,o,ht,z])
  have hB : (B u u : ℝ) = ∑ i, (D i u)^2 := by
    simp only [form u hu u hu,ze,zo,mul_zero,Finset.sum_const_zero,sub_zero,add_zero,pow_two]
  refine ⟨⟨ze,zo⟩,?_,?_⟩
  · have p : 0 ≤ (B u u : ℝ) := hB.symm ▸
      (show 0 ≤ ∑ i, (D i u)^2 from Finset.sum_nonneg fun i _ => sq_nonneg _)
    exact_mod_cast p
  · intro null
    apply rad u hu _ ze zo
    apply squares_zero (fun i => D i u)
    rw [← hB,null,Rat.cast_zero]

end Sums

theorem read_pair {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V}
    {a : ℕ} {M : Fin a → V →ₗ[ℚ] ℝ} {p : V → ℂ}
    (h : (∃ x : Fin a → ℝ, ∀ v ∈ S, (p v).re = ∑ i, x i * M i v) ∧
         (∃ y : Fin a → ℝ, ∀ v ∈ S, (p v).im = ∑ i, y i * M i v))
    (u : V) (hu : u ∈ S) (z : ∀ i, M i u = 0) : p u = 0 := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := h
  apply Complex.ext
  · simp [hx u hu,z]
  · simp [hy u hu,z]

section Signs
variable {n k d : ℕ}
theorem source_sign (polar : H3) {X : Set (HSpace n)} (hk : 1 ≤ k)
    (kd : k ≤ d) (hX : SmoothProj n d X)
    (S : Submodule ℚ (Chain (2*k) (HSpace n))) (mem : ∀ u, u ∈ S ↔ ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u) :
    let T (a b : ℕ) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      (∀ r : ℕ, ContDiff ℝ r ω) ∧
        ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let f := fun t => projPt (g t)
            let D := fderiv ℝ f u
            (∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
            ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
              ω (f u) (fun j => D (z • v j)) =
                (z^a * (star z)^b) * ω (f u) (fun j => D (v j))
    let block (even : Bool) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      ∃ a b, a+b = 2*k ∧ a ≠ b ∧ (even = true ↔ a%2 = k%2) ∧ T a b ω
    ∃ B : Chain (2*k) (HSpace n) →ₗ[ℚ] Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
      FiniteDimensional ℚ B.range ∧ (∀ u v, B u v = B v u) ∧
      ∀ u ∈ S, ∀ η, T k k η →
      ∀ (l h : ℕ) (α : Fin l → AmbientForm (HSpace n) (2*k))
        (β : Fin h → AmbientForm (HSpace n) (2*k)),
        (∀ i, block true (α i)) → (∀ i, block false (β i)) →
        (∀ v ∈ S, (B u v : ℝ) = (period η v).re +
          (∑ i, (period (α i) v).re) + (∑ i, (period (β i) v).re)) →
        let t := (∑ i, (period (β i) u).re) - (∑ i, (period (α i) u).re)
        t ≤ 0 ∧ (t = 0 →
          (∀ θ, OffDiagonalTest X d k θ → period θ u = 0) ∧
          0 ≤ B u u ∧ (B u u = 0 → B u = 0) ∧
          (∀ v ∈ S, (B u v : ℝ) = (period η v).re) ∧
          (B u u = 0 → ∀ θ, T k k θ → (period θ u).re = 0) ∧
          ∀ v ∈ S, (∑ i, (period (β i) v).re) - (∑ i, (period (α i) v).re) = 0) := by
  obtain ⟨a,b,c,D,E,O,rat,sep,diag,ev,od⟩ := polar n d k X hk kd hX
  obtain ⟨B,fd,sym,form,rad⟩ := rational S D E O (fun u hu v hv =>
    rat _ ((mem u).mp hu) _ ((mem v).mp hv))
  refine ⟨B,fd,sym,?_⟩
  intro u hu η hη l h α β hα hβ rep
  have even := read_sum (D := E) (p := fun i v => (period (α i) v).re) fun i => (ev (α i) (hα i)).1
  have odd := read_sum (D := O) (p := fun i v => (period (β i) v).re) fun i => (od (β i) (hβ i)).1
  have signs := both_signs (D := D) (E := E) (O := O)
    (p := fun v => (period η v).re)
    (q := fun v => ∑ i, (period (α i) v).re)
    (w := fun v => ∑ i, (period (β i) v).re)
    sep u ((mem u).mp hu) (diag η hη) even odd (fun v hv =>
    (form u hu _ ((mem v).mpr hv)).symm.trans (rep v ((mem v).mpr hv)))
  obtain ⟨bound,van⟩ := sign_zero (D := D) (E := E) (O := O) form rad u hu signs.1
  refine ⟨bound,fun z => ?_⟩
  obtain ⟨⟨ze,zo⟩,pos⟩ := van z
  refine ⟨?_,pos.1,pos.2,?_,?_,?_⟩
  case refine_2 =>
    intro v hv
    obtain ⟨z₁,z₂⟩ := signs.2 ze zo v ((mem v).mp hv)
    rw [rep v hv,z₁,z₂,add_zero,add_zero]
  case refine_3 =>
    intro null θ ht
    obtain ⟨x,hx⟩ := diag θ ht
    have zd : ∀ i, D i u = 0 := by
      apply squares_zero (fun i => D i u)
      have e := form u hu u hu
      simp only [null,Rat.cast_zero,ze,zo,mul_zero,Finset.sum_const_zero,add_zero,sub_zero] at e
      simpa only [pow_two] using e.symm
    exact (hx u ((mem u).mp hu)).trans (by simp [zd])
  case refine_4 =>
    intro v hv
    obtain ⟨z₁,z₂⟩ := signs.2 ze zo v ((mem v).mp hv)
    rw [z₁,z₂,sub_zero]
  rintro θ ⟨diff,a',b',ab,ne,test⟩
  by_cases parity : a'%2 = k%2
  · exact read_pair (p := period θ) (M := E)
      (ev θ ⟨a',b',ab,ne,by simp [parity],diff,test⟩) u ((mem u).mp hu) ze
  · exact read_pair (p := period θ) (M := O)
      (od θ ⟨a',b',ab,ne,by simp [parity],diff,test⟩) u ((mem u).mp hu) zo

end Signs

section NormalImages
variable {m n k s : ℕ}

/-- On a cycle in the source, a regular map and the chosen ambient
extension give exactly the same chain. -/
theorem push_agree {Z : Set (HSpace m)} {F G : C(HSpace m,HSpace n)}
    (eq : EqOn F G Z) {v : Chain (2*k) (HSpace m)} (iv : ChainIn Z v) :
    Finsupp.mapDomain (fun t : Simplex (2*k) (HSpace m) => F.comp t) v =
    Finsupp.mapDomain (fun t : Simplex (2*k) (HSpace m) => G.comp t) v := by
  apply Finsupp.mapDomain_congr
  intro t ht
  exact ContinuousMap.ext (fun a => eq (iv t (Finsupp.mem_support_iff.mp ht) a))

/-- The equality case controls every signed evaluation on the source.
In particular, if M vanishes on this whole image we may take u = 0
to conclude that P also vanishes on the image. -/
theorem image_test (polar : H3) {X : Set (HSpace n)} {Z : Set (HSpace m)}
    (hk : 1 ≤ k) (ks : k ≤ s) (hx : SmoothProj n (s+1) X)
    (hz : SmoothProj m s Z) (F : C(HSpace m,HSpace n)) (into : MapsTo F Z X)
    (reg : ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w))
    (S : Submodule ℚ (Chain (2*k) (HSpace m)))
    (mem : ∀ u, u ∈ S ↔ ChainIn Z u ∧ IsSmoothChain u ∧ IsCycle u) :
    let T (a b : ℕ) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      (∀ r : ℕ, ContDiff ℝ r ω) ∧
        ∀ (U : Set (HChartSpace (s+1))) (g : HChartSpace (s+1) → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let f := fun t => projPt (g t)
            let D := fderiv ℝ f u
            (∀ v : Fin (2*k+1) → HChartSpace (s+1),
              extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
            ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (s+1),
              ω (f u) (fun j => D (z • v j)) =
                (z^a * (star z)^b) * ω (f u) (fun j => D (v j))
    let block (even : Bool) (ω : AmbientForm (HSpace n) (2*k)) : Prop :=
      ∃ a b, a+b = 2*k ∧ a ≠ b ∧ (even = true ↔ a%2 = k%2) ∧ T a b ω
    let f := Finsupp.lmapDomain ℚ ℚ (fun t : Simplex (2*k) (HSpace m) => F.comp t)
    ∃ B : Chain (2*k) (HSpace m) →ₗ[ℚ] Chain (2*k) (HSpace m) →ₗ[ℚ] ℚ,
      FiniteDimensional ℚ B.range ∧ (∀ u v, B u v = B v u) ∧
      ∀ (M : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ) (P : Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ)
        (η : AmbientForm (HSpace n) (2*k)) (l h : ℕ)
        (α : Fin l → AmbientForm (HSpace n) (2*k)) (β : Fin h → AmbientForm (HSpace n) (2*k)),
      T k k η → (∀ i, block true (α i)) → (∀ i, block false (β i)) →
      (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v →
        (M v : ℝ) = (period η v).re + (∑ i, (period (α i) v).re) +
          (∑ i, (period (β i) v).re) ∧
        P v = (∑ i, (period (β i) v).re) - (∑ i, (period (α i) v).re)) →
      ∀ u ∈ S, (∀ v ∈ S, M (f v) = B u v) →
        P (f u) ≤ 0 ∧ (P (f u) = 0 →
          (∀ ω, OffDiagonalTest Z s k ω → period ω u = 0) ∧
          0 ≤ B u u ∧ (B u u = 0 → B u = 0) ∧ ∀ v ∈ S, P (f v) = 0) := by
  intro T block f
  obtain ⟨G,agree,cd,_,tangent⟩ :=
    GeometricExtension.regular_extension m n s Z X F hz hx into reg
  obtain ⟨B,fd,sym,sign⟩ := source_sign polar hk ks hz S mem
  refine ⟨B,fd,sym,?_⟩
  intro M P η l h α β hη hα hβ dec u hu normal
  let pull (θ : AmbientForm (HSpace n) (2*k)) : AmbientForm (HSpace m) (2*k) :=
    fun a => (θ (G a)).compContinuousLinearMap (fderiv ℝ G a)
  have decomposition (v) (hv : v ∈ S) :
      (M (f v) : ℝ) = (period (pull η) v).re +
        (∑ j, (period (pull (α j)) v).re) + (∑ j, (period (pull (β j)) v).re) ∧
      P (f v) = (∑ j, (period (pull (β j)) v).re) - (∑ j, (period (pull (α j)) v).re) := by
    obtain ⟨iv,sv,zv⟩ := (mem _).mp hv
    have e : f v = Finsupp.mapDomain (fun t : Simplex (2*k) (HSpace m) => G.comp t) v :=
      push_agree agree iv
    have q := dec (f v) (chainIn_mono into.image_subset (push_in F iv))
      (by rw [e]; exact smooth_push _ cd sv) (push_cycle _ zv)
    have per (θ : AmbientForm (HSpace n) (2*k)) :
        period θ (f v) = period (pull θ) v := by rw [e]; exact chain_pull _ cd θ v sv
    simpa only [per] using q
  have answer := sign u hu (pull η)
    (character_pull (a := k) (b := k) _ cd tangent η hη) l h
    (fun j => pull (α j)) (fun j => pull (β j))
    (fun j => by
      obtain ⟨a,b,e,ne,par,t⟩ := hα j
      exact ⟨a,b,e,ne,par,character_pull (a := a) (b := b) _ cd tangent (α j) t⟩)
    (fun j => by
      obtain ⟨a,b,e,ne,par,t⟩ := hβ j
      exact ⟨a,b,e,ne,par,character_pull (a := a) (b := b) _ cd tangent (β j) t⟩)
    (fun v hv => by rw [← normal v hv,(decomposition v hv).1])
  rw [(decomposition u hu).2]
  refine ⟨answer.1,fun zero => ?_⟩
  obtain ⟨pu,pos,rad,_,_,all⟩ := answer.2 zero
  exact ⟨pu,pos,rad,fun v hv => (decomposition v hv).2.trans (all v hv)⟩

end NormalImages
lemma period_linear {n m : ℕ} (ω : AmbientForm (HSpace n) m) (a : Chain m (HSpace n)) :
    Finsupp.linearCombination ℚ (simplexPeriod ω) a = period ω a := by
  rw [Finsupp.linearCombination_apply]
  simp only [period,Rat.smul_def]


open Submodule

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro lift split polar n d X hx k kd
  obtain ⟨s,rfl⟩ : ∃ s, d = s+1 := ⟨d-1,by omega⟩
  intro W m Y hy h into reg c hc supp
  obtain ⟨a,ia,za,b,ib,eb⟩ := supp
  obtain ⟨x,ix,sx,zx,t,it,et⟩ := lift n (s+1) X hx k kd m Y hy h into reg a ia za
  let f := Finsupp.lmapDomain ℚ ℚ (fun u : Simplex (2*k) (HSpace m) => h.comp u)
  obtain ⟨D,db⟩ := boundary_space n (2*k) X
  have first : c - f x ∈ D :=
    (db _).mpr ⟨b+t,chainIn_add ib it,by rw [map_add,eb,et,sub_add_sub_cancel]⟩
  obtain ⟨S,mem⟩ := smooth_space m (2*k) Y
  let H (u : Chain (2*k) (HSpace m)) := ∀ ω, OffDiagonalTest Y s k ω → period ω u = 0
  have start : x ∈ S := (mem _).mpr ⟨ix,sx,zx⟩
  suffices ∃ u ∈ S, c - f u ∈ D ∧ H u by
    obtain ⟨u,hu,e,hod⟩ := this
    refine ⟨u,⟨subset_span ((mem _).mp hu),(Submodule.mem_iInf _).mpr ?_⟩,(db _).mp e⟩
    intro ω
    exact LinearMap.mem_ker.mpr ((period_linear ω.val u).trans (hod _ ω.property))
  by_cases hk : k = 0
  · refine ⟨x,start,first,?_⟩
    rintro ω ⟨_,p,q,deg,off,_⟩
    omega
  have pos : 1 ≤ k := by omega
  have ks : k ≤ s := by omega
  obtain ⟨T,test⟩ := smooth_space n (2*k) X
  have ct : c ∈ T := (span_le.mpr (fun v hv => (test v).mpr hv)) hc.1
  obtain ⟨ic,sc,zc⟩ := (test c).mp ct
  have pc (ω) (ho : OffDiagonalTest X (s+1) k ω) : period ω c = 0 := by
    rw [← period_linear]
    exact LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hc.2) ⟨ω,ho⟩)
  obtain ⟨B,fd,sym,sign⟩ := image_test polar pos ks hx hy h into reg S mem
  refine orthogonal_lift S D f B fd sym H c ?_ x start first
  intro u hu e M kill normal
  obtain ⟨P,η,l,r,α,β,P0,hη,hα,hβ,dec⟩ := split n (s+1) k X pos
    (Nat.lt_succ_of_le ks) hx M (fun v hv => kill _ ((db _).mpr ⟨v,hv,rfl⟩))
  have pd (v) (hv : v ∈ D) : P v = 0 := by
    obtain ⟨w,hw,rfl⟩ := (db _).mp hv
    exact P0 w hw
  have zero : P (f u) = 0 := by
    rcases e with e|e
    · exact pd _ e
    have eq := pd _ e
    rw [map_sub,sub_eq_zero] at eq
    rw [← eq,(dec c ic sc zc).2]
    have odd (i) : (period (β i) c).re = 0 := by
      obtain ⟨a,b,e,ne,_,t⟩ := hβ i
      rw [pc _ ⟨t.1,a,b,e,ne,t.2⟩,Complex.zero_re]
    have even (i) : (period (α i) c).re = 0 := by
      obtain ⟨a,b,e,ne,_,t⟩ := hα i
      rw [pc _ ⟨t.1,a,b,e,ne,t.2⟩,Complex.zero_re]
    rw [Finset.sum_eq_zero (fun i _ => odd i),Finset.sum_eq_zero (fun i _ => even i),sub_zero]
  obtain ⟨hod,_,rad,_⟩ := (sign M P η l r α β hη hα hβ dec u hu normal).2 zero
  exact ⟨hod,rad⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
end
