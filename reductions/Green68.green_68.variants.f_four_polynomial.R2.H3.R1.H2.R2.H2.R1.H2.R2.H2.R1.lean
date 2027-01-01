import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R2
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.ModelTheory.Algebra.Field.Basic
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Credit @eetswa7, AI-assisted with OpenAI Dot agents. Uniform nonsingular-critical trace bound via dependent ultraproduct; complete finite/infinity square-twist cover removal. -/

/-! Inlined helper: BoundedPolynomialFamily -/
section

/-! Bounded-degree polynomials in a family of fields can be assembled
into a single polynomial over the dependent product of coefficient
rings. Coordinate evaluation and derivatives commute exactly.
Credit @eetswa7 with OpenAI Dot agents. -/
open MvPolynomial Finset
namespace TwistNewGreen68CriticalTrace
variable {ι:Type*} (M:ι→Type*) [∀ a,CommRing (M a)]

private noncomputable def boundedMonomials (d:ℕ):Finset (Fin 4→₀ℕ):=
  univ.image (fun v:Fin 4→Fin (d+1)=>Finsupp.equivFunOnFinite.symm (fun i=>(v i).val))

lemma support_subset_boundedMonomials {K:Type*} [CommRing K]
    (F:MvPolynomial (Fin 4) K) (d:ℕ) (h:F.totalDegree ≤ d):
    F.support⊆boundedMonomials d:=by
  classical
  intro m hm
  have hmdeg:m.degree ≤ d:=by change (m.sum fun _ e=>e) ≤ d;exact (le_totalDegree hm).trans h
  have hi(i:Fin 4):m i < d+1:=Nat.lt_succ_of_le ((Finsupp.le_degree i m).trans hmdeg)
  apply mem_image.mpr
  refine ⟨fun i=>⟨m i,hi i⟩,mem_univ _,?_⟩
  ext i
  rfl

private noncomputable def polynomialFamily (F:∀ a,MvPolynomial (Fin 4) (M a)) (d:ℕ):
    MvPolynomial (Fin 4) (∀ a,M a):=
  ∑ m∈boundedMonomials d,monomial m (fun a=>(F a).coeff m)

lemma map_polynomialFamily (F:∀ a,MvPolynomial (Fin 4) (M a)) (d:ℕ)
    (h:∀ a,(F a).totalDegree ≤ d) (a:ι):
    map (Pi.evalRingHom M a) (polynomialFamily M F d)=F a:=by
  classical
  rw [polynomialFamily,map_sum]
  simp only [map_monomial]
  have hs:support (F a)⊆boundedMonomials d:=support_subset_boundedMonomials _ _ (h a)
  have he:∑ m∈boundedMonomials d,monomial m ((F a).coeff m)=
      ∑ m∈(F a).support,monomial m ((F a).coeff m):=by
    symm
    apply sum_subset hs
    intro m hm hnot
    rw [notMem_support_iff.mp hnot,monomial_zero]
  rw [show (∑ m∈boundedMonomials d,monomial m ((Pi.evalRingHom M a) (fun a=>(F a).coeff m)))=
    ∑ m∈boundedMonomials d,monomial m ((F a).coeff m) by rfl,he,support_sum_monomial_coeff]

end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: FieldUltraproduct -/
section

/-! Dependent ultraproduct of fields, with exact ring projection from
the dependent product. Intended for characteristic-zero transfer
without encoding polynomial equations into first-order formulas.
Credit @eetswa7 with OpenAI Dot agents. -/
open Filter FirstOrder FirstOrder.Language FirstOrder.Ring
namespace TwistNewGreen68CriticalTrace
variable {ι:Type*} (M:ι→Type*) [∀ a,Field (M a)] (u:Ultrafilter ι)

local instance (a:ι):CompatibleRing (M a):=compatibleRingOfRing (M a)

private abbrev FieldProduct:Type _ := ((u:Filter ι).Product M)

private noncomputable instance : Theory.field.Model (FieldProduct M u) where
  realize_of_mem:=by
    intro φ hφ
    apply (Ultraproduct.sentence_realize (M:=M) (u:=u) φ).mpr
    exact Eventually.of_forall (fun i=>Theory.realize_sentence_of_mem Theory.field hφ)

private noncomputable instance : Field (FieldProduct M u):=
  FirstOrder.Field.fieldOfModelField _

private noncomputable def productProjection : (∀ a,M a)→+* FieldProduct M u where
  toFun:=fun x=>(x:(u:Filter ι).Product M)
  map_zero':=rfl
  map_one':=rfl
  map_add':=fun _ _=>rfl
  map_mul':=fun _ _=>rfl

lemma productProjection_eq_iff (x y:∀ a,M a):
    productProjection M u x=productProjection M u y↔∀ᶠ a in u,x a=y a :=
  Quotient.eq''

lemma productProjection_eq_zero_iff (x:∀ a,M a):
    productProjection M u x=0↔∀ᶠ a in u,x a=0:=by
  rw [←map_zero (productProjection M u),productProjection_eq_iff]
  rfl

theorem fieldProduct_charZero (hn:∀ n:ℕ,n≠0→∀ᶠ a in u,(n:M a)≠0):
    CharZero (FieldProduct M u):=by
  constructor
  intro a b hab
  rw [←map_natCast (productProjection M u),←map_natCast (productProjection M u),
    productProjection_eq_iff] at hab
  have he:∀ᶠ i in u,(a:M i)=(b:M i):=hab
  by_contra h
  have contra (m n:ℕ)(hLe:m ≤ n)(hNe:m≠n)(hEq:∀ᶠ i in u,(m:M i)=(n:M i)):False:=by
    have hne:n-m≠0:=by omega
    have hbad:=hn (n-m) hne
    have hf:∀ᶠ i in u,((n-m:ℕ):M i)=0:=hEq.mono fun i hi=>by
      rw [Nat.cast_sub hLe,hi,sub_self]
    have hh:∀ᶠ (i:ι) in (u:Filter ι),False:=(hbad.and hf).mono fun i hi=>hi.1 hi.2
    exact (Filter.NeBot.ne (show NeBot (u:Filter ι) from inferInstance)) (by simpa using hh)
  rcases Nat.le_total a b with hle|hle
  · exact contra a b hle h he
  · exact contra b a hle (Ne.symm h) (he.mono fun i hi=>hi.symm)
 
end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: FamilyPolynomialTransfer -/
section

/-! Degree-bounded polynomial evaluation and partial derivatives
transport exactly through dependent field ultraproducts.
Credit @eetswa7 with OpenAI Dot agents. -/
open Filter MvPolynomial
namespace TwistNewGreen68CriticalTrace
variable {ι:Type*} (M:ι→Type*) [∀ a,Field (M a)] (u:Ultrafilter ι)

private noncomputable def ultraproductPolynomial (F:∀ a,MvPolynomial (Fin 4) (M a)) (d:ℕ):
    MvPolynomial (Fin 4) (FieldProduct M u):=
  map (productProjection M u) (polynomialFamily M F d)

theorem ultraproductPolynomial_eval
    (F:∀ a,MvPolynomial (Fin 4) (M a)) (d:ℕ) (h:∀ a,(F a).totalDegree ≤ d)
    (x:Fin 4→∀ a,M a):
    eval (fun j=>productProjection M u (x j)) (ultraproductPolynomial M u F d)=
      productProjection M u (fun a=>eval (fun j=>x j a) (F a)):=by
  rw [ultraproductPolynomial,eval_map]
  change eval₂ (productProjection M u) ((productProjection M u) ∘ x) _=_
  rw [←eval₂_comp]
  congr 1
  funext a
  have hE:=eval₂_comp (Pi.evalRingHom M a) x (polynomialFamily M F d)
  rw [←eval_map,map_polynomialFamily M F d h a] at hE
  exact hE

theorem ultraproductPolynomial_pderiv_eval
    (F:∀ a,MvPolynomial (Fin 4) (M a)) (d:ℕ) (h:∀ a,(F a).totalDegree ≤ d)
    (x:Fin 4→∀ a,M a) (i:Fin 4):
    eval (fun j=>productProjection M u (x j)) (pderiv i (ultraproductPolynomial M u F d))=
      productProjection M u (fun a=>eval (fun j=>x j a) (pderiv i (F a))):=by
  rw [ultraproductPolynomial,pderiv_map,eval_map]
  change eval₂ (productProjection M u) ((productProjection M u) ∘ x) _=_
  rw [←eval₂_comp]
  congr 1
  funext a
  have hE:=eval₂_comp (Pi.evalRingHom M a) x (pderiv i (polynomialFamily M F d))
  rw [←eval_map,←pderiv_map,map_polynomialFamily M F d h a] at hE
  exact hE

end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: CriticalEquationsLift -/
section

/-! Exact algebraic lift of finite critical trace equations from K to
K[t], with x₀=t and auxiliary variable u for u·F₀=1.
Credit @eetswa7 with OpenAI Dot agents. -/
open MvPolynomial
namespace TwistNewGreen68CriticalTrace
variable {K E:Type*} [Field K] 

private noncomputable def criticalLift (F:MvPolynomial (Fin 4) K):MvPolynomial (Fin 4) (Polynomial K):=
  eval₂ (C.comp Polynomial.C) (fun j=>if j=0 then C Polynomial.X else X j) F

lemma criticalLift_eval [CommRing E] (g:Polynomial K→+*E) (v:Fin 4→E)
    (F:MvPolynomial (Fin 4) K):
    eval₂ g v (criticalLift F)=eval₂ (g.comp Polynomial.C)
      (fun j=>if j=0 then g Polynomial.X else v j) F:=by
  change ((eval₂Hom g v).comp (eval₂Hom (C.comp Polynomial.C)
    (fun j:Fin 4=>if j=0 then C Polynomial.X else X j))) F =
    (eval₂Hom (g.comp Polynomial.C) (fun j=>if j=0 then g Polynomial.X else v j)) F
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro a
    simp
  · intro j
    by_cases hj:j=0 <;> simp [hj]

lemma criticalLift_specialize (c:K) (v:Fin 4→K) (F:MvPolynomial (Fin 4) K):
    eval₂ (Polynomial.evalRingHom c) v (criticalLift F)=
      eval (fun j=>if j=0 then c else v j) F:=by
  rw [criticalLift_eval]
  have h:(Polynomial.evalRingHom c).comp Polynomial.C=RingHom.id K:=by ext a;simp
  rw [h]
  simp

/-- Variable 0 of the lift is reserved for the inverse derivative.
Other variables are the corresponding coordinates. -/
private noncomputable def criticalIdeal (F:MvPolynomial (Fin 4) K):Ideal (MvPolynomial (Fin 4) (Polynomial K)):=
  Ideal.span ({criticalLift F, X 0 * criticalLift (pderiv 0 F) - 1} ∪
    Set.range (fun j: {j:Fin 4 // j≠0}=>criticalLift (pderiv j.1 F)))

theorem criticalIdeal_specialization
    (F:MvPolynomial (Fin 4) K) (c:K) (x:Fin 4→K)
    (hx:x 0=c) (hz:eval x F=0) (hn:eval x (pderiv 0 F)≠0)
    (hg:∀ j:Fin 4,j≠0→eval x (pderiv j F)=0):
    ∃ v:Fin 4→K,∀ g∈criticalIdeal F,eval₂ (Polynomial.evalRingHom c) v g=0:=by
  classical
  let v:Fin 4→K:=fun j=>if j=0 then (eval x (pderiv 0 F))⁻¹ else x j
  have hv:(fun j=>if j=0 then c else v j)=x:=by
    funext j
    by_cases hj:j=0
    · simp [hj,hx]
    · simp [hj,v]
  refine ⟨v,?_⟩
  intro g hg'
  change (eval₂Hom (Polynomial.evalRingHom c) v) g=0
  have hs:criticalIdeal F ≤ RingHom.ker (eval₂Hom (Polynomial.evalRingHom c) v):=by
    apply Ideal.span_le.mpr
    intro G hG
    change G ∈ RingHom.ker (eval₂Hom (Polynomial.evalRingHom c) v)
    rw [RingHom.mem_ker]
    rcases hG with hG|hG
    · rcases hG with hG|hG
      · rw [hG]
        change eval₂ (Polynomial.evalRingHom c) v (criticalLift F)=0
        rw [criticalLift_specialize,hv,hz]
      · have hG':G=X 0 * criticalLift (pderiv 0 F)-1:=hG
        rw [hG']
        simp only [map_sub,map_mul,map_one,coe_eval₂Hom,eval₂_X]
        change v 0*eval₂ (Polynomial.evalRingHom c) v (criticalLift (pderiv 0 F))-1=0
        rw [criticalLift_specialize,hv]
        simp [v,hn]
    · obtain ⟨j,rfl⟩:=hG
      change eval₂ (Polynomial.evalRingHom c) v (criticalLift (pderiv j.1 F))=0
      rw [criticalLift_specialize,hv]
      exact hg _ j.2
  exact hs hg'

end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: InfiniteSpecializationLocalization -/
section

/-! A polynomial system over K[t] with infinitely many specialized
solutions cannot become the unit ideal over K(t). No degree estimate,
algebraic closure or geometric irreducibility needed.
Credit @eetswa7 with OpenAI Dot agents. -/
open MvPolynomial
namespace TwistNewGreen68CriticalTrace
variable {K σ:Type*} [Field K]

theorem localization_proper_of_infinite_specializations
    (J:Ideal (MvPolynomial σ (Polynomial K)))
    (h: Set.Infinite {c:K | ∃ v:σ→K,∀ g∈J,
      eval₂ (Polynomial.evalRingHom c) v g=0}):
    J.map (MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)))≠⊤:=by
  classical
  letI := MvPolynomial.algebraMvPolynomial (σ:=σ) (R:=Polynomial K) (S:=RatFunc K)
  let M:= (nonZeroDivisors (Polynomial K)).map (C (σ:=σ))
  haveI : IsLocalization M (MvPolynomial σ (RatFunc K)):=
    MvPolynomial.isLocalization _ _
  change J.map (algebraMap (MvPolynomial σ (Polynomial K)) (MvPolynomial σ (RatFunc K)))≠⊤
  apply (IsLocalization.map_algebraMap_ne_top_iff_disjoint M (MvPolynomial σ (RatFunc K)) J).2
  refine Set.disjoint_left.mpr ?_
  intro p hp hpJ
  obtain ⟨D,hD,hpD⟩:=Submonoid.mem_map.mp hp
  have hDne:D≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hD
  have hsub:{c:K | ∃ v:σ→K,∀ g∈J,eval₂ (Polynomial.evalRingHom c) v g=0}
      ⊆ (↑D.roots.toFinset:Set K):=by
    intro c hc
    obtain ⟨v,hv⟩:=hc
    have hC:C D∈J:=hpD ▸ hpJ
    have he:=hv (C D) hC
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hDne).mpr
    simpa using he
  exact h ((D.roots.toFinset).finite_toSet.subset hsub)

end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: RationalFunctionDerivation -/
section

/-! Rational-function formal derivative via the quotient rule.
Needed for the characteristic-zero finite-critical-values argument.
Credit @eetswa7 with OpenAI Dot agents. -/
open Polynomial
namespace TwistNewGreen68CriticalTrace
variable {K:Type*} [Field K]

private noncomputable def quotRule (p q:Polynomial K):RatFunc K :=
  ((algebraMap (Polynomial K) (RatFunc K)) p.derivative * (algebraMap (Polynomial K) (RatFunc K)) q-(algebraMap (Polynomial K) (RatFunc K)) p*(algebraMap (Polynomial K) (RatFunc K)) q.derivative)/((algebraMap (Polynomial K) (RatFunc K)) q)^2

lemma quotRule_eq (p q r s:Polynomial K) (hq:q≠0) (hs:s≠0)
    (he:(algebraMap (Polynomial K) (RatFunc K)) p/(algebraMap (Polynomial K) (RatFunc K)) q=(algebraMap (Polynomial K) (RatFunc K)) r/(algebraMap (Polynomial K) (RatFunc K)) s):
    quotRule p q=quotRule r s:=by
  have hq':(algebraMap (Polynomial K) (RatFunc K)) q≠0:=RatFunc.algebraMap_ne_zero hq
  have hs':(algebraMap (Polynomial K) (RatFunc K)) s≠0:=RatFunc.algebraMap_ne_zero hs
  have h:((algebraMap (Polynomial K) (RatFunc K)) p)*((algebraMap (Polynomial K) (RatFunc K)) s)=((algebraMap (Polynomial K) (RatFunc K)) r)*((algebraMap (Polynomial K) (RatFunc K)) q):=(div_eq_div_iff hq' hs').mp he
  have hpoly:p*s=r*q:=(RatFunc.algebraMap_injective K) (by simpa only [map_mul] using h)
  have hd:=congrArg Polynomial.derivative hpoly
  rw [Polynomial.derivative_mul,Polynomial.derivative_mul] at hd
  have hd':(algebraMap (Polynomial K) (RatFunc K)) p.derivative*(algebraMap (Polynomial K) (RatFunc K)) s+(algebraMap (Polynomial K) (RatFunc K)) p*(algebraMap (Polynomial K) (RatFunc K)) s.derivative=(algebraMap (Polynomial K) (RatFunc K)) r.derivative*(algebraMap (Polynomial K) (RatFunc K)) q+(algebraMap (Polynomial K) (RatFunc K)) r*(algebraMap (Polynomial K) (RatFunc K)) q.derivative:=by
    simpa only [map_add,map_mul] using congrArg (algebraMap (Polynomial K) (RatFunc K)) hd
  unfold quotRule
  field_simp [hq',hs']
  linear_combination ((algebraMap (Polynomial K) (RatFunc K)) q*(algebraMap (Polynomial K) (RatFunc K)) s)*hd'-((algebraMap (Polynomial K) (RatFunc K)) q.derivative*(algebraMap (Polynomial K) (RatFunc K)) s+(algebraMap (Polynomial K) (RatFunc K)) s.derivative*(algebraMap (Polynomial K) (RatFunc K)) q)*h

private noncomputable def ratDeriv (x:RatFunc K):RatFunc K :=
  quotRule x.num x.denom

lemma ratDeriv_div (p q:Polynomial K) (hq:q≠0):
    ratDeriv ((algebraMap (Polynomial K) (RatFunc K)) p/(algebraMap (Polynomial K) (RatFunc K)) q)=quotRule p q:=by
  unfold ratDeriv
  apply quotRule_eq _ _ _ _ (RatFunc.denom_ne_zero _) hq
  exact RatFunc.num_div_denom _

lemma ratDeriv_add (x y:RatFunc K):ratDeriv (x+y)=ratDeriv x+ratDeriv y:=by
  have hx:x.denom≠0:=RatFunc.denom_ne_zero _
  have hy:y.denom≠0:=RatFunc.denom_ne_zero _
  have hx':(algebraMap (Polynomial K) (RatFunc K)) x.denom≠0:=RatFunc.algebraMap_ne_zero hx
  have hy':(algebraMap (Polynomial K) (RatFunc K)) y.denom≠0:=RatFunc.algebraMap_ne_zero hy
  have he:x+y=(algebraMap (Polynomial K) (RatFunc K)) (x.num*y.denom+y.num*x.denom)/(algebraMap (Polynomial K) (RatFunc K)) (x.denom*y.denom):=by
    conv_lhs=>rw [←RatFunc.num_div_denom x,←RatFunc.num_div_denom y]
    simp only [map_add,map_mul]
    field_simp [hx',hy']
  rw [he,ratDeriv_div _ _ (mul_ne_zero hx hy)]
  unfold ratDeriv quotRule
  simp only [Polynomial.derivative_add,Polynomial.derivative_mul,map_add,map_mul]
  field_simp [hx',hy']
  <;> ring

lemma ratDeriv_mul (x y:RatFunc K):ratDeriv (x*y)=x*ratDeriv y+y*ratDeriv x:=by
  have hx:x.denom≠0:=RatFunc.denom_ne_zero _
  have hy:y.denom≠0:=RatFunc.denom_ne_zero _
  have hx':(algebraMap (Polynomial K) (RatFunc K)) x.denom≠0:=RatFunc.algebraMap_ne_zero hx
  have hy':(algebraMap (Polynomial K) (RatFunc K)) y.denom≠0:=RatFunc.algebraMap_ne_zero hy
  have he:x*y=(algebraMap (Polynomial K) (RatFunc K)) (x.num*y.num)/(algebraMap (Polynomial K) (RatFunc K)) (x.denom*y.denom):=by
    conv_lhs=>rw [←RatFunc.num_div_denom x,←RatFunc.num_div_denom y]
    simp only [map_mul]
    field_simp [hx',hy']
  rw [he,ratDeriv_div _ _ (mul_ne_zero hx hy)]
  unfold ratDeriv quotRule
  conv_rhs =>
    lhs
    lhs
    rw [←RatFunc.num_div_denom x]
  conv_rhs =>
    rhs
    lhs
    rw [←RatFunc.num_div_denom y]
  simp only [Polynomial.derivative_mul,map_mul,map_add]
  field_simp [hx',hy']
  <;> ring

lemma ratDeriv_poly (p:Polynomial K):ratDeriv ((algebraMap (Polynomial K) (RatFunc K)) p)=(algebraMap (Polynomial K) (RatFunc K)) p.derivative:=by
  have he:(algebraMap (Polynomial K) (RatFunc K)) p=(algebraMap (Polynomial K) (RatFunc K)) p/(algebraMap (Polynomial K) (RatFunc K)) (1:Polynomial K):=by simp
  rw [he,ratDeriv_div _ _ one_ne_zero]
  simp [quotRule]

lemma ratDeriv_const (a:K):ratDeriv (algebraMap K (RatFunc K) a)=0:=by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),Polynomial.algebraMap_apply,ratDeriv_poly]
  simp

private noncomputable def rationalDerivation : Derivation K (RatFunc K) (RatFunc K) :=
  Derivation.mk'
    {toFun:=ratDeriv
     map_add':=ratDeriv_add
     map_smul':=by
       intro a x
       rw [Algebra.smul_def,ratDeriv_mul,ratDeriv_const,mul_zero,add_zero]
       simp [Algebra.smul_def]}
    (by intro x y;simpa [smul_eq_mul] using ratDeriv_mul x y)

lemma rationalDerivation_X:rationalDerivation (K:=K) (RatFunc.X)=1:=by
  change ratDeriv RatFunc.X=1
  rw [show (RatFunc.X:RatFunc K)=(algebraMap (Polynomial K) (RatFunc K)) (Polynomial.X:Polynomial K) by rfl,ratDeriv_poly]
  simp

end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: CriticalTraceDerivation -/
section

/-! Uniform algebraic obstruction for finite critical values of a
smooth trace projection. Over any field extension, every K-derivation
annihilates the trace coordinate at a non-singular critical point.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68CriticalTrace
variable {K E ι:Type*} [Field K] [Field E] [Algebra K E]
variable [Fintype ι] [DecidableEq ι]

theorem derivation_eval₂_chain
    (D:Derivation K E E) (F:MvPolynomial ι K) (x:ι→E):
    D (eval₂ (algebraMap K E) x F)=
      ∑ i:ι,D (x i)*eval₂ (algebraMap K E) x (pderiv i F):=by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    simp only [eval₂_add,map_add,hf,hg,mul_add,sum_add_distrib]
  | mul_X f k hf =>
    simp only [eval₂_mul,eval₂_X,D.leibniz,smul_eq_mul,hf,pderiv_mul,
      map_add,mul_add,sum_add_distrib,eval₂_add,eval₂_mul,eval₂_X]
    have he:∑ i:ι,x k*(D (x i)*eval₂ (algebraMap K E) x (pderiv i f))=
        ∑ i:ι,D (x i)*(eval₂ (algebraMap K E) x (pderiv i f)*x k):=by
      apply sum_congr rfl
      intro i hi
      ring
    have hXsum:∑ i:ι,D (x i)*(eval₂ (algebraMap K E) x f*eval₂ (algebraMap K E) x (pderiv i (X k)))=
        eval₂ (algebraMap K E) x f*D (x k):=by
      rw [Finset.sum_eq_single k]
      · simp <;> ring
      · intro i hi hik
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hik)]
      · simp
    rw [hXsum,mul_sum,he]
    ring

theorem critical_trace_annihilated
    (F:MvPolynomial ι K) (x:ι→E) (i₀:ι)
    (hz:eval₂ (algebraMap K E) x F=0)
    (hn:eval₂ (algebraMap K E) x (pderiv i₀ F)≠0)
    (hg:∀ i,i≠i₀→eval₂ (algebraMap K E) x (pderiv i F)=0)
    (D:Derivation K E E):
    D (x i₀)=0:=by
  have h:=derivation_eval₂_chain D F x
  rw [hz,map_zero,Finset.sum_eq_single i₀] at h
  · exact (mul_eq_zero.mp h.symm).resolve_right hn
  · intro i _ hi
    rw [hg i hi,mul_zero]
  · simp

end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: CriticalTraceGenericExclusion -/
section

/-! In characteristic zero a nonsingular critical trace cannot be a
transcendental indeterminate over the ground field, in any finite
extension of the rational function field. Credit @eetswa7 with
OpenAI Dot agents. -/
open MvPolynomial
namespace TwistNewGreen68CriticalTrace
variable {K E ι:Type*} [Field K] [CharZero K] [Field E]
variable [Algebra K E] [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
variable [FiniteDimensional (RatFunc K) E] [Fintype ι] [DecidableEq ι]

theorem no_generic_critical_trace
    (F:MvPolynomial ι K) (x:ι→E) (i₀:ι)
    (hx:x i₀=algebraMap (RatFunc K) E RatFunc.X)
    (hz:eval₂ (algebraMap K E) x F=0)
    (hn:eval₂ (algebraMap K E) x (pderiv i₀ F)≠0)
    (hg:∀ i,i≠i₀→eval₂ (algebraMap K E) x (pderiv i F)=0):
    False:=by
  letI : Algebra ℤ (RatFunc K) := Ring.toIntAlgebra _
  letI : Algebra ℤ E := Ring.toIntAlgebra _
  letI : Differential (RatFunc K) :=
    ⟨Derivation.mk' (rationalDerivation (K:=K)).toLinearMap.toAddMonoidHom.toIntLinearMap
      (fun a b => (rationalDerivation (K:=K)).leibniz a b)⟩
  letI : Differential E := Differential.differentialFiniteDimensional (RatFunc K) E
  letI : DifferentialAlgebra (RatFunc K) E :=
    Differential.differentialAlgebraFiniteDimensional
  let D:Derivation ℤ E E:=Differential.deriv
  have hconst(a:K):D (algebraMap K E a)=0:=by
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) E]
    change Differential.deriv (algebraMap (RatFunc K) E (algebraMap K (RatFunc K) a))=0
    rw [deriv_algebraMap]
    change algebraMap (RatFunc K) E (rationalDerivation (algebraMap K (RatFunc K) a))=0
    change algebraMap (RatFunc K) E (ratDeriv (algebraMap K (RatFunc K) a))=0
    rw [ratDeriv_const,map_zero]
  let DK:Derivation K E E:=Derivation.mk'
    { toFun:=D
      map_add':=map_add D
      map_smul':=by
        intro a y
        simp [Algebra.smul_def,D.leibniz,hconst] }
    (by intro a b;exact D.leibniz a b)
  have h:=critical_trace_annihilated F x i₀ hz hn hg DK
  change D (x i₀)=0 at h
  rw [hx] at h
  change Differential.deriv (algebraMap (RatFunc K) E RatFunc.X)=0 at h
  rw [deriv_algebraMap] at h
  change algebraMap (RatFunc K) E (rationalDerivation RatFunc.X)=0 at h
  rw [rationalDerivation_X,map_one] at h
  exact one_ne_zero h

end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: CriticalTraceCharZero -/
section

/-! All critical trace values of any fixed polynomial over a
characteristic-zero field form a finite set. The nonsingular critical
locus is encoded by adjoining an inverse to the trace derivative.
Credit @eetswa7 with OpenAI Dot agents. -/
open MvPolynomial
namespace TwistNewGreen68CriticalTrace
variable {K:Type*} [Field K] [CharZero K]

private def criticalTraceSet (F:MvPolynomial (Fin 4) K):Set K :=
  {c | ∃ x:Fin 4→K,x 0=c ∧ eval x F=0 ∧ eval x (pderiv 0 F)≠0 ∧
    ∀ j:Fin 4,j≠0→eval x (pderiv j F)=0}

/-- Zariski lemma + localization + differential generic exclusion:
there cannot be infinitely many nonsingular critical trace labels.
No degree limit is needed in characteristic zero. -/
theorem finite_critical_trace_charZero (F:MvPolynomial (Fin 4) K):
    (criticalTraceSet F).Finite:=by
  classical
  by_contra h
  have hspec:Set.Infinite {c:K | ∃ v:Fin 4→K,∀ g∈criticalIdeal F,
      eval₂ (Polynomial.evalRingHom c) v g=0}:=by
    apply Set.Infinite.mono ?_ h
    intro c hc
    obtain ⟨x,hx,hz,hn,hg⟩:=hc
    exact criticalIdeal_specialization F c x hx hz hn hg
  let R:=RatFunc K
  let S:=MvPolynomial (Fin 4) R
  let J:= (criticalIdeal F).map (MvPolynomial.map (algebraMap (Polynomial K) R))
  have hJ:J≠⊤:=localization_proper_of_infinite_specializations (criticalIdeal F) hspec
  obtain ⟨M,hM,hJM⟩:=Ideal.exists_le_maximal J hJ
  let E:=S⧸M
  letI : M.IsMaximal := hM
  letI : Field E := Ideal.Quotient.field M
  have hInt:Algebra.IsIntegral R E:=by
    rw [←algebraMap_isIntegral_iff]
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing (Ideal.Quotient.mk M)
      Ideal.Quotient.mk_surjective
  letI : Algebra.IsIntegral R E := hInt
  letI : FiniteDimensional R E := (Algebra.finite_iff_isIntegral_and_finiteType).mpr
    ⟨inferInstance,inferInstance⟩
  let v:Fin 4→E := fun j=>Ideal.Quotient.mk M (X j)
  have hEval : eval₂Hom (algebraMap R E) v=Ideal.Quotient.mk M:=by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [eval₂Hom_C]
      rfl
    · intro j
      simp [v]
  have hZero(g:MvPolynomial (Fin 4) (Polynomial K))(hg:g∈criticalIdeal F):
      eval₂ (algebraMap R E) v (map (algebraMap (Polynomial K) R) g)=0:=by
    change (eval₂Hom (algebraMap R E) v) (map (algebraMap (Polynomial K) R) g)=0
    rw [hEval]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJM (Ideal.mem_map_of_mem _ hg))
  let x:Fin 4→E:=fun j=>if j=0 then algebraMap R E RatFunc.X else v j
  have hx:x 0=algebraMap R E RatFunc.X:=by simp [x]
  have hLift(G:MvPolynomial (Fin 4) K):
    eval₂ (algebraMap R E) v (map (algebraMap (Polynomial K) R) (criticalLift G))=
      eval₂ (algebraMap K E) x G:=by
    rw [eval₂_map,criticalLift_eval]
    have hcoeff:((algebraMap R E).comp (algebraMap (Polynomial K) R)).comp Polynomial.C=
        algebraMap K E:=by
      ext a
      simp only [RingHom.comp_apply,RatFunc.algebraMap_C]
      rfl
    rw [hcoeff]
    congr 1
  have hz:eval₂ (algebraMap K E) x F=0:=by
    rw [←hLift]
    apply hZero
    apply Ideal.subset_span
    exact Or.inl (Or.inl rfl)
  have hn:eval₂ (algebraMap K E) x (pderiv 0 F)≠0:=by
    intro h'
    have hInv:=hZero (X 0*criticalLift (pderiv 0 F)-1)
      (Ideal.subset_span (Or.inl (Or.inr rfl)))
    simp only [map_sub,map_mul,map_one,map_X,eval₂_sub,eval₂_mul,eval₂_X,eval₂_one] at hInv
    change v 0 * eval₂ (algebraMap R E) v (map (algebraMap (Polynomial K) R)
      (criticalLift (pderiv 0 F)))-1=0 at hInv
    rw [hLift,h',mul_zero,zero_sub,neg_eq_zero] at hInv
    exact one_ne_zero hInv
  have hg(j:Fin 4)(hj:j≠0):eval₂ (algebraMap K E) x (pderiv j F)=0:=by
    rw [←hLift]
    apply hZero
    apply Ideal.subset_span
    exact Or.inr ⟨⟨j,hj⟩,rfl⟩
  exact no_generic_critical_trace F x 0 hx hz hn hg

end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: CriticalFamilyTransfer -/
section

/-! Infinite critical traces survive the nonprincipal ultraproduct
of an unbounded family of bounded-degree critical-point examples.
Characteristic-zero finiteness then excludes such a family.
Credit @eetswa7 with OpenAI Dot agents. -/
open MvPolynomial Filter
namespace TwistNewGreen68CriticalTrace
variable (M:ℕ→Type*) [∀ n,Field (M n)]

theorem no_unbounded_critical_family
    (F:∀ n,MvPolynomial (Fin 4) (M n)) (d:ℕ) (hdeg:∀ n,(F n).totalDegree ≤ d)
    (hchar:∀ m:ℕ,m≠0→∀ᶠ n in (hyperfilter ℕ),(m:M n)≠0)
    (pts:∀ n,Fin (n+1)→Fin 4→M n)
    (hzero:∀ n i,eval (pts n i) (F n)=0)
    (htrace:∀ n i,eval (pts n i) (pderiv 0 (F n))≠0)
    (hgrad:∀ n i j,j≠0→eval (pts n i) (pderiv j (F n))=0)
    (hinj:∀ n,Function.Injective (fun i=>pts n i 0)):
    False:=by
  classical
  let u:=hyperfilter ℕ
  let U:=FieldProduct M u
  letI : CharZero U := fieldProduct_charZero M u hchar
  let P:=productProjection M u
  let G:=ultraproductPolynomial M u F d
  let seq:=fun i:ℕ=>fun j:Fin 4=>fun n:ℕ=>if h:i < n+1 then pts n ⟨i,h⟩ j else 0
  let x:=fun i:ℕ=>fun j:Fin 4=>P (seq i j)
  let c:=fun i:ℕ=>x i 0
  have hlarge(i:ℕ):∀ᶠ n in u,i ≤ n:=
    (eventually_ge_atTop i).filter_mono Nat.hyperfilter_le_atTop
  have hcinj:Function.Injective c:=by
    intro i j he
    by_contra hne
    have he':∀ᶠ n in u,seq i 0 n=seq j 0 n:=(productProjection_eq_iff M u _ _).mp he
    have hf:∀ᶠ (n:ℕ) in (u:Filter ℕ),False:=((hlarge i).and ((hlarge j).and he')).mono
      fun n hn=>by
        have hi:i < n+1:=by omega
        have hj:j < n+1:=by omega
        have heq:pts n ⟨i,hi⟩ 0=pts n ⟨j,hj⟩ 0:=by simpa [seq,hi,hj,hn.1,hn.2.1] using hn.2.2
        exact hne (congrArg Fin.val (hinj n heq))
    exact (Filter.NeBot.ne (show NeBot (u:Filter ℕ) from inferInstance)) (by simpa using hf)
  have hsub:Set.range c⊆criticalTraceSet G:=by
    rintro _ ⟨i,rfl⟩
    refine ⟨x i,rfl,?_,?_,?_⟩
    · change eval (fun j=>P (seq i j)) G=0
      rw [ultraproductPolynomial_eval M u F d hdeg]
      apply (productProjection_eq_zero_iff M u _).mpr
      exact (hlarge i).mono fun n hn=>by
        have hi:i < n+1:=by omega
        simpa [seq,hi,hn] using hzero n ⟨i,hi⟩
    · change eval (fun j=>P (seq i j)) (pderiv 0 G)≠0
      rw [ultraproductPolynomial_pderiv_eval M u F d hdeg]
      intro he
      have he':∀ᶠ n in u,eval (fun j=>seq i j n) (pderiv 0 (F n))=0:=
        (productProjection_eq_zero_iff M u _).mp he
      have hh:∀ᶠ (n:ℕ) in (u:Filter ℕ),False:=((hlarge i).and he').mono fun n hn=>by
        have hi:i < n+1:=by omega
        exact htrace n ⟨i,hi⟩ (by simpa [seq,hi,hn.1] using hn.2)
      exact (Filter.NeBot.ne (show NeBot (u:Filter ℕ) from inferInstance)) (by simpa using hh)
    · intro j hj
      change eval (fun k=>P (seq i k)) (pderiv j G)=0
      rw [ultraproductPolynomial_pderiv_eval M u F d hdeg]
      apply (productProjection_eq_zero_iff M u _).mpr
      exact (hlarge i).mono fun n hn=>by
        have hi:i < n+1:=by omega
        simpa [seq,hi,hn] using hgrad n ⟨i,hi⟩ j hj
  have hInf:Set.Infinite (Set.range c):=Set.infinite_range_of_injective hcinj
  exact hInf ((finite_critical_trace_charZero G).subset hsub)

end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: UniformPrimeCriticalValues -/
section

/-! Compactness via the dependent ultraproduct: for every fixed
degree there is a uniform finite bound on the number of nonsingular
critical trace values of all polynomials over ALL prime fields.
No geometric smoothness over algebraic closure is required.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset Filter MvPolynomial
namespace TwistNewGreen68CriticalTrace

private noncomputable def criticalTraceFinset {K:Type*} [Field K] [Fintype K]
    (F:MvPolynomial (Fin 4) K):Finset K:=by
  classical
  exact univ.filter (fun c=>c∈criticalTraceSet F)

lemma mem_criticalTraceFinset {K:Type*} [Field K] [Fintype K]
    (F:MvPolynomial (Fin 4) K) (c:K):
    c∈criticalTraceFinset F↔c∈criticalTraceSet F:=by
  classical
  simp [criticalTraceFinset]

theorem uniform_prime_critical_value_bound (d:ℕ):
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime] (F:MvPolynomial (Fin 4) (ZMod p)),
      F.totalDegree ≤ d→(criticalTraceFinset F).card ≤ C:=by
  classical
  by_contra! h
  choose p hp F hdeg hcard using h
  let M:=fun n:ℕ=>ZMod (p n)
  letI (n:ℕ):Fact (p n).Prime:=hp n
  letI : ∀ n,Field (M n):=fun n=>inferInstanceAs (Field (ZMod (p n)))
  let A:=fun n=>criticalTraceFinset (F n)
  have hcardA(n:ℕ):n < (A n).card:=hcard n
  have hpgt(n:ℕ):n < p n:=by
    apply (hcardA n).trans_le
    simpa [ZMod.card] using card_le_univ (A n)
  have hchar(m:ℕ)(hm:m≠0):∀ᶠ n in (hyperfilter ℕ),(m:M n)≠0:=by
    have hlarge:∀ᶠ n in (hyperfilter ℕ),m ≤ n:=
      (eventually_ge_atTop m).filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [hlarge] with n hn
    intro hz
    have hdvd:p n∣m:=(ZMod.natCast_eq_zero_iff m (p n)).mp hz
    exact (not_le_of_gt (hn.trans_lt (hpgt n))) (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd)
  have he(n:ℕ):∃ e:Fin (n+1)↪M n,Set.range e⊆A n:=by
    apply Function.Embedding.exists_of_card_le_finset
    simpa using Nat.succ_le_iff.mpr (hcardA n)
  choose e he' using he
  have hmem(n:ℕ)(i:Fin (n+1)):(e n i)∈criticalTraceSet (F n):=
    (mem_criticalTraceFinset (F n) (e n i)).mp (he' n ⟨i,rfl⟩)
  choose pts hpts hzero htrace hgrad using hmem
  have hinj(n:ℕ):Function.Injective (fun i=>pts n i 0):=by
    intro i j hij
    exact (e n).injective (by rw [←hpts n i,←hpts n j];exact hij)
  exact no_unbounded_critical_family M F d hdeg hchar pts hzero htrace hgrad hinj

end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: FiniteCriticalTraceTrim -/
section

/-! Uniform quadratic trim of all occupied affine-singular trace
sections in a cap on a rationally nonsingular cubic.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68CriticalTrace

private def TraceCap (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p)):Prop:=
  ∀ S⊆A,S.card=3→¬Collinear (ZMod p) (S:Set (Fin 4→ZMod p))

theorem critical_trim_slice_card (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p))
    (hcap:TraceCap p A) (c:ZMod p):(A.filter fun x=>x 0=c).card ≤ 2*p^2:=by
  classical
  let B:=A.filter fun x=>x 0=c
  let f:=fun x:Fin 4→ZMod p=>(x 1,x 2)
  have hf(k:ZMod p×ZMod p):(B.filter fun x=>f x=k).card ≤ 2:=by
    let V:=B.filter fun x=>f x=k
    by_contra! h
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩:=two_lt_card.mp h
    let S:Finset (Fin 4→ZMod p):={x,y,z}
    have hsub:S⊆A:=by
      intro w hw
      have h':w=x∨w=y∨w=z:=by simpa [S] using hw
      rcases h' with rfl|rfl|rfl
      · exact filter_subset _ _ (filter_subset _ _ hx)
      · exact filter_subset _ _ (filter_subset _ _ hy)
      · exact filter_subset _ _ (filter_subset _ _ hz)
    have hSc:S.card=3:=by simp [S,hxy,hxz,hyz]
    apply hcap S hsub hSc
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨![c,k.1,k.2,0],![0,0,0,1],?_⟩
    intro w hw
    have h':w=x∨w=y∨w=z:=by simpa [S] using hw
    have hV:w∈V:=by rcases h' with rfl|rfl|rfl <;> assumption
    obtain ⟨hwB,hwf⟩:=mem_filter.mp hV
    have hw0: w 0=c:=(mem_filter.mp hwB).2
    have hw1:w 1=k.1:=congrArg Prod.fst hwf
    have hw2:w 2=k.2:=congrArg Prod.snd hwf
    refine ⟨w 3,?_⟩
    funext i;fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hw0,hw1,hw2]
  change B.card ≤ _
  calc
    _=∑ k:ZMod p×ZMod p,(B.filter fun x=>f x=k).card:=
      card_eq_sum_card_fiberwise (s:=B) (f:=f) (t:=univ) (fun x hx=>mem_univ _)
    _ ≤ ∑ _k:ZMod p×ZMod p,2:=sum_le_sum fun k _=>hf k
    _=2*p^2:=by simp [ZMod.card,Fintype.card_prod,pow_two,mul_assoc,mul_comm,mul_left_comm]


theorem uniform_finite_critical_trace_trim :
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime],
    ∀ (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
    ∀ (A:Finset (Fin 4→ZMod p)),TraceCap p A→
    ∃ B:Finset (Fin 4→ZMod p),B⊆A ∧ TraceCap p B ∧ A.card ≤ B.card+C*p^2 ∧
       ∀ a∈B,a 0∉criticalTraceSet F:=by
  classical
  obtain ⟨C,hC⟩:=uniform_prime_critical_value_bound 3
  refine ⟨2*C,?_⟩
  intro p _ F hF A hcap
  let V:=criticalTraceFinset F
  let B:=A.filter fun a=>a 0∉V
  let D:=A.filter fun a=>a 0∈V
  have hD:D.card ≤ 2*C*p^2:=by
    have hh:∀ a∈D,a 0∈V:=fun a ha=>(mem_filter.mp ha).2
    rw [show D.card=∑ c∈V,(D.filter fun a=>a 0=c).card from
      card_eq_sum_card_fiberwise (s:=D) (f:=fun a:Fin 4→ZMod p=>a 0) (t:=V) hh]
    calc
      _ ≤ ∑ c∈V,2*p^2:=by
        apply sum_le_sum
        intro c hc
        apply (card_le_card ?_).trans (critical_trim_slice_card p A hcap c)
        intro a ha
        obtain ⟨haD,ha0⟩:=mem_filter.mp ha
        exact mem_filter.mpr ⟨(mem_filter.mp haD).1,ha0⟩
      _=V.card*(2*p^2):=by simp
      _ ≤ 2*C*p^2:=by
        have hh:=Nat.mul_le_mul_right (2*p^2) (hC p F hF)
        simpa [V,mul_comm,mul_left_comm,mul_assoc] using hh
  have hBA:B⊆A:=filter_subset _ _
  refine ⟨B,hBA,?_ ,?_ ,?_⟩
  · intro S hS hc
    exact hcap S (hS.trans hBA) hc
  · have he:A.card=B.card+D.card:=by
      simpa [B,D,Nat.add_comm] using (card_filter_add_card_filter_not (s:=A) (fun a=>a 0∈V)).symm
    omega
  · intro a ha
    exact fun h=>(mem_filter.mp ha).2 ((mem_criticalTraceFinset F (a 0)).mpr h)

end TwistNewGreen68CriticalTrace
end

/-! Inlined helper: Green68AlignedConicAnchor -/
section

/-! A cubic meeting more than six points of a rational conic through a
common anchor must vanish at the anchor. This is an actual polynomial
restriction, independent of cap density assumptions.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset Polynomial
namespace TwistNewGreen68AlignedConicAnchor
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι]

private noncomputable def den (c:K):Polynomial K:=1+C c*X^2
private noncomputable def num (x u v:ι→K) (c:K) (i:ι):Polynomial K:=
  C (x i)*den c+C (u i)*X+C (v i)*X^2
private def curve (x u v:ι→K) (c z:K):ι→K:=
  fun i=>x i+(u i*z+v i*z^2)/(1+c*z^2)

private noncomputable def cleared (F:MvPolynomial ι K) (x u v:ι→K) (c:K):Polynomial K:=
  ∑ m∈F.support, C (F.coeff m)*
    (∏ i:ι,(num x u v c i)^m i)*(den c)^(3-∑ i:ι,m i)

lemma den_degree (c:K):(den c).natDegree ≤ 2:=by
  unfold den
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le ..).trans (by simp)

lemma num_degree (x u v:ι→K) (c:K) (i:ι):
    (num x u v c i).natDegree ≤ 2:=by
  unfold num
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le ..).trans (den_degree c)
    · exact (natDegree_C_mul_le ..).trans (by simp)
  · exact (natDegree_C_mul_le ..).trans (by simp)

lemma support_degree (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (m:ι→₀ℕ) (hm:m∈F.support): (∑ i:ι,m i) ≤ 3:=by
  have h:=(MvPolynomial.le_totalDegree hm).trans hF
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)] at h
  exact h

theorem cleared_degree (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (x u v:ι→K) (c:K):(cleared F x u v c).natDegree ≤ 6:=by
  classical
  unfold cleared
  apply natDegree_sum_le_of_forall_le
  intro m hm
  have hmdeg:=support_degree F hF m hm
  have hprod:(∏ i:ι,(num x u v c i)^m i).natDegree ≤ 2*(∑ i:ι,m i):=by
    apply (natDegree_prod_le (s:=univ) (fun i:ι=>(num x u v c i)^m i)).trans
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have he:=natDegree_pow_le_of_le (m i) (num_degree x u v c i)
    simpa [Nat.mul_comm] using he
  have hden:((den c)^(3-∑ i:ι,m i)).natDegree ≤ 2*(3-∑ i:ι,m i):=by
    have he:=natDegree_pow_le_of_le (3-∑ i:ι,m i) (den_degree c)
    simpa [Nat.mul_comm] using he
  exact natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_C_mul_le ..).trans hprod) hden |>.trans (by omega))

lemma den_eval (c z:K):(den c).eval z=1+c*z^2:=by simp [den]

lemma num_eval (x u v:ι→K) (c z:K) (i:ι):
    (num x u v c i).eval z=x i*(1+c*z^2)+u i*z+v i*z^2:=by
  simp [num,den_eval]

theorem cleared_eval (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (x u v:ι→K) (c z:K) (hz:1+c*z^2≠0):
    (cleared F x u v c).eval z=(1+c*z^2)^3*MvPolynomial.eval (curve x u v c z) F:=by
  classical
  let d:=1+c*z^2
  have hd:d≠0:=hz
  have hnum(i:ι):(num x u v c i).eval z=d*curve x u v c z i:=by
    rw [num_eval]
    dsimp [curve,d]
    field_simp [hz]
    ring
  rw [cleared,eval_finset_sum,MvPolynomial.eval_eq',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdegree:=support_degree F hF m hm
  simp only [eval_mul,eval_C,eval_pow,eval_prod,den_eval,hnum,mul_pow]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  change F.coeff m*(d^(∑ i:ι,m i)*∏ i:ι,curve x u v c z i^m i)*
    d^(3-∑ i:ι,m i)=d^3*(F.coeff m*∏ i:ι,curve x u v c z i^m i)
  rw [show d^3=d^(∑ i:ι,m i)*d^(3-∑ i:ι,m i) by rw [←pow_add,Nat.add_sub_of_le hdegree]]
  ring

/-- Root-count certificate for an arbitrary sparse parameter subset. -/
theorem heavy_conic_anchor (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (x u v:ι→K) (c:K) (T:Finset K) (hT:6 < T.card)
    (hden:∀ z∈T,1+c*z^2≠0)
    (hz:∀ z∈T,MvPolynomial.eval (curve x u v c z) F=0):
    MvPolynomial.eval x F=0:=by
  classical
  let P:=cleared F x u v c
  have hPdeg:P.natDegree ≤ 6:=cleared_degree F hF x u v c
  have hP:P=0:=by
    by_contra hP
    have hs:T⊆P.roots.toFinset:=by
      intro z hzT
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hP).mpr
      change P.eval z=0
      rw [show P=cleared F x u v c from rfl,cleared_eval F hF x u v c z (hden z hzT),hz z hzT,mul_zero]
    have hcard: T.card ≤ 6:=(card_le_card hs).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hPdeg))
    omega
  have e:=cleared_eval F hF x u v c 0 (by simp)
  change P.eval 0=_ at e
  rw [hP,eval_zero] at e
  have hcurve:curve x u v c 0=x:=by funext i;simp [curve]
  rw [hcurve] at e
  simpa using e.symm

end TwistNewGreen68AlignedConicAnchor
end

/-! Inlined helper: Green68AlignedConicGlobal -/
section

/-! A cross-layer incidence bound for arbitrary sparse parametrized conic
families aligned along an anisotropic cubic direction. At most three
anchor labels can have >6 contacts with any conic; all other fibres have
at most six points. Credit @eetswa7 with OpenAI Dot agents. -/
open Finset Polynomial MvPolynomial
namespace TwistNewGreen68AlignedConicAnchor
variable {K ι:Type*} [Field K] [Fintype K] [DecidableEq K]
variable [Fintype ι] [DecidableEq ι]

/- Exact line polynomial lemmas copied from prior verified TwistNewGreen68AnisotropicTernaryLineCore (same credit). -/
private noncomputable def line (F : MvPolynomial (ι) K) (x v : ι → K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F

lemma eval_line (F : MvPolynomial (ι) K) (x v : ι → K) (t : K) :
    (line F x v).eval t = (MvPolynomial.eval <| x + t • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [line]
  | add f g hf hg => simp [line, MvPolynomial.eval₂_add] at hf hg ⊢; rw [hf,hg]
  | mul_X f i hf =>
    simp [line, MvPolynomial.eval₂_mul] at hf ⊢
    rw [hf]
    congr 1
    simp [mul_comm]

lemma linear_degree (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)

lemma linear_coeff (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).coeff 1 = v := by
  simp

lemma line_product (x v : ι → K) (m : ι →₀ ℕ) (s : Finset (ι)) :
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤ 
      ∑ i ∈ s, m i ∧
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).coeff (∑ i ∈ s, m i) =
      ∏ i ∈ s, v i ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have hdeg : ((Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤ m i := by
      simpa using Polynomial.natDegree_pow_le_of_le (m i) (linear_degree (x i) (v i))
    constructor
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg ih.1)
    · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg ih.1, ih.2]
      congr 1
      simpa [linear_coeff] using
        (Polynomial.coeff_pow_of_natDegree_le (m := m i) (linear_degree (x i) (v i)))

lemma line_degree_le (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    (line F x v).natDegree ≤ 3 := by
  classical
  rw [line,MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hmdeg := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  exact (Polynomial.natDegree_C_mul_le ..).trans ((line_product x v m univ).1.trans (hmdeg.trans h))

lemma line_coeff_three (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    (line F x v).coeff 3 = MvPolynomial.eval v (MvPolynomial.homogeneousComponent 3 F) := by
  classical
  rw [line,MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff,
    MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.coeff_C_mul]
  have hmdeg := (MvPolynomial.le_totalDegree hm).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  rw [Finsupp.degree_eq_sum]
  by_cases heq : (∑ i : ι, m i) = 3
  · rw [if_pos heq]
    have hh := (line_product x v m univ).2
    rw [heq] at hh
    rw [hh]
    simp [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  · rw [if_neg heq, Polynomial.coeff_eq_zero_of_natDegree_lt]
    · simp
    · exact (line_product x v m univ).1.trans_lt (lt_of_le_of_ne hmdeg heq)




private noncomputable def anchorZeros (F:MvPolynomial ι K) (x d:ι→K):Finset K:=
  univ.filter fun c=>MvPolynomial.eval (x+c•d) F=0

theorem anchorZeros_card (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (x d:ι→K) (hdir:MvPolynomial.eval d (homogeneousComponent 3 F)≠0):
    (anchorZeros F x d).card ≤ 3:=by
  classical
  let P:=line F x d
  have hd:P.natDegree ≤ 3:=line_degree_le F x d hF
  have hne:P≠0:=by
    intro h
    have he:=line_coeff_three F x d hF
    change P.coeff 3=_ at he
    rw [h,Polynomial.coeff_zero] at he
    exact hdir he.symm
  have hsub:anchorZeros F x d⊆P.roots.toFinset:=by
    intro c hc
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hne).mpr
    exact (eval_line F x d c).trans
      ((mem_filter.mp hc).2)
  exact (card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd))

/-- Arbitrary parameter subset on a family of conics passing through
anchors indexed by a common affine line. The cubic has a nonzero leading
coefficient on that line. No cap or complete-fibre assumption. -/
theorem parameter_bound (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (x d:ι→K) (hdir:MvPolynomial.eval d (homogeneousComponent 3 F)≠0)
    (U V:K→K→ι→K) (C0:K→K→K)
    (B:Finset (K×K×K))
    (hden:∀ a∈B,1+C0 a.1 a.2.1*a.2.2^2≠0)
    (hz:∀ a∈B,MvPolynomial.eval
      (curve (x+a.1•d) (U a.1 a.2.1) (V a.1 a.2.1) (C0 a.1 a.2.1) a.2.2) F=0):
    B.card ≤ 9*(Fintype.card K)^2:=by
  classical
  let R:=anchorZeros F x d
  let A:=B.filter fun a=>a.1∈R
  let D:=B.filter fun a=>a.1∉R
  have hA:A.card ≤ 3*(Fintype.card K)^2:=by
    have hsub:A⊆R×ˢ((univ:Finset K)×ˢ(univ:Finset K)):=by
      intro a ha
      exact mem_product.mpr ⟨(mem_filter.mp ha).2,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
    calc
      _ ≤ (R×ˢ((univ:Finset K)×ˢ(univ:Finset K))).card:=card_le_card hsub
      _=R.card*(Fintype.card K)^2:=by simp [card_product,pow_two]
      _ ≤ 3*(Fintype.card K)^2:=Nat.mul_le_mul_right _ (anchorZeros_card F hF x d hdir)
  let key:=fun a:K×K×K=>(a.1,a.2.1)
  have hDf(q:K×K):(D.filter fun a=>key a=q).card ≤ 6:=by
    let W:=D.filter fun a=>key a=q
    let T:=W.image (fun a=>a.2.2)
    have hi:Set.InjOn (fun a:K×K×K=>a.2.2) (W:Set (K×K×K)):=by
      intro a ha b hb he
      have hkey:(a.1,a.2.1)=(b.1,b.2.1):=(mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      exact Prod.ext (congrArg (fun xy:K×K=>xy.1) hkey) (Prod.ext (congrArg (fun xy:K×K=>xy.2) hkey) he)
    have hc:T.card=W.card:=card_image_of_injOn hi
    by_contra! h
    change 6 < W.card at h
    have ht:T.card>6:=by omega
    have hTden(z:K)(hzT:z∈T):1+C0 q.1 q.2*z^2≠0:=by
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hzT
      have hq:= (mem_filter.mp ha).2
      have haB: a∈B:=(mem_filter.mp (mem_filter.mp ha).1).1
      have he1:a.1=q.1:=congrArg Prod.fst hq
      have he2:a.2.1=q.2:=congrArg Prod.snd hq
      rw [←he1,←he2]
      exact hden a haB
    have hTz(z:K)(hzT:z∈T):MvPolynomial.eval
      (curve (x+q.1•d) (U q.1 q.2) (V q.1 q.2) (C0 q.1 q.2) z) F=0:=by
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hzT
      have hq:= (mem_filter.mp ha).2
      have haB: a∈B:=(mem_filter.mp (mem_filter.mp ha).1).1
      have he1:a.1=q.1:=congrArg Prod.fst hq
      have he2:a.2.1=q.2:=congrArg Prod.snd hq
      rw [←he1,←he2]
      exact hz a haB
    have hanchor:=heavy_conic_anchor F hF (x+q.1•d) (U q.1 q.2) (V q.1 q.2) (C0 q.1 q.2) T ht hTden hTz
    have hmem:q.1∈R:=mem_filter.mpr ⟨mem_univ _,hanchor⟩
    obtain ⟨a,ha⟩:=card_pos.mp (by omega:0 < W.card)
    have he1:a.1=q.1:=congrArg Prod.fst (mem_filter.mp ha).2
    exact (mem_filter.mp (mem_filter.mp ha).1).2 (he1.symm ▸ hmem)
  have hD:D.card ≤ 6*(Fintype.card K)^2:=by
    rw [show D.card=∑ q∈(univ:Finset (K×K)),(D.filter fun a=>key a=q).card from
      card_eq_sum_card_fiberwise (f:=key) (t:=univ) (fun a _=>mem_univ _)]
    calc
      _ ≤ ∑ _q∈(univ:Finset (K×K)),6:=sum_le_sum (fun q _=>hDf q)
      _=6*(Fintype.card K)^2:=by simp [Fintype.card_prod,pow_two,mul_comm]
  have hsum:A.card+D.card=B.card:=card_filter_add_card_filter_not (s:=B) (fun a=>a.1∈R)
  omega

end TwistNewGreen68AlignedConicAnchor
end

/-! Inlined helper: Green68HomogeneousLineLowDegree -/
section

/-! Low-degree homogeneous restrictions, used for the first nonzero
tangent coefficient at a common projective pole. Credit @eetswa7 with
OpenAI Dot agents. -/
open Finset Polynomial MvPolynomial
namespace TwistNewGreen68SmoothPole
open TwistNewGreen68AlignedConicAnchor (line eval_line line_product)
variable {K ι:Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

private noncomputable def part (F:MvPolynomial ι K) (j:ℕ):MvPolynomial ι K:=homogeneousComponent j F

theorem part_homogeneous (F:MvPolynomial ι K) (j:ℕ):(part F j).IsHomogeneous j :=
  homogeneousComponent_isHomogeneous _ _

lemma hom_eval_smul (G:MvPolynomial ι K) (j:ℕ) (hG:G.IsHomogeneous j)
    (a:K) (v:ι→K):MvPolynomial.eval (a•v) G=a^j*MvPolynomial.eval v G:=by
  classical
  rw [MvPolynomial.eval_eq',MvPolynomial.eval_eq',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have he:m.degree=j:=by
    rw [Finsupp.degree_eq_weight_one]
    exact hG (MvPolynomial.mem_support_iff.mp hm)
  have hd:(∑ i:ι,m i)=j:=by simpa [Finsupp.degree_eq_sum] using he
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hd]
  ring

lemma sum_parts_three (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3):
    F=part F 0+part F 1+part F 2+part F 3:=by
  classical
  have hs:range (F.totalDegree+1)⊆range 4:=by intro j hj;simp only [mem_range] at *;omega
  have he:∑ j∈range (F.totalDegree+1),homogeneousComponent j F=
      ∑ j∈range 4,homogeneousComponent j F:=by
    apply sum_subset hs
    intro j hj hj'
    have hd:F.totalDegree < j:=by
      simp only [mem_range] at hj hj'
      omega
    exact homogeneousComponent_eq_zero j F hd
  rw [sum_homogeneousComponent] at he
  calc
    F=∑ j∈range 4,homogeneousComponent j F:=he
    _=part F 0+part F 1+part F 2+part F 3:=by simp [part,sum_range_succ]

lemma part_zero_of_eval_zero (F:MvPolynomial ι K) (h0:MvPolynomial.eval (0:ι→K) F=0):
    part F 0=0:=by
  rw [MvPolynomial.eval_zero] at h0
  unfold part
  rw [homogeneousComponent_zero]
  change MvPolynomial.C (constantCoeff F)=0
  rw [h0,map_zero]

theorem eval_three_parts (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (h0:MvPolynomial.eval (0:ι→K) F=0) (v:ι→K):
    MvPolynomial.eval v F=
      MvPolynomial.eval v (part F 1)+MvPolynomial.eval v (part F 2)+MvPolynomial.eval v (part F 3):=by
  conv_lhs=>rw [sum_parts_three F hF,part_zero_of_eval_zero F h0]
  simp

lemma line_degree_general (G:MvPolynomial ι K) (v u:ι→K) (j:ℕ) (h:G.totalDegree ≤ j):
    (line G v u).natDegree ≤ j:=by
  classical
  rw [line,MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hmdeg:=MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)] at hmdeg
  exact (Polynomial.natDegree_C_mul_le ..).trans ((line_product v u m univ).1.trans (hmdeg.trans h))

lemma line_coeff_general (G:MvPolynomial ι K) (v u:ι→K) (j:ℕ) (h:G.totalDegree ≤ j):
    (line G v u).coeff j=MvPolynomial.eval u (homogeneousComponent j G):=by
  classical
  rw [line,MvPolynomial.eval₂_eq',Polynomial.finsetSum_coeff,
    homogeneousComponent_apply,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.coeff_C_mul]
  have hmdeg:=(MvPolynomial.le_totalDegree hm).trans h
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)] at hmdeg
  rw [Finsupp.degree_eq_sum]
  by_cases heq:(∑ i:ι,m i)=j
  · rw [if_pos heq]
    have hh:=(line_product v u m univ).2
    rw [heq] at hh
    rw [hh]
    simp [MvPolynomial.eval_monomial,Finsupp.prod_pow]
  · rw [if_neg heq,Polynomial.coeff_eq_zero_of_natDegree_lt]
    · simp
    · exact (line_product v u m univ).1.trans_lt (lt_of_le_of_ne hmdeg heq)

lemma line_part_degree (F:MvPolynomial ι K) (v u:ι→K) (j:ℕ):
    (line (part F j) v u).natDegree ≤ j :=
  line_degree_general _ _ _ _ (part_homogeneous F j).totalDegree_le

lemma line_part_top (F:MvPolynomial ι K) (v u:ι→K) (j:ℕ):
    (line (part F j) v u).coeff j=MvPolynomial.eval u (part F j):=by
  rw [line_coeff_general _ _ _ _ (part_homogeneous F j).totalDegree_le,
    homogeneousComponent_eq_self (part_homogeneous F j)]

lemma line_part_one (F:MvPolynomial ι K) (v u:ι→K):
    line (part F 1) v u=
      Polynomial.C (MvPolynomial.eval u (part F 1))*Polynomial.X+
      Polynomial.C (MvPolynomial.eval v (part F 1)):=by
  have he:=Polynomial.eq_X_add_C_of_natDegree_le_one (line_part_degree F v u 1)
  rw [line_part_top F v u 1] at he
  have hz:(line (part F 1) v u).coeff 0=MvPolynomial.eval v (part F 1):=by
    rw [Polynomial.coeff_zero_eq_eval_zero,eval_line]
    simp
  rw [hz] at he
  exact he

/-- The homogeneous linear component is additive and base-linear. -/
theorem eval_part_one_affine (F:MvPolynomial ι K) (v u:ι→K) (t:K):
    MvPolynomial.eval (v+t•u) (part F 1)=
      MvPolynomial.eval v (part F 1)+t*MvPolynomial.eval u (part F 1):=by
  rw [←eval_line,line_part_one]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  ring

end TwistNewGreen68SmoothPole
end

/-! Inlined helper: Green68HeavyTwistTangent -/
section

/-! Exact tangent constraints forced by heavy reciprocal square-twist
conics sharing the normalized origin. Credit @eetswa7 with OpenAI Dot
agents. No near-linear fixed-slice assumption. -/
open Finset Polynomial
namespace TwistNewGreen68SmoothPole
open TwistNewGreen68AlignedConicAnchor (line eval_line)
variable {K ι:Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

private noncomputable def conicQ (c:K):Polynomial K:=Polynomial.X^2+Polynomial.C c
private noncomputable def conicP (F:MvPolynomial ι K) (v u:ι→K) (a c:K):Polynomial K:=
  Polynomial.C a*(conicQ c)^2*line (part F 1) v u+
  Polynomial.C (a^2)*(conicQ c)*line (part F 2) v u+
  Polynomial.C (a^3)*line (part F 3) v u

private def curveT (v u:ι→K) (a c t:K):ι→K:=
  (a/(t^2+c))•(v+t•u)

lemma conicQ_degree (c:K):(conicQ c).natDegree ≤ 2:=by
  unfold conicQ
  apply natDegree_add_le_of_degree_le <;> simp

lemma conicQ_top (c:K):(conicQ c).coeff 2=1:=by simp [conicQ]

lemma conicQ2_degree (c:K):((conicQ c)^2).natDegree ≤ 4:=by
  simpa using natDegree_pow_le_of_le 2 (conicQ_degree c)

lemma conicQ2_top (c:K):((conicQ c)^2).coeff 4=1:=by
  simpa [conicQ_top] using coeff_pow_of_natDegree_le (m:=2) (conicQ_degree c)

lemma sum_degree_bound {P Q : Polynomial K} {i j : ℕ} (hi : P.natDegree ≤ i)
    (hj : Q.natDegree ≤ j) : (P*Q).natDegree ≤ i+j :=
  natDegree_mul_le.trans (Nat.add_le_add hi hj)

lemma conicP_degree (F:MvPolynomial ι K) (v u:ι→K) (a c:K):
    (conicP F v u a c).natDegree ≤ 5:=by
  unfold conicP
  have h1:(Polynomial.C a*(conicQ c)^2*line (part F 1) v u).natDegree ≤ 5:=
    sum_degree_bound ((natDegree_C_mul_le ..).trans (conicQ2_degree c)) (line_part_degree F v u 1)
  have h2:(Polynomial.C (a^2)*conicQ c*line (part F 2) v u).natDegree ≤ 4:=
    sum_degree_bound ((natDegree_C_mul_le ..).trans (conicQ_degree c)) (line_part_degree F v u 2)
  have h3:(Polynomial.C (a^3)*line (part F 3) v u).natDegree ≤ 3:=
    (natDegree_C_mul_le ..).trans (line_part_degree F v u 3)
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le h1 (h2.trans (by decide))) (h3.trans (by decide))

lemma conicP_eval (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (h0:MvPolynomial.eval (0:ι→K) F=0) (v u:ι→K) (a c t:K)
    (hd:t^2+c≠0):
    (conicP F v u a c).eval t=(t^2+c)^3*MvPolynomial.eval (curveT v u a c t) F:=by
  rw [eval_three_parts F hF h0,curveT]
  rw [hom_eval_smul _ 1 (part_homogeneous F 1),hom_eval_smul _ 2 (part_homogeneous F 2),
    hom_eval_smul _ 3 (part_homogeneous F 3)]
  simp only [conicP,eval_add,eval_mul,eval_C,eval_pow,conicQ,eval_X,eval_line]
  field_simp [hd]

lemma conicP_top (F:MvPolynomial ι K) (v u:ι→K) (a c:K):
    (conicP F v u a c).coeff 5=a*MvPolynomial.eval u (part F 1):=by
  unfold conicP
  have h2:(Polynomial.C (a^2)*conicQ c*line (part F 2) v u).natDegree ≤ 4:=
    sum_degree_bound ((natDegree_C_mul_le ..).trans (conicQ_degree c)) (line_part_degree F v u 2)
  have h3:(Polynomial.C (a^3)*line (part F 3) v u).natDegree ≤ 3:=
    (natDegree_C_mul_le ..).trans (line_part_degree F v u 3)
  rw [coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (h2.trans_lt (by decide:4 < 5)),
    coeff_eq_zero_of_natDegree_lt (h3.trans_lt (by decide:3 < 5)),add_zero,add_zero,
    mul_assoc,coeff_C_mul,
    show (5:ℕ)=4+1 by decide,
    coeff_mul_add_eq_of_natDegree_le (conicQ2_degree c) (line_part_degree F v u 1),
    conicQ2_top,line_part_top]
  simp

lemma conicP_next (F:MvPolynomial ι K) (v u:ι→K) (a c:K)
    (hu:MvPolynomial.eval u (part F 1)=0):
    (conicP F v u a c).coeff 4=
      a*MvPolynomial.eval v (part F 1)+a^2*MvPolynomial.eval u (part F 2):=by
  unfold conicP
  rw [line_part_one,hu,Polynomial.C_0,zero_mul,zero_add,
    coeff_add,coeff_add]
  have h3:(Polynomial.C (a^3)*line (part F 3) v u).natDegree ≤ 3:=
    (natDegree_C_mul_le ..).trans (line_part_degree F v u 3)
  rw [coeff_eq_zero_of_natDegree_lt (h3.trans_lt (by decide:3 < 4)),add_zero]
  rw [show Polynomial.C a*(conicQ c)^2*Polynomial.C (MvPolynomial.eval v (part F 1))=
    Polynomial.C (a*MvPolynomial.eval v (part F 1))*(conicQ c)^2 by rw [Polynomial.C_mul];ring,
    coeff_C_mul,conicQ2_top,mul_one,mul_assoc,coeff_C_mul,
    show (4:ℕ)=2+2 by decide,
    coeff_mul_add_eq_of_natDegree_le (conicQ_degree c) (line_part_degree F v u 2),
    conicQ_top,line_part_top,one_mul]

/-- Six or more distinct contacts with a conic force its exact polynomial
restriction to vanish. The first two coefficients constrain the tangent
directions, and T=0 yields the complementary parabola point. -/
theorem heavy_conic_tangent
    (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (h0:MvPolynomial.eval (0:ι→K) F=0)
    (v u:ι→K) (a c:K) (ha:a≠0) (hc:c≠0)
    (T:Finset K) (ht:6 < T.card)
    (hden:∀ t∈T,t^2+c≠0)
    (hz:∀ t∈T,MvPolynomial.eval (curveT v u a c t) F=0):
    MvPolynomial.eval u (part F 1)=0 ∧
    MvPolynomial.eval v (part F 1)+a*MvPolynomial.eval u (part F 2)=0 ∧
    MvPolynomial.eval ((a/c)•v) F=0:=by
  classical
  let P:=conicP F v u a c
  have hP:P=0:=by
    by_contra hne
    have hs:T⊆P.roots.toFinset:=by
      intro t ht'
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hne).mpr
      change P.eval t=0
      rw [show P=conicP F v u a c from rfl,conicP_eval F hF h0 v u a c t (hden t ht'),hz t ht',mul_zero]
    have hb:T.card ≤ 5:=(card_le_card hs).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (conicP_degree F v u a c)))
    omega
  have h1:=conicP_top F v u a c
  change P.coeff 5=_ at h1
  rw [hP,Polynomial.coeff_zero] at h1
  have hu:MvPolynomial.eval u (part F 1)=0:=(mul_eq_zero.mp h1.symm).resolve_left ha
  have h2:=conicP_next F v u a c hu
  change P.coeff 4=_ at h2
  rw [hP,Polynomial.coeff_zero] at h2
  have hv:MvPolynomial.eval v (part F 1)+a*MvPolynomial.eval u (part F 2)=0:=by
    apply (mul_eq_zero.mp ?_).resolve_left ha
    linear_combination h2.symm
  have hzero:=conicP_eval F hF h0 v u a c 0 (by simpa using hc)
  change P.eval 0=_ at hzero
  rw [hP,Polynomial.eval_zero] at hzero
  have hcurve:curveT v u a c 0=(a/c)•v:=by simp [curveT]
  rw [hcurve] at hzero
  have hc3:((0:K)^2+c)^3≠0:=by simpa using pow_ne_zero 3 hc
  exact ⟨hu,hv,(mul_eq_zero.mp hzero.symm).resolve_left hc3⟩

end TwistNewGreen68SmoothPole
end

/-! Inlined helper: Green68HeavyTwistAxes -/
section

/-! Seven heavy labels in one reciprocal monic square-twist template
force vanishing of the entire tangent restriction at the shared origin.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset Polynomial
namespace TwistNewGreen68SmoothPole
open TwistNewGreen68AlignedConicAnchor (line eval_line)
variable {K ι:Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

private def twistPointT (er es eh:ι→K) (n k S T:K):ι→K:=
  curveT (er+S•es) eh (-k*S) (n*S^3) T

private noncomputable def parabolaP (F:MvPolynomial ι K) (es er:ι→K) (b:K):Polynomial K:=
  Polynomial.X*line (part F 1) es (b•er)+
  Polynomial.X^2*line (part F 2) es (b•er)+
  Polynomial.X^3*line (part F 3) es (b•er)

lemma parabolaP_degree (F:MvPolynomial ι K) (es er:ι→K) (b:K):
    (parabolaP F es er b).natDegree ≤ 6:=by
  unfold parabolaP
  have h1:(Polynomial.X*line (part F 1) es (b•er)).natDegree ≤ 2:=
    sum_degree_bound (by simp) (line_part_degree F es (b•er) 1)
  have h2:(Polynomial.X^2*line (part F 2) es (b•er)).natDegree ≤ 4:=
    sum_degree_bound (by simp) (line_part_degree F es (b•er) 2)
  have h3:(Polynomial.X^3*line (part F 3) es (b•er)).natDegree ≤ 6:=
    sum_degree_bound (by simp) (line_part_degree F es (b•er) 3)
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (h1.trans (by decide)) (h2.trans (by decide))) h3

lemma parabolaP_eval (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (h0:MvPolynomial.eval (0:ι→K) F=0) (es er:ι→K) (b t:K):
    (parabolaP F es er b).eval t=MvPolynomial.eval (t•es+(b*t^2)•er) F:=by
  rw [show t•es+(b*t^2)•er=t•(es+t•(b•er)) by funext i;simp [Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring,
    eval_three_parts F hF h0,
    hom_eval_smul _ 1 (part_homogeneous F 1),hom_eval_smul _ 2 (part_homogeneous F 2),
    hom_eval_smul _ 3 (part_homogeneous F 3)]
  simp [parabolaP,eval_line]

lemma parabola_tangent_zero
    (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (h0:MvPolynomial.eval (0:ι→K) F=0) (es er:ι→K) (b:K)
    (T:Finset K) (ht:6 < T.card)
    (hz:∀ t∈T,MvPolynomial.eval (t•es+(b*t^2)•er) F=0):
    MvPolynomial.eval es (part F 1)=0:=by
  classical
  let P:=parabolaP F es er b
  have hP:P=0:=by
    by_contra hne
    have hs:T⊆P.roots.toFinset:=by
      intro t ht'
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hne).mpr
      change P.eval t=0
      rw [show P=parabolaP F es er b from rfl,parabolaP_eval F hF h0 es er b t,hz t ht']
    have hb:T.card ≤ 6:=(card_le_card hs).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (parabolaP_degree F es er b)))
    omega
  let Q:=line (part F 1) es (b•er)+Polynomial.X*line (part F 2) es (b•er)+
    Polynomial.X^2*line (part F 3) es (b•er)
  have he:Polynomial.X*Q=P:=by dsimp [Q,P,parabolaP];ring
  have hQ:Q=0:=(mul_eq_zero.mp (he.trans hP)).resolve_left Polynomial.X_ne_zero
  have hh:=congrArg (fun R:Polynomial K=>R.eval 0) hQ
  simpa [Q,eval_line] using hh

lemma twist_parabola_identity (er es:ι→K) (n k s:K)
    (hn:n≠0) (hk:k≠0) (hs:s≠0):
    ((-k*s)/(n*s^3))•(er+s•es)=
    ((-k)/(n*s))•es+(-n/k*((-k)/(n*s))^2)•er:=by
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  field_simp [hn,hk,hs]
  ring

/-- A heavy label S has >6 contacts in the reciprocal twist conic. -/
private def HeavyLabel (F:MvPolynomial ι K) (er es eh:ι→K) (n k S:K):Prop :=
  ∃ T:Finset K,6 < T.card ∧ (∀ t∈T,t^2+n*S^3≠0) ∧
    (∀ t∈T,MvPolynomial.eval (twistPointT er es eh n k S t) F=0)

theorem heavy_label_constraints (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (h0:MvPolynomial.eval (0:ι→K) F=0)
    (er es eh:ι→K) (n k S:K) (hn:n≠0) (hk:k≠0) (hs:S≠0)
    (heavy:HeavyLabel F er es eh n k S):
    MvPolynomial.eval eh (part F 1)=0 ∧
    MvPolynomial.eval er (part F 1)+S*(MvPolynomial.eval es (part F 1)-k*MvPolynomial.eval eh (part F 2))=0 ∧
    MvPolynomial.eval (((-k)/(n*S))•es+(-n/k*((-k)/(n*S))^2)•er) F=0:=by
  obtain ⟨T,hT,hden,hz⟩:=heavy
  obtain ⟨hh,he,hp⟩:=heavy_conic_tangent F hF h0 (er+S•es) eh (-k*S) (n*S^3)
    (mul_ne_zero (neg_ne_zero.mpr hk) hs) (mul_ne_zero hn (pow_ne_zero 3 hs)) T hT hden hz
  rw [eval_part_one_affine] at he
  rw [twist_parabola_identity er es n k S hn hk hs] at hp
  exact ⟨hh,by linear_combination he,hp⟩

/-- Actual tangent-plane conclusion: seven distinct heavy nonzero ray
labels force the three independent chart axes into the tangent cone's
linear kernel at the common origin. -/
theorem many_heavy_labels_axes (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (h0:MvPolynomial.eval (0:ι→K) F=0)
    (er es eh:ι→K) (n k:K) (hn:n≠0) (hk:k≠0)
    (S:Finset K) (hS:6 < S.card) (hs:∀ s∈S,s≠0)
    (heavy:∀ s∈S,HeavyLabel F er es eh n k s):
    MvPolynomial.eval er (part F 1)=0 ∧
    MvPolynomial.eval es (part F 1)=0 ∧ MvPolynomial.eval eh (part F 1)=0:=by
  classical
  let f:=fun s:K=>(-k)/(n*s)
  let T:=S.image f
  have hi:Set.InjOn f (S:Set K):=by
    intro s hs' t ht' he
    have he':(-k)*(n*t)=(-k)*(n*s):=(div_eq_div_iff (mul_ne_zero hn (hs s hs')) (mul_ne_zero hn (hs t ht'))).mp he
    have he'':n*t=n*s:=mul_left_cancel₀ (neg_ne_zero.mpr hk) he'
    exact (mul_left_cancel₀ hn he'').symm
  have hT:6 < T.card:=by rwa [show T.card=S.card from card_image_of_injOn hi]
  have hTz(t:K)(ht:t∈T):MvPolynomial.eval (t•es+(-n/k*t^2)•er) F=0:=by
    obtain ⟨s,hs',rfl⟩:=mem_image.mp ht
    exact (heavy_label_constraints F hF h0 er es eh n k s hn hk (hs s hs') (heavy s hs')).2.2
  have hEs:=parabola_tangent_zero F hF h0 es er (-n/k) T hT hTz
  obtain ⟨s,hs'⟩:=card_pos.mp (by omega:0 < S.card)
  have herase:(S.erase s).card=S.card-1:=card_erase_of_mem hs'
  obtain ⟨t,ht⟩:=card_pos.mp (by omega:0 < (S.erase s).card)
  obtain ⟨hts,ht'⟩:=mem_erase.mp ht
  obtain ⟨hEh,e1,_⟩:=heavy_label_constraints F hF h0 er es eh n k s hn hk (hs s hs') (heavy s hs')
  obtain ⟨_,e2,_⟩:=heavy_label_constraints F hF h0 er es eh n k t hn hk (hs t ht') (heavy t ht')
  rw [hEs] at e1 e2
  have hq:k*(s-t)*MvPolynomial.eval eh (part F 2)=0:=by linear_combination e2-e1
  have hq0:MvPolynomial.eval eh (part F 2)=0:=(mul_eq_zero.mp hq).resolve_left
    (mul_ne_zero hk (sub_ne_zero.mpr hts.symm))
  rw [hq0] at e1
  exact ⟨by simpa using e1,hEs,hEh⟩

end TwistNewGreen68SmoothPole
end

/-! Inlined helper: Green68SmoothPoleTracePacking -/
section

/-! Smooth common reciprocal pole: at most one trace hyperplane may
carry seven heavy square-twist labels. Consequently arbitrary sparse
contacts in these template families have size ≤ 13q². The remaining
exception is a genuinely singular global projective cubic at the pole.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68SmoothPole
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def spansLayer (c:K) (er es eh:Fin 4→K):Prop:=
  ∀ w:Fin 4→K,w 0=c*w 3→
    ∃ a b d:K,w=a•er+b•es+d•eh

lemma gradient_zero_on_layer (F:MvPolynomial (Fin 4) K) (c:K)
    (er es eh:Fin 4→K) (hspan:spansLayer c er es eh)
    (her:MvPolynomial.eval er (part F 1)=0)
    (hes:MvPolynomial.eval es (part F 1)=0)
    (heh:MvPolynomial.eval eh (part F 1)=0)
    (w:Fin 4→K) (hw:w 0=c*w 3):
    MvPolynomial.eval w (part F 1)=0:=by
  obtain ⟨a,b,d,rfl⟩:=hspan w hw
  rw [eval_part_one_affine,eval_part_one_affine,hom_eval_smul _ 1 (part_homogeneous F 1),
    her,hes,heh]
  simp

/-- Two distinct pencil hyperplanes jointly span the ambient four-space. -/
lemma two_layers_gradient_zero (F:MvPolynomial (Fin 4) K) (c c':K) (hcc:c≠c')
    (h1:∀ w:Fin 4→K,w 0=c*w 3→MvPolynomial.eval w (part F 1)=0)
    (h2:∀ w:Fin 4→K,w 0=c'*w 3→MvPolynomial.eval w (part F 1)=0):
    ∀ w:Fin 4→K,MvPolynomial.eval w (part F 1)=0:=by
  intro w
  let b:=(w 0-c*w 3)/(c'-c)
  let y:Fin 4→K:=![c'*b,0,0,b]
  let x:Fin 4→K:=w-y
  have hy:y 0=c'*y 3:=rfl
  have hx:x 0=c*x 3:=by
    change w 0-c'*b=c*(w 3-b)
    dsimp [b]
    field_simp [sub_ne_zero.mpr hcc.symm]
    ring
  have hxy:x+(1:K)•y=w:=by dsimp [x];simp
  rw [←hxy,eval_part_one_affine F x y (1:K),h1 x hx,h2 y hy]
  simp

private noncomputable def layerParams (B:Finset (K×K×K)) (c s:K):Finset K:=
  (B.filter fun P=>P.1=c ∧ P.2.1=s).image (fun P=>P.2.2)

lemma layerParams_card (B:Finset (K×K×K)) (c s:K):
    (layerParams B c s).card=(B.filter fun P=>P.1=c ∧ P.2.1=s).card:=by
  classical
  apply card_image_of_injOn
  intro P hP Q hQ he
  have hp:=(mem_filter.mp hP).2
  have hq:=(mem_filter.mp hQ).2
  exact Prod.ext (hp.1.trans hq.1.symm) (Prod.ext (hp.2.trans hq.2.symm) he)

private noncomputable def heavyS (B:Finset (K×K×K)) (c:K):Finset K:=
  univ.filter fun s=>6 < (layerParams B c s).card

private noncomputable def heavyC (B:Finset (K×K×K)):Finset K:=
  univ.filter fun c=>6 < (heavyS B c).card

/-- In a smooth global cubic, at most one hyperplane of the trace pencil
has seven heavy square-twist conic labels. Each chart may vary freely
with trace c, as long as its three axes span that hyperplane. -/
theorem smooth_heavy_trace_card
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (h0:MvPolynomial.eval (0:Fin 4→K) F=0)
    (hsmooth:∃ w:Fin 4→K,MvPolynomial.eval w (part F 1)≠0)
    (er es eh:K→Fin 4→K) (hspan:∀ c,spansLayer c (er c) (es c) (eh c))
    (n k:K→K) (hn:∀ c,n c≠0) (hk:∀ c,k c≠0)
    (B:Finset (K×K×K))
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n P.1*P.2.1^3≠0)
    (hz:∀ P∈B,MvPolynomial.eval (twistPointT (er P.1) (es P.1) (eh P.1)
      (n P.1) (k P.1) P.2.1 P.2.2) F=0):
    (heavyC B).card ≤ 1:=by
  classical
  have hgrad(c:K)(hc:c∈heavyC B):
      ∀ w:Fin 4→K,w 0=c*w 3→MvPolynomial.eval w (part F 1)=0:=by
    have hhc:6 < (heavyS B c).card:=(mem_filter.mp hc).2
    have hnonzero(s:K)(hs:s∈heavyS B c):s≠0:=by
      have ht:6 < (layerParams B c s).card:=(mem_filter.mp hs).2
      obtain ⟨t,ht'⟩:=card_pos.mp (by omega:0 < (layerParams B c s).card)
      obtain ⟨P,hP,_⟩:=mem_image.mp ht'
      obtain ⟨hPB,_,he⟩:=mem_filter.mp hP
      exact he ▸ hS P hPB
    have hheavy(s:K)(hs:s∈heavyS B c):HeavyLabel F (er c) (es c) (eh c) (n c) (k c) s:=by
      refine ⟨layerParams B c s,(mem_filter.mp hs).2,?_,?_⟩
      · intro t ht
        obtain ⟨P,hP,rfl⟩:=mem_image.mp ht
        obtain ⟨hPB,hc',hs'⟩:=mem_filter.mp hP
        rw [←hc',←hs']
        exact hden P hPB
      · intro t ht
        obtain ⟨P,hP,rfl⟩:=mem_image.mp ht
        obtain ⟨hPB,hc',hs'⟩:=mem_filter.mp hP
        rw [←hc',←hs']
        exact hz P hPB
    obtain ⟨hr,hs,hh⟩:=many_heavy_labels_axes F hF h0 (er c) (es c) (eh c)
      (n c) (k c) (hn c) (hk c) (heavyS B c) hhc hnonzero hheavy
    exact gradient_zero_on_layer F c _ _ _ (hspan c) hr hs hh
  apply Finset.card_le_one.mpr
  intro c hc d hd
  by_contra hcd
  obtain ⟨w,hw⟩:=hsmooth
  exact hw (two_layers_gradient_zero F c d hcd (hgrad c hc) (hgrad d hd) w)

lemma row_card_sum (B:Finset (K×K×K)) (c:K):
    (B.filter fun P=>P.1=c).card=∑ s:K,(layerParams B c s).card:=by
  classical
  let R:=B.filter fun P=>P.1=c
  rw [show R.card=∑ s∈(univ:Finset K),(R.filter fun P=>P.2.1=s).card from
    card_eq_sum_card_fiberwise (f:=fun P:K×K×K=>P.2.1) (t:=univ) (fun P _=>mem_univ _)]
  apply sum_congr rfl
  intro s hs
  rw [layerParams_card]
  congr 1
  ext P
  simp [R,and_assoc]

lemma row_card_light (B:Finset (K×K×K)) (c:K) (hc:c∉heavyC B):
    (B.filter fun P=>P.1=c).card ≤ 12*Fintype.card K:=by
  classical
  have hSle:(heavyS B c).card ≤ 6:=by
    by_contra! h
    exact hc (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [row_card_sum]
  calc
    _ ≤ ∑ s:K,(6+if s∈heavyS B c then Fintype.card K else 0):=by
      apply sum_le_sum
      intro s _
      by_cases hs:s∈heavyS B c
      · rw [if_pos hs]
        exact (card_le_univ _).trans (by omega)
      · rw [if_neg hs,add_zero]
        by_contra! h
        exact hs (mem_filter.mpr ⟨mem_univ _,h⟩)
    _=6*Fintype.card K+(heavyS B c).card*Fintype.card K:=by
      rw [sum_add_distrib]
      simp [Finset.sum_ite_mem,mul_comm]
    _ ≤ 12*Fintype.card K:=by
      have hh:=Nat.mul_le_mul_right (Fintype.card K) hSle
      omega

lemma row_card_trivial (B:Finset (K×K×K)) (c:K):
    (B.filter fun P=>P.1=c).card ≤ (Fintype.card K)^2:=by
  classical
  let R:=B.filter fun P=>P.1=c
  have hi:Set.InjOn Prod.snd (R:Set (K×K×K)):=by
    intro P hP Q hQ he
    exact Prod.ext ((mem_filter.mp hP).2.trans (mem_filter.mp hQ).2.symm) he
  calc
    R.card=(R.image Prod.snd).card:=(card_image_of_injOn hi).symm
    _ ≤ Fintype.card (K×K):=card_le_univ _
    _=(Fintype.card K)^2:=by simp [Fintype.card_prod,pow_two]

/-- Genuine global quadratic bound in the non-singular reciprocal
pole branch for all sparse aligned twist-template contacts. -/
theorem smooth_trace_parameter_bound
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (h0:MvPolynomial.eval (0:Fin 4→K) F=0)
    (hsmooth:∃ w:Fin 4→K,MvPolynomial.eval w (part F 1)≠0)
    (er es eh:K→Fin 4→K) (hspan:∀ c,spansLayer c (er c) (es c) (eh c))
    (n k:K→K) (hn:∀ c,n c≠0) (hk:∀ c,k c≠0)
    (B:Finset (K×K×K))
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n P.1*P.2.1^3≠0)
    (hz:∀ P∈B,MvPolynomial.eval (twistPointT (er P.1) (es P.1) (eh P.1)
      (n P.1) (k P.1) P.2.1 P.2.2) F=0):
    B.card ≤ 13*(Fintype.card K)^2:=by
  classical
  have hhc:=smooth_heavy_trace_card F hF h0 hsmooth er es eh hspan n k hn hk B hS hden hz
  rw [show B.card=∑ c∈(univ:Finset K),(B.filter fun P=>P.1=c).card from
    card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun P _=>mem_univ _)]
  calc
    _ ≤ ∑ c:K,(12*Fintype.card K+if c∈heavyC B then (Fintype.card K)^2 else 0):=by
      apply sum_le_sum
      intro c _
      by_cases hc:c∈heavyC B
      · rw [if_pos hc]
        exact (row_card_trivial B c).trans (by omega)
      · rw [if_neg hc,add_zero]
        exact row_card_light B c hc
    _=12*(Fintype.card K)^2+(heavyC B).card*(Fintype.card K)^2:=by
      rw [sum_add_distrib]
      simp [Finset.sum_ite_mem,pow_two,mul_left_comm,mul_comm,mul_assoc]
    _ ≤ 13*(Fintype.card K)^2:=by
      have hh:=Nat.mul_le_mul_right ((Fintype.card K)^2) hhc
      omega

end TwistNewGreen68SmoothPole
end

/-! Inlined helper: Green68SmoothPoleProjectiveClear -/
section

/-! Actual cubic under an affine projective inverse chart. Clearing a
degree-three polynomial with degree-one coordinate numerators and
denominator preserves degree ≤ 3 and gives exact homogeneous evaluation
at pole. Thus the smooth-pole trace bound applies to actual sparse
contacts, not only to an abstract normalized carrier.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68SmoothPole
variable {K ι τ:Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable [Fintype τ] [DecidableEq τ]

private noncomputable def projectiveClear (F:MvPolynomial ι K) (N:ι→MvPolynomial τ K) (Q:MvPolynomial τ K):MvPolynomial τ K :=
  ∑ m∈F.support, C (F.coeff m)*(∏ i:ι,(N i)^m i)*Q^(3-∑ i:ι,m i)

private noncomputable def projectiveInverse (N:ι→MvPolynomial τ K) (Q:MvPolynomial τ K) (v:τ→K):ι→K :=
  fun i=>eval v (N i)/eval v Q

theorem projectiveClear_degree (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (N:ι→MvPolynomial τ K) (Q:MvPolynomial τ K)
    (hN:∀ i,(N i).totalDegree ≤ 1) (hQ:Q.totalDegree ≤ 1):
    (projectiveClear F N Q).totalDegree ≤ 3:=by
  classical
  unfold projectiveClear
  apply totalDegree_finsetSum_le
  intro m hm
  have hmdeg:=TwistNewGreen68AlignedConicAnchor.support_degree F hF m hm
  have hprod:(∏ i:ι,(N i)^m i).totalDegree ≤ ∑ i:ι,m i:=by
    apply (totalDegree_finsetProd univ _).trans
    apply sum_le_sum
    intro i hi
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hN i))
  have hden:(Q^(3-∑ i:ι,m i)).totalDegree ≤ 3-∑ i:ι,m i:=
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (3-∑ i:ι,m i) hQ)
  have hc:(C (F.coeff m)*(∏ i:ι,(N i)^m i)).totalDegree ≤ ∑ i:ι,m i:=by
    apply (totalDegree_mul _ _).trans
    simpa using hprod
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add hc hden).trans (by omega))

theorem projectiveClear_eval (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (N:ι→MvPolynomial τ K) (Q:MvPolynomial τ K) (v:τ→K)
    (hden:eval v Q≠0):
    eval v (projectiveClear F N Q)=(eval v Q)^3*eval (projectiveInverse N Q v) F:=by
  classical
  let d:=eval v Q
  have hnum(i:ι):eval v (N i)=d*projectiveInverse N Q v i:=by
    dsimp [d,projectiveInverse]
    field_simp [hden]
  rw [projectiveClear,map_sum,MvPolynomial.eval_eq' (projectiveInverse N Q v) F,Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  have hdegree:=TwistNewGreen68AlignedConicAnchor.support_degree F hF m hm
  simp only [map_mul,eval_C,map_pow,map_prod,hnum,mul_pow]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  change F.coeff m*(d^(∑ i:ι,m i)*∏ i:ι,projectiveInverse N Q v i^m i)*
    d^(3-∑ i:ι,m i)=d^3*(F.coeff m*∏ i:ι,projectiveInverse N Q v i^m i)
  rw [show d^3=d^(∑ i:ι,m i)*d^(3-∑ i:ι,m i) by rw [←pow_add,Nat.add_sub_of_le hdegree]]
  ring

theorem projectiveClear_at_pole (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (N:ι→MvPolynomial τ K) (Q:MvPolynomial τ K) (v:τ→K)
    (hden:eval v Q=0):
    eval v (projectiveClear F N Q)=eval (fun i=>eval v (N i)) (homogeneousComponent 3 F):=by
  classical
  rw [projectiveClear,map_sum,homogeneousComponent_apply,map_sum,Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hdegree:=TwistNewGreen68AlignedConicAnchor.support_degree F hF m hm
  simp only [map_mul,eval_C,map_pow,map_prod,hden]
  rw [Finsupp.degree_eq_sum]
  by_cases he:(∑ i:ι,m i)=3
  · rw [if_pos he,he,Nat.sub_self,pow_zero,mul_one]
    simp [eval_monomial,Finsupp.prod_pow]
  · rw [if_neg he,zero_pow (by omega:3-∑ i:ι,m i≠0),mul_zero]

end TwistNewGreen68SmoothPole
end

/-! Inlined helper: Green68ActualSmoothPoleBound -/
section

/-! Actual original cubic bound through a smooth common reciprocal pole.
The aligned conic templates may vary independently by trace label; the
only structural hypothesis is the pencil-hyperplane span at the
normalized common origin. The old B3≠0 mechanism handles non-poles;
this handles B3=0 with nonzero first homogeneous component of the
cleared actual projective carrier. Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68SmoothPole

theorem actual_smooth_reciprocal_bound (p:ℕ) [Fact p.Prime]
    (F:MvPolynomial (Fin 4) (ZMod p)) (hF:F.totalDegree ≤ 3)
    (N:Fin 4→MvPolynomial (Fin 4) (ZMod p)) (Q:MvPolynomial (Fin 4) (ZMod p))
    (hN:∀ i,(N i).totalDegree ≤ 1) (hQ:Q.totalDegree ≤ 1)
    (hpole:eval (0:Fin 4→ZMod p) Q=0)
    (hB3:eval (fun i=>eval (0:Fin 4→ZMod p) (N i)) (homogeneousComponent 3 F)=0)
    (hsmooth:∃ w:Fin 4→ZMod p,eval w (part (projectiveClear F N Q) 1)≠0)
    (er es eh:ZMod p→Fin 4→ZMod p) (hspan:∀ c,spansLayer c (er c) (es c) (eh c))
    (n k:ZMod p→ZMod p) (hn:∀ c,n c≠0) (hk:∀ c,k c≠0)
    (A:Finset (Fin 4→ZMod p)) (hAz:∀ a∈A,eval a F=0)
    (hcover:∀ a∈A,∃ c s t:ZMod p,s≠0 ∧ t^2+n c*s^3≠0 ∧
      let Y:=twistPointT (er c) (es c) (eh c) (n c) (k c) s t
      eval Y Q≠0 ∧ a=projectiveInverse N Q Y):
    A.card ≤ 13*p^2:=by
  classical
  let G:=projectiveClear F N Q
  have hG:G.totalDegree ≤ 3:=projectiveClear_degree F hF N Q hN hQ
  have hG0:eval (0:Fin 4→ZMod p) G=0:=
    (projectiveClear_at_pole F hF N Q _ hpole).trans hB3
  let Y:=fun P:ZMod p×ZMod p×ZMod p=>
    twistPointT (er P.1) (es P.1) (eh P.1) (n P.1) (k P.1) P.2.1 P.2.2
  let f:=fun P:ZMod p×ZMod p×ZMod p=>projectiveInverse N Q (Y P)
  let B:Finset (ZMod p×ZMod p×ZMod p):=univ.filter fun P=>
    P.2.1≠0 ∧ P.2.2^2+n P.1*P.2.1^3≠0 ∧ eval (Y P) Q≠0 ∧ eval (f P) F=0
  have hB:B.card ≤ 13*(Fintype.card (ZMod p))^2:=by
    apply smooth_trace_parameter_bound G hG hG0 hsmooth er es eh hspan n k hn hk B
    · intro P hP
      exact (mem_filter.mp hP).2.1
    · intro P hP
      exact (mem_filter.mp hP).2.2.1
    · intro P hP
      change eval (Y P) G=0
      have h:eval (Y P) Q≠0:=(mem_filter.mp hP).2.2.2.1
      rw [show G=projectiveClear F N Q from rfl,projectiveClear_eval F hF N Q (Y P) h]
      rw [show eval (projectiveInverse N Q (Y P)) F=0 from (mem_filter.mp hP).2.2.2.2,mul_zero]
  have hsub:A⊆B.image f:=by
    intro a ha
    obtain ⟨c,s,t,hs,ht,hQ',he⟩:=hcover a ha
    have hfa:f (c,s,t)=a:=he.symm
    apply mem_image.mpr
    refine ⟨(c,s,t),?_,hfa⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,hs,ht,hQ',?_⟩
    change eval (f (c,s,t)) F=0
    rw [hfa]
    exact hAz a ha
  calc
    A.card ≤ (B.image f).card:=card_le_card hsub
    _ ≤ B.card:=card_image_le
    _ ≤ 13*p^2:=by simpa [ZMod.card] using hB

end TwistNewGreen68SmoothPole
end

/-! Inlined helper: Green68LineDerivativeTransfer -/
section

/-! Directional coefficient derivative of an affine-line polynomial.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset
namespace TwistNewGreen68SmoothPole
open TwistNewGreen68AlignedConicAnchor (line eval_line)
variable {K ι:Type*} [Field K] [Fintype K] [DecidableEq K]
variable [Fintype ι] [DecidableEq ι]

theorem line_coeff_one_deriv (F:MvPolynomial ι K) (x v:ι→K):
    (line F x v).coeff 1=
      ∑ i:ι,v i*MvPolynomial.eval x (MvPolynomial.pderiv i F):=by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [line]
  | add f g hf hg =>
    have h:line (f+g) x v=line f x v+line g x v:=by simp [line]
    rw [h,Polynomial.coeff_add,hf,hg]
    simp [map_add,mul_add,sum_add_distrib]
  | mul_X f k hf =>
    have h:line (f*MvPolynomial.X k) x v=line f x v*(Polynomial.C (x k)+Polynomial.C (v k)*Polynomial.X):=by
      simp [line]
    rw [h,mul_add,←mul_assoc,Polynomial.coeff_add,Polynomial.coeff_mul_C]
    have hX:(line f x v*Polynomial.C (v k)*Polynomial.X).coeff 1=
      (line f x v*Polynomial.C (v k)).coeff 0:=Polynomial.coeff_mul_X _ 0
    rw [hX,Polynomial.coeff_mul_C,Polynomial.coeff_zero_eq_eval_zero,eval_line,hf]
    simp only [zero_smul,add_zero,MvPolynomial.pderiv_mul,map_add,map_mul,MvPolynomial.eval_X,mul_add,sum_add_distrib]
    have he:∑ i:ι,v i*(MvPolynomial.eval x (MvPolynomial.pderiv i f)*x k)=
        (∑ i:ι,v i*MvPolynomial.eval x (MvPolynomial.pderiv i f))*x k:=by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hXsum:∑ i:ι,v i*(MvPolynomial.eval x f*MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.X k)))=
        MvPolynomial.eval x f*v k:=by
      rw [Finset.sum_eq_single k]
      · simp <;> ring
      · intro i hi hik
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hik)]
      · simp <;> ring
    rw [he,hXsum]

/-- At the origin the line derivative is exactly the homogeneous
linear component of a polynomial (in any characteristic). -/
theorem line_coeff_one_at_origin (G:MvPolynomial ι K) (w:ι→K):
    (line G 0 w).coeff 1=MvPolynomial.eval w (part G 1):=by
  classical
  rw [line,MvPolynomial.eval₂_eq',Polynomial.finsetSum_coeff,
    part,MvPolynomial.homogeneousComponent_apply,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Pi.zero_apply,Polynomial.C_0,zero_add,Polynomial.coeff_C_mul]
  rw [show (∏ i:ι,(Polynomial.C (w i)*Polynomial.X)^m i)=
      Polynomial.C (∏ i:ι,w i^m i)*Polynomial.X^(∑ i:ι,m i) by
    simp only [mul_pow,←map_pow,Finset.prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum]]
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Finsupp.degree_eq_sum]
  by_cases h:(∑ i:ι,m i)=1
  · simp [h,MvPolynomial.eval_monomial,Finsupp.prod_pow]
  · simp [h,Ne.symm h]

end TwistNewGreen68SmoothPole
end

/-! Inlined helper: Green68ActualPoleGradientCriterion -/
section

/-! Exact first-order reciprocal-pole transfer: the linear component of
the cleared chart is the projective gradient of the original cubic
applied to the homogeneous chart direction. The original parent
nonsingularity hypothesis then rules out the remaining singular pole
when the chart directions and pole vector span the projective ambient
space. Credit @eetswa7 with OpenAI Dot agents. -/
open Finset Polynomial
namespace TwistNewGreen68SmoothPole
open TwistNewGreen68AlignedConicAnchor (line eval_line line_degree_le)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def expansion (F:MvPolynomial (Fin 4) K) (d u:Fin 4→K) (b:K):Polynomial K:=
  line (part F 3) d u+
  Polynomial.C b*Polynomial.X*line (part F 2) d u+
  Polynomial.C (b^2)*Polynomial.X^2*line (part F 1) d u+
  Polynomial.C (b^3)*Polynomial.X^3*line (part F 0) d u

lemma expansion_degree (F:MvPolynomial (Fin 4) K) (d u:Fin 4→K) (b:K):
    (expansion F d u b).natDegree ≤ 3:=by
  unfold expansion
  have h1:(Polynomial.C b*Polynomial.X*line (part F 2) d u).natDegree ≤ 3:=
    sum_degree_bound ((natDegree_C_mul_le ..).trans (by simp)) (line_part_degree F d u 2)
  have h2:(Polynomial.C (b^2)*Polynomial.X^2*line (part F 1) d u).natDegree ≤ 3:=
    sum_degree_bound ((natDegree_C_mul_le ..).trans (by simp)) (line_part_degree F d u 1)
  have h3:(Polynomial.C (b^3)*Polynomial.X^3*line (part F 0) d u).natDegree ≤ 3:=
    sum_degree_bound ((natDegree_C_mul_le ..).trans (by simp)) (line_part_degree F d u 0)
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (line_part_degree F d u 3) h1) h2) h3

/-- First coefficient of the cleared directional expansion. -/
lemma expansion_coeff_one (F:MvPolynomial (Fin 4) K) (d u:Fin 4→K) (b:K):
    (expansion F d u b).coeff 1=
      (∑ j:Fin 4,u j*MvPolynomial.eval d (MvPolynomial.pderiv j (part F 3)))+
      b*MvPolynomial.eval d (part F 2):=by
  unfold expansion
  rw [Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add,
    line_coeff_one_deriv]
  rw [mul_assoc (Polynomial.C (b^3)),Polynomial.coeff_C_mul,coeff_X_pow_mul']
  rw [mul_assoc (Polynomial.C (b^2)),Polynomial.coeff_C_mul,coeff_X_pow_mul']
  have hx:(Polynomial.X*line (part F 2) d u).coeff 1=(line (part F 2) d u).coeff 0:=by
    exact coeff_X_mul (line (part F 2) d u) 0
  rw [mul_assoc (Polynomial.C b),Polynomial.coeff_C_mul,hx,Polynomial.coeff_zero_eq_eval_zero,eval_line]
  simp

lemma expansion_eval (F:MvPolynomial (Fin 4) K) (d u:Fin 4→K) (b t:K):
    (expansion F d u b).eval t=
      MvPolynomial.eval (d+t•u) (part F 3)+
      (b*t)*MvPolynomial.eval (d+t•u) (part F 2)+
      (b*t)^2*MvPolynomial.eval (d+t•u) (part F 1)+
      (b*t)^3*MvPolynomial.eval (d+t•u) (part F 0):=by
  simp only [expansion,eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_line]
  ring

theorem projective_gradient_direction (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (N:Fin 4→MvPolynomial (Fin 4) K) (Q:MvPolynomial (Fin 4) K)
    (hN:∀ i,(N i).totalDegree ≤ 1) (hQ:Q.totalDegree ≤ 1)
    (hq:3 < Fintype.card K) (w d u:Fin 4→K) (b:K)
    (hNline:∀ t i,MvPolynomial.eval (t•w) (N i)=d i+t*u i)
    (hQline:∀ t,MvPolynomial.eval (t•w) Q=b*t):
    MvPolynomial.eval w (part (projectiveClear F N Q) 1)=
      (∑ j:Fin 4,u j*MvPolynomial.eval d (MvPolynomial.pderiv j (part F 3)))+
      b*MvPolynomial.eval d (part F 2):=by
  let G:=projectiveClear F N Q
  have hG:G.totalDegree ≤ 3:=projectiveClear_degree F hF N Q hN hQ
  have he:line G 0 w=expansion F d u b:=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
    · intro t
      simp only [id_eq]
      rw [eval_line,zero_add,expansion_eval]
      by_cases hbt:b*t=0
      · have hden:MvPolynomial.eval (t•w) Q=0:=(hQline t).trans hbt
        change MvPolynomial.eval (t•w) (projectiveClear F N Q)=_
        rw [projectiveClear_at_pole F hF N Q _ hden]
        have heq:(fun i=>MvPolynomial.eval (t•w) (N i))=d+t•u:=by
          funext i;rw [hNline];simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rw [heq,hbt]
        simp [part]
      · have hden:MvPolynomial.eval (t•w) Q≠0:=(hQline t).symm ▸ hbt
        have hinv:projectiveInverse N Q (t•w)=(b*t)⁻¹ • (d+t•u):=by
          funext i
          unfold projectiveInverse
          rw [hNline,hQline]
          simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
          ring
        change MvPolynomial.eval (t•w) (projectiveClear F N Q)=_
        rw [projectiveClear_eval F hF N Q _ hden,hQline,hinv]
        conv_lhs=>rw [sum_parts_three F hF]
        simp only [MvPolynomial.eval_add]
        rw [hom_eval_smul _ 0 (part_homogeneous F 0),hom_eval_smul _ 1 (part_homogeneous F 1),
          hom_eval_smul _ 2 (part_homogeneous F 2),hom_eval_smul _ 3 (part_homogeneous F 3)]
        have hb0:b≠0:=(mul_ne_zero_iff.mp hbt).1
        have ht0:t≠0:=(mul_ne_zero_iff.mp hbt).2
        field_simp [hb0,ht0]
        ring
    · exact max_lt (lt_of_le_of_lt (line_degree_le G 0 w hG) hq)
        (lt_of_le_of_lt (expansion_degree F d u b) hq)
  have h:=congrArg (fun P:Polynomial K=>P.coeff 1) he
  rwa [line_coeff_one_at_origin,expansion_coeff_one] at h

end TwistNewGreen68SmoothPole
end

/-! Inlined helper: Green68AnisotropicTernaryLineCore -/
section

namespace TwistNewGreen68AnisotropicTernaryChart
open Finset MvPolynomial
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private noncomputable def line (F : MvPolynomial (ι) K) (x v : ι → K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) F

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma eval_line (F : MvPolynomial (ι) K) (x v : ι → K) (t : K) :
    (line F x v).eval t = (MvPolynomial.eval <| x + t • v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [line]
  | add f g hf hg => simp [line, MvPolynomial.eval₂_add] at hf hg ⊢; rw [hf,hg]
  | mul_X f i hf =>
    simp [line, MvPolynomial.eval₂_mul] at hf ⊢
    rw [hf]
    congr 1
    simp [mul_comm]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma linear_degree (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma linear_coeff (x v : K) : (Polynomial.C x + Polynomial.C v * Polynomial.X).coeff 1 = v := by
  simp

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_product (x v : ι → K) (m : ι →₀ ℕ) (s : Finset (ι)) :
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤ 
      ∑ i ∈ s, m i ∧
    (∏ i ∈ s, (Polynomial.C (x i) + Polynomial.C (v i)*Polynomial.X)^m i).coeff (∑ i ∈ s, m i) =
      ∏ i ∈ s, v i ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have hdeg : ((Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X)^m i).natDegree ≤ m i := by
      simpa using Polynomial.natDegree_pow_le_of_le (m i) (linear_degree (x i) (v i))
    constructor
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg ih.1)
    · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg ih.1, ih.2]
      congr 1
      simpa [linear_coeff] using
        (Polynomial.coeff_pow_of_natDegree_le (m := m i) (linear_degree (x i) (v i)))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_degree_le (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    (line F x v).natDegree ≤ 3 := by
  classical
  rw [line,MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hmdeg := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  exact (Polynomial.natDegree_C_mul_le ..).trans ((line_product x v m univ).1.trans (hmdeg.trans h))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma line_coeff_three (F : MvPolynomial (ι) K) (x v : ι → K) (h : F.totalDegree ≤ 3) :
    (line F x v).coeff 3 = MvPolynomial.eval v (MvPolynomial.homogeneousComponent 3 F) := by
  classical
  rw [line,MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff,
    MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.coeff_C_mul]
  have hmdeg := (MvPolynomial.le_totalDegree hm).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  rw [Finsupp.degree_eq_sum]
  by_cases heq : (∑ i : ι, m i) = 3
  · rw [if_pos heq]
    have hh := (line_product x v m univ).2
    rw [heq] at hh
    rw [hh]
    simp [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  · rw [if_neg heq, Polynomial.coeff_eq_zero_of_natDegree_lt]
    · simp
    · exact (line_product x v m univ).1.trans_lt (lt_of_le_of_ne hmdeg heq)



set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem anisotropic_slice_linefree (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (G : MvPolynomial (Fin 4) (ZMod p)) (hG : G.totalDegree ≤ 3)
    (P : MvPolynomial (Fin 3) (ZMod p))
    (han : ∀ a:Fin 3→ZMod p,a≠0→eval a P≠0)
    (hlead : ∀ a:Fin 3→ZMod p,eval ![0,a 0,a 1,a 2] (homogeneousComponent 3 G)=eval a P)
    (x:Fin 4→ZMod p) (a:Fin 3→ZMod p) (ha:a≠0) :
    ¬ (∀ t:ZMod p,eval (x+t • (![0,a 0,a 1,a 2]:Fin 4→ZMod p)) G=0) := by
  intro hz
  let v:Fin 4→ZMod p := ![0,a 0,a 1,a 2]
  let Q:=line G x v
  have hQ : Q.natDegree ≤ 3 := line_degree_le G x v hG
  have hcoeff : Q.coeff 3≠0 := by
    change (line G x v).coeff 3≠0
    rw [line_coeff_three G x v hG,show eval v (homogeneousComponent 3 G)=eval a P from hlead a]
    exact han a ha
  have hQzero : Q=0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
      (Function.injective_id (α:=ZMod p))
    · intro t
      exact (eval_line G x v t).trans (hz t)
    · simpa [ZMod.card] using hQ.trans_lt hp
  simp [hQzero] at hcoeff

end TwistNewGreen68AnisotropicTernaryChart

end

/-! Inlined helper: Green68TernarySecantAlgebra -/
section

namespace TwistNewGreen68TernarySecantAlgebra
open Finset MvPolynomial TwistNewGreen68AnisotropicTernaryChart
variable {K : Type*} [Field K]

theorem line_derivative_value (F : MvPolynomial (Fin 3) K)
    (x v : Fin 3→K) (t:K) :
    (line F x v).derivative.eval t =
      ∑ i:Fin 3,v i*eval (x+t•v) (pderiv i F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [line]
  | add f g hf hg =>
    simp only [line,MvPolynomial.eval₂_add,Polynomial.eval_add,map_add] at hf hg ⊢
    rw [hf,hg]
    simp [mul_add,sum_add_distrib]
  | mul_X f j hf =>
    have h:line (f*X j) x v =
        line f x v*(Polynomial.C (x j)+Polynomial.C (v j)*Polynomial.X) :=by simp [line]
    rw [h,Polynomial.derivative_mul]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.derivative_add,Polynomial.derivative_C,Polynomial.derivative_mul,
      Polynomial.derivative_X,zero_mul,mul_one,zero_add]
    rw [hf,eval_line]
    simp only [pderiv_mul,MvPolynomial.eval_add,MvPolynomial.eval_mul,MvPolynomial.eval_X,
      mul_add,sum_add_distrib]
    rw [sum_mul]
    have hs : ∑ i:Fin 3,v i*(eval (x+t•v) f * eval (x+t•v) (pderiv i (X j))) =
        eval (x+t•v) f * v j := by
      rw [sum_eq_single j]
      · simp [mul_comm]
      · intro i hi hij
        simp [pderiv_X_of_ne (Ne.symm hij)]
      · simp
    rw [←hs]
    congr 1
    rw [←sum_mul,←mul_add,sum_mul]
    apply sum_congr rfl
    intro i _
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem eval_cubic (P:Polynomial K) (hP:P.natDegree ≤ 3) (t:K) :
    P.eval t=P.coeff 3*t^3+P.coeff 2*t^2+P.coeff 1*t+P.coeff 0 :=by
  have hs:=P.as_sum_range_C_mul_X_pow' (n:=4) (by omega)
  conv_lhs=>rw [hs]
  simp [Finset.sum_range_succ]
  ring

theorem derivative_cubic_one (P:Polynomial K) (hP:P.natDegree ≤ 3) :
    P.derivative.eval 1=3*P.coeff 3+2*P.coeff 2+P.coeff 1 :=by
  have hs:=P.as_sum_range_C_mul_X_pow' (n:=4) (by omega)
  conv_lhs=>rw [hs]
  simp [Finset.sum_range_succ,Polynomial.derivative_mul]
  ring

theorem cubic_third_parameter (P:Polynomial K) (hP:P.natDegree ≤ 3)
    (h0:P.eval 0=0) (h1:P.eval 1=0) (hlead:P.coeff 3≠0)
    (ht0:P.coeff 1≠0) (ht1:P.derivative.eval 1≠0) :
    ∃ t:K,t≠0 ∧ t≠1 ∧ P.eval t=0 :=by
  have hc0:P.coeff 0=0 :=by simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  have heval:=eval_cubic P hP 1
  rw [h1,hc0] at heval
  simp at heval
  have hc2:P.coeff 2= -P.coeff 3-P.coeff 1 :=by linear_combination -heval
  let t:=P.coeff 1/P.coeff 3
  have ht : P.coeff 3*t=P.coeff 1 :=by
    dsimp [t]
    field_simp
  have hn0:t≠0 := div_ne_zero ht0 hlead
  have hn1:t≠1 :=by
    intro h
    rw [h,mul_one] at ht
    apply ht1
    rw [derivative_cubic_one P hP,hc2,←ht]
    ring
  refine ⟨t,hn0,hn1,?_⟩
  rw [eval_cubic P hP,hc0,hc2,←ht]
  ring

/-- Each non-tangent rational secant of an anisotropic-leading cubic has a
distinct rational third point, since the leading coefficient on every
nonzero direction is nonzero. -/
theorem third_point (F:MvPolynomial (Fin 3) K) (hF:F.totalDegree ≤ 3)
    (han:∀ a:Fin 3→K,a≠0→eval a (homogeneousComponent 3 F)≠0)
    (x y:Fin 3→K) (hxy:x≠y) (hx:eval x F=0) (hy:eval y F=0)
    (htx:(∑ i:Fin 3,(y i-x i)*eval x (pderiv i F))≠0)
    (hty:(∑ i:Fin 3,(x i-y i)*eval y (pderiv i F))≠0) :
    ∃ t:K,t≠0 ∧ t≠1 ∧ eval (x+t•(y-x)) F=0 :=by
  let v:=y-x
  let P:=line F x v
  have hd:P.natDegree ≤ 3 :=line_degree_le F x v hF
  have h0:P.eval 0=0 :=by rw [show P.eval 0=(line F x v).eval 0 from rfl,eval_line];simp [hx]
  have h1:P.eval 1=0 :=by
    rw [show P.eval 1=(line F x v).eval 1 from rfl,eval_line]
    simpa [v] using hy
  have hlead:P.coeff 3≠0 :=by
    rw [show P.coeff 3=(line F x v).coeff 3 from rfl,line_coeff_three F x v hF]
    exact han v (sub_ne_zero.mpr (Ne.symm hxy))
  have htx':P.coeff 1≠0 :=by
    have he:=line_derivative_value F x v 0
    simp [v,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] at he
    intro h
    apply htx
    rw [←he]
    exact h
  have hty':P.derivative.eval 1≠0 :=by
    intro h
    apply hty
    have he:=line_derivative_value F x v 1
    simp [v] at he
    have hz:(∑ i:Fin 3,(y i-x i)*eval y (pderiv i F))=0 :=he.symm.trans h
    rw [←neg_zero,←hz,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  obtain ⟨t,ht0,ht1,ht⟩:=cubic_third_parameter P hd h0 h1 hlead htx' hty'
  exact ⟨t,ht0,ht1,(eval_line F x v t).symm.trans ht⟩

/-- Two distinct singular points on an anisotropic-leading cubic are
impossible: a secant joining them has two distinct repeated roots. -/
theorem singular_unique (F:MvPolynomial (Fin 3) K) (hF:F.totalDegree ≤ 3)
    (han:∀ a:Fin 3→K,a≠0→eval a (homogeneousComponent 3 F)≠0)
    (x y:Fin 3→K) (hx:eval x F=0) (hy:eval y F=0)
    (hsx:∀ i,eval x (pderiv i F)=0) (hsy:∀ i,eval y (pderiv i F)=0) :
    x=y := by
  by_contra hxy
  let v:=y-x
  let P:=line F x v
  have hd:P.natDegree ≤ 3 :=line_degree_le F x v hF
  have h0:P.eval 0=0 :=by rw [show P.eval 0=(line F x v).eval 0 from rfl,eval_line];simp [hx]
  have h1:P.eval 1=0 :=by
    rw [show P.eval 1=(line F x v).eval 1 from rfl,eval_line]
    simpa [v] using hy
  have hlead:P.coeff 3≠0 :=by
    rw [show P.coeff 3=(line F x v).coeff 3 from rfl,line_coeff_three F x v hF]
    exact han v (sub_ne_zero.mpr (Ne.symm hxy))
  have ht0:P.coeff 1=0 :=by
    simpa [P,v,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,hsx] using line_derivative_value F x v 0
  have ht1:P.derivative.eval 1=0 :=by
    simpa [P,v,hsy] using line_derivative_value F x v 1
  have hc0:P.coeff 0=0 :=by simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  have he:=eval_cubic P hd 1
  rw [h1,hc0,ht0] at he
  simp at he
  have hd1:=derivative_cubic_one P hd
  rw [ht1,ht0] at hd1
  apply hlead
  linear_combination 2*he-hd1

end TwistNewGreen68TernarySecantAlgebra
end

/-! Inlined helper: Green68BasePlanePoleUnique -/
section

/-! Rational singular directions on the trace pencil's common projective
base plane. Anisotropy on its line t=0 forbids two singular points by a
double-root secant. Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68VaryingPole
open TwistNewGreen68SmoothPole
open TwistNewGreen68AlignedConicAnchor (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

/-- A normalized pole is singular on the common base plane. Coordinate 0
is the original trace label, and 3 is the denominator chart coordinate.
The vector is normalized by d 3=1. -/
private def BaseSingular (F:MvPolynomial (Fin 4) K) (d:Fin 4→K):Prop:=
  d 0=0 ∧ d 3=1 ∧ eval d (part F 3)=0 ∧
  ∀ u:Fin 4→K,u 0=0 → ∑ j:Fin 4,u j*eval d (pderiv j (part F 3))=0

/-- A plane cubic with anisotropic leading binary restriction can have
at most one rational singular pole. No algebraic closure/Bezout needed. -/
theorem base_singular_unique (F:MvPolynomial (Fin 4) K)
    (hq:3 < Fintype.card K)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (d e:Fin 4→K) (hd:BaseSingular F d) (he:BaseSingular F e):d=e:=by
  classical
  by_contra hne
  let G:=part F 3
  let v:=e-d
  let P:=line G d v
  let Q:=line G e (-v)
  have hv0:v 0=0:=by simp [v,hd.1,he.1]
  have hv3:v 3=0:=by simp [v,hd.2.1,he.2.1]
  have hv:v≠0:=sub_ne_zero.mpr (Ne.symm hne)
  have hpdeg:P.natDegree ≤ 3:=line_part_degree F d v 3
  have hqdeg:Q.natDegree ≤ 3:=line_part_degree F e (-v) 3
  have hp3:P.coeff 3≠0:=by
    rw [show P.coeff 3=(line (part F 3) d v).coeff 3 from rfl,line_part_top]
    exact han v hv0 hv3 hv
  have hp0:P.coeff 0=0:=by
    rw [Polynomial.coeff_zero_eq_eval_zero,show P.eval 0=(line G d v).eval 0 from rfl,eval_line]
    simpa [G] using hd.2.2.1
  have hp1:P.coeff 1=0:=line_coeff_one_deriv G d v |>.trans (hd.2.2.2 v hv0)
  have hq1:Q.coeff 1=0:=line_coeff_one_deriv G e (-v) |>.trans (he.2.2.2 (-v) (by simp [hv0]))
  have hpval:P.eval 1=0:=by
    rw [show P.eval 1=(line G d v).eval 1 from rfl,eval_line,one_smul]
    have h:d+v=e:=by dsimp [v];abel
    rw [h]
    exact he.2.2.1
  have hcoef:P.coeff 3+P.coeff 2=0:=by
    have hh:=TwistNewGreen68TernarySecantAlgebra.eval_cubic P hpdeg (1:K)
    simpa [hpval,hp0,hp1] using hh.symm
  let R:Polynomial K:=Polynomial.C (P.coeff 3)*(1-Polynomial.X)^3+
    Polynomial.C (P.coeff 2)*(1-Polynomial.X)^2
  have hD:(1-Polynomial.X:Polynomial K).natDegree ≤ 1:=Polynomial.natDegree_sub_le_of_le (p:=1) (q:=Polynomial.X) (m:=1) (n:=1) (by simp) (by simp)
  have hRdeg:R.natDegree ≤ 3:=by
    unfold R
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply (Polynomial.natDegree_C_mul_le ..).trans
      exact Polynomial.natDegree_pow_le_of_le 3 hD
    · apply (Polynomial.natDegree_C_mul_le ..).trans
      exact (Polynomial.natDegree_pow_le_of_le 2 hD).trans (by decide)
  have hQR:Q=R:=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
    · intro t
      simp only [id_eq]
      have hQ:Q.eval t=eval (e+t•(-v)) G:=eval_line G e (-v) t
      have hP:P.eval (1-t)=eval (d+(1-t)•v) G:=eval_line G d v (1-t)
      have heq:e+t•(-v)=d+(1-t)•v:=by
        funext i
        simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,v]
        ring
      rw [hQ,heq,←hP,TwistNewGreen68TernarySecantAlgebra.eval_cubic P hpdeg]
      simp [R,hp1,hp0]
    · exact max_lt (hqdeg.trans_lt hq) (hRdeg.trans_lt hq)
  have hR1:R.coeff 1= -(3:K)*P.coeff 3-2*P.coeff 2:=by
    have hexp:R=Polynomial.C (P.coeff 3+P.coeff 2)+
        Polynomial.C (-(3:K)*P.coeff 3-2*P.coeff 2)*Polynomial.X+
        Polynomial.C ((3:K)*P.coeff 3+P.coeff 2)*Polynomial.X^2-
        Polynomial.C (P.coeff 3)*Polynomial.X^3:=by
      unfold R
      simp only [map_add,map_sub,map_neg,map_mul,Polynomial.C_1,Polynomial.C_ofNat]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  rw [hQR,hR1] at hq1
  apply hp3
  linear_combination -hq1-2*hcoef

end TwistNewGreen68VaryingPole
end

/-! Inlined helper: Green68CubicAffineLineCoeffTwo -/
section

/-! Homogeneous cubic line coefficients under reversing base/direction.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial Polynomial
namespace TwistNewGreen68VaryingPole
open TwistNewGreen68SmoothPole
open TwistNewGreen68AlignedConicAnchor (line eval_line line_product)
variable {K ι:Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

/-- The formal monomial-product coefficient of degree j on an affine
line of total exponent n is the degree n-j coefficient with base and
direction swapped. Prove using reflection via polynomial coefficient
identity after homogeneity, avoiding any field-size issue. -/
lemma line_cubic_reverse_coeff (F:MvPolynomial ι K) (b d:ι→K)
    (hq:4 < Fintype.card K):
    (line (part F 3) b d).coeff 2=(line (part F 3) d b).coeff 1:=by
  classical
  let G:=part F 3
  let P:=line G b d
  let Q:=line G d b
  let R:Polynomial K:=Polynomial.C (Q.coeff 0)*Polynomial.X^3+
    Polynomial.C (Q.coeff 1)*Polynomial.X^2+
    Polynomial.C (Q.coeff 2)*Polynomial.X+Polynomial.C (Q.coeff 3)
  have hP:P.natDegree ≤ 3:=line_part_degree F b d 3
  have hQ:Q.natDegree ≤ 3:=line_part_degree F d b 3
  have hR:R.natDegree ≤ 3:=by
    unfold R
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · exact (natDegree_C_mul_le ..).trans (by simp)
        · exact (natDegree_C_mul_le ..).trans (by norm_num)
      · exact (natDegree_C_mul_le ..).trans (by simp)
    · simp
  have hPR:P=R:=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
    · intro t
      simp only [id_eq]
      by_cases ht:t=0
      · subst t
        have hh:Q.coeff 3=MvPolynomial.eval b G:=line_part_top F d b 3
        rw [show P.eval 0=(line G b d).eval 0 from rfl,eval_line,zero_smul,add_zero]
        simp [R,hh]
      · have he:b+t•d=t•(d+t⁻¹•b):=by
          funext i
          simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
          field_simp [ht]
          ring
        rw [show P.eval t=(line G b d).eval t from rfl,eval_line,he,
          hom_eval_smul _ 3 (part_homogeneous F 3),←eval_line]
        change t^3*Q.eval t⁻¹=R.eval t
        rw [TwistNewGreen68TernarySecantAlgebra.eval_cubic Q hQ]
        simp only [R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
        field_simp [ht]
        ring
    · exact max_lt (hP.trans_lt (by omega)) (hR.trans_lt (by omega))
  change P.coeff 2=Q.coeff 1
  rw [hPR]
  change R.coeff 2=Q.coeff 1
  unfold R
  simp [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]

/-- Coefficient of t² along any affine line is the quadratic
homogeneous value in its direction plus the directional derivative
of the homogeneous cubic at that direction. -/
theorem affine_line_coeff_two (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (b d:ι→K) (hq:4 < Fintype.card K):
    (line F b d).coeff 2=
      MvPolynomial.eval d (part F 2)+
      ∑ j:ι,b j*MvPolynomial.eval d (MvPolynomial.pderiv j (part F 3)):=by
  conv_lhs=>rw [sum_parts_three F hF]
  have hAdd(G H:MvPolynomial ι K):line (G+H) b d=line G b d+line H b d:=by simp [line]
  rw [hAdd,hAdd,hAdd,Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_add]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((line_part_degree F b d 0).trans_lt (by decide:0 < 2)),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((line_part_degree F b d 1).trans_lt (by decide:1 < 2)),
      zero_add,zero_add,line_part_top,line_cubic_reverse_coeff F b d hq,line_coeff_one_deriv]

end TwistNewGreen68VaryingPole
end

/-! Inlined helper: Green68VaryingPoleGradientUnique -/
section

/-! A projective trace hyperplane tangent at an arbitrary rational
point of its base at infinity is unique under the original global
nonsingularity and binary anisotropy hypotheses. Credit @eetswa7
with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68VaryingPole
open TwistNewGreen68SmoothPole
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The projective gradient annihilates the pencil hyperplane
whose affine trace is c. This is independent of choice of basis. -/
private def PoleTangent (F:MvPolynomial (Fin 4) K) (c:K) (d:Fin 4→K):Prop:=
  d≠0 ∧ d 0=0 ∧ eval d (part F 3)=0 ∧
  ∀ (β:K) (u:Fin 4→K),u 0=c*β→
    (∑ j:Fin 4,u j*eval d (pderiv j (part F 3)))+β*eval d (part F 2)=0

lemma pole_normalized (F:MvPolynomial (Fin 4) K) (c:K) (d:Fin 4→K)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (hd:PoleTangent F c d):
    ∃ e:Fin 4→K,BaseSingular F e ∧ PoleTangent F c e:=by
  classical
  have hd3:d 3≠0:=by
    intro h
    exact (han d hd.2.1 h hd.1) hd.2.2.1
  let a:K:=(d 3)⁻¹
  let e:Fin 4→K:=a•d
  have ha:a≠0:=inv_ne_zero hd3
  have he0:e 0=0:=by simp [e,hd.2.1]
  have he3:e 3=1:=by simp [e,a,Pi.smul_apply,smul_eq_mul,hd3]
  have hen:e≠0:=by intro h;have hh:=congrFun h 3;simp [he3] at hh
  have heF:eval e (part F 3)=0:=by
    rw [show e=a•d from rfl,hom_eval_smul _ 3 (part_homogeneous F 3),hd.2.2.1,mul_zero]
  have hegrad(j:Fin 4):eval e (pderiv j (part F 3))=
      a^2*eval d (pderiv j (part F 3)):=by
    exact hom_eval_smul _ 2 (by simpa using (part_homogeneous F 3).pderiv (i:=j)) a d
  have heF2:eval e (part F 2)=a^2*eval d (part F 2):=
    hom_eval_smul _ 2 (part_homogeneous F 2) a d
  have htan:∀ (β:K) (u:Fin 4→K),u 0=c*β→
      (∑ j:Fin 4,u j*eval e (pderiv j (part F 3)))+β*eval e (part F 2)=0:=by
    intro β u hu
    simp only [hegrad,heF2]
    have hh:=congrArg (fun x:K=>a^2*x) (hd.2.2.2 β u hu)
    rw [mul_add,mul_sum,mul_zero] at hh
    convert hh using 1
    · congr 1
      · apply sum_congr rfl;intro j _;ring
      · ring
  refine ⟨e,⟨he0,he3,heF,?_⟩,⟨hen,he0,heF,htan⟩⟩
  intro u hu
  simpa using htan 0 u (by simpa using hu)

theorem tangent_trace_unique (F:MvPolynomial (Fin 4) K)
    (hq:3 < Fintype.card K)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (hparent:¬∃ v:Fin 4→K,v≠0 ∧ eval v (part F 3)=0 ∧
      (∀ j,eval v (pderiv j (part F 3))=0) ∧ eval v (part F 2)=0)
    (c c':K) (d d':Fin 4→K) (hd:PoleTangent F c d) (hd':PoleTangent F c' d'):
    c=c':=by
  classical
  obtain ⟨e,he,hEc⟩:=pole_normalized F c d han hd
  obtain ⟨e',he',hEc'⟩:=pole_normalized F c' d' han hd'
  have hEE:=base_singular_unique F hq han e e' he he'
  subst e'
  by_contra hcc
  let δ:=fun j:Fin 4=>eval e (pderiv j (part F 3))
  have hgrad1:(c*δ 0)+eval e (part F 2)=0:=by
    have h:=hEc.2.2.2 1 (Pi.single 0 c) (by simp)
    simpa [δ,Pi.single_apply] using h
  have hgrad2:(c'*δ 0)+eval e (part F 2)=0:=by
    have h:=hEc'.2.2.2 1 (Pi.single 0 c') (by simp)
    simpa [δ,Pi.single_apply] using h
  have hprod:(c-c')*δ 0=0:=by linear_combination hgrad1-hgrad2
  have hδ0:δ 0=0:=(mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hcc)
  have hF2:eval e (part F 2)=0:=by simpa [hδ0] using hgrad1
  have hδ:∀ j:Fin 4,δ j=0:=by
    intro j
    by_cases hj:j=0
    · rwa [hj]
    · have h:=he.2.2.2 (Pi.single j 1) (by simp [Pi.single_apply,hj,Ne.symm hj])
      simpa [δ,Pi.single_apply] using h
  exact hparent ⟨e,hEc.1,hEc.2.2.1,hδ,hF2⟩

end TwistNewGreen68VaryingPole
end

/-! Inlined helper: Green68ActualTraceSectionInfinity -/
section

/-! Actual trace slice singularity at infinity implies tangent pole
on the original carrier. No twist template or cap assumption.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68VaryingPole
open TwistNewGreen68SmoothPole
open TwistNewGreen68AlignedConicAnchor (line eval_line)
variable {K ι:Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

theorem line_coeff_origin (G:MvPolynomial ι K) (w:ι→K) (j:ℕ):
    (line G 0 w).coeff j=eval w (part G j):=by
  classical
  rw [line,MvPolynomial.eval₂_eq',Polynomial.finsetSum_coeff,
    part,MvPolynomial.homogeneousComponent_apply,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Pi.zero_apply,Polynomial.C_0,zero_add,Polynomial.coeff_C_mul]
  rw [show (∏ i:ι,(Polynomial.C (w i)*Polynomial.X)^m i)=
      Polynomial.C (∏ i:ι,w i^m i)*Polynomial.X^(∑ i:ι,m i) by
    simp only [mul_pow,←map_pow,Finset.prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum]]
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Finsupp.degree_eq_sum]
  by_cases h:(∑ i:ι,m i)=j
  · simp [h,MvPolynomial.eval_monomial,Finsupp.prod_pow]
  · simp [h,Ne.symm h]

private noncomputable def sectionNum (c:K):Fin 4→MvPolynomial (Fin 3) K:=
  Fin.cons (MvPolynomial.C c) MvPolynomial.X

private noncomputable def traceSection (F:MvPolynomial (Fin 4) K) (c:K):MvPolynomial (Fin 3) K:=
  projectiveClear F (sectionNum c) 1

lemma section_degree (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (c:K):
    (traceSection F c).totalDegree ≤ 3:=by
  apply projectiveClear_degree F hF
  · intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [sectionNum]
    · simp [sectionNum]
  · simp

lemma section_eval (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (c:K) (x:Fin 3→K):
    eval x (traceSection F c)=eval (Fin.cons c x) F:=by
  unfold traceSection
  rw [projectiveClear_eval F hF _ _ _ (by simp)]
  simp only [map_one,one_pow,one_mul]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [sectionNum,projectiveInverse]
  · simp [sectionNum,projectiveInverse]

lemma section_line_eq (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (c:K) (x:Fin 3→K)
    (hq:3 < Fintype.card K):
    line (traceSection F c) 0 x=line F (Fin.cons c 0) (Fin.cons 0 x):=by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
  · intro t
    simp only [id_eq,eval_line,zero_add,section_eval F hF]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [Pi.add_apply,Pi.smul_apply]
  · exact max_lt ((line_degree_general _ _ _ _ (section_degree F hF c)).trans_lt hq)
      ((line_degree_general _ _ _ _ hF).trans_lt hq)

lemma section_top (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (c:K) (x:Fin 3→K)
    (hq:3 < Fintype.card K):
    eval x (part (traceSection F c) 3)=eval (Fin.cons 0 x) (part F 3):=by
  rw [←line_coeff_origin,section_line_eq F hF c x hq,line_coeff_general _ _ _ 3 hF]
  rfl

lemma section_quad (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (c:K) (x:Fin 3→K)
    (hq:4 < Fintype.card K):
    eval x (part (traceSection F c) 2)=eval (Fin.cons 0 x) (part F 2)+
      c*eval (Fin.cons 0 x) (pderiv 0 (part F 3)):=by
  rw [←line_coeff_origin,section_line_eq F hF c x (by omega),affine_line_coeff_two F hF _ _ hq]
  congr 1
  rw [Fin.sum_univ_succ]
  simp

lemma section_top_directional (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (c:K)
    (x v:Fin 3→K) (hq:3 < Fintype.card K):
    (∑ i:Fin 3,v i*eval x (pderiv i (part (traceSection F c) 3)))=
    ∑ i:Fin 4,(Fin.cons (0:K) v :Fin 4→K) i*eval (Fin.cons 0 x) (pderiv i (part F 3)):=by
  rw [←line_coeff_one_deriv,←line_coeff_one_deriv]
  congr 1
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
  · intro t
    simp only [id_eq,eval_line,section_top F hF c _ hq]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [Pi.add_apply,Pi.smul_apply]
  · exact max_lt ((line_part_degree (traceSection F c) x v 3).trans_lt hq)
      ((line_part_degree F (Fin.cons 0 x) (Fin.cons 0 v) 3).trans_lt hq)

/-- Exact actual projective section singularity predicate. -/
private def SectionInfinitySingular (F:MvPolynomial (Fin 4) K) (c:K):Prop:=
  ∃ x:Fin 3→K,x≠0 ∧ eval x (part (traceSection F c) 3)=0 ∧
    (∀ j,eval x (pderiv j (part (traceSection F c) 3))=0) ∧
    eval x (part (traceSection F c) 2)=0

theorem actual_section_singular_tangent (F:MvPolynomial (Fin 4) K)
    (hF:F.totalDegree ≤ 3) (hq:4 < Fintype.card K) (c:K)
    (hs:SectionInfinitySingular F c):∃ d:Fin 4→K,PoleTangent F c d:=by
  classical
  obtain ⟨x,hx,hx3,hgrad,hx2⟩:=hs
  let d:Fin 4→K:=Fin.cons 0 x
  have hd:d≠0:=by intro he;apply hx;have hh:=congrArg Fin.tail he;exact hh
  have hd0:d 0=0:=rfl
  have hd3:eval d (part F 3)=0:=(section_top F hF c x (by omega)).symm.trans hx3
  have hlin:eval d (part F 2)+c*eval d (pderiv 0 (part F 3))=0:=
    (section_quad F hF c x hq).symm.trans hx2
  have hbase(v:Fin 3→K):∑ i:Fin 4,(Fin.cons (0:K) v :Fin 4→K) i*eval d (pderiv i (part F 3))=0:=by
    have he:=section_top_directional F hF c x v (by omega)
    simp [hgrad] at he
    exact he.symm
  refine ⟨d,hd,hd0,hd3,?_⟩
  intro β u hu
  let v:=Fin.tail u
  have he:u=Fin.cons (c*β) v:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact hu
    · rfl
  have hb:=hbase v
  rw [Fin.sum_univ_succ] at hb
  simp at hb
  rw [he,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [hb,add_zero]
  linear_combination β*hlin

theorem at_most_one_actual_singular_trace (F:MvPolynomial (Fin 4) K)
    (hF:F.totalDegree ≤ 3) (hq:4 < Fintype.card K)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (hparent:¬∃ v:Fin 4→K,v≠0 ∧ eval v (part F 3)=0 ∧
      (∀ j,eval v (pderiv j (part F 3))=0) ∧ eval v (part F 2)=0):
    ∀ c c':K,SectionInfinitySingular F c→SectionInfinitySingular F c'→c=c':=by
  intro c c' hc hc'
  obtain ⟨d,hd⟩:=actual_section_singular_tangent F hF hq c hc
  obtain ⟨d',hd'⟩:=actual_section_singular_tangent F hF hq c' hc'
  exact tangent_trace_unique F (by omega) han hparent c c' d d' hd hd'

end TwistNewGreen68VaryingPole
end

/-! Inlined helper: Green68ProjectiveNonsingularCore -/
section

/-! Generic chart preservation using only actual affine evaluation
identity, degree bounds and first/second line coefficients. Credit
@eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68ChartNonsingular
open TwistNewGreen68SmoothPole TwistNewGreen68VaryingPole
open TwistNewGreen68AlignedConicAnchor (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem projective_chart_nonsingular_core
    (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3)
    (G:MvPolynomial (Fin 4) K) (hG:G.totalDegree ≤ 3)
    (hq:4 < Fintype.card K)
    (hn:∀ y:Fin 5→K,y≠0→eval y F=0→∃ j,eval y (pderiv j F)≠0)
    (U:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (hEval:∀ x:Fin 4→K,eval x G=eval (U (Fin.cons 1 x)) F):
    (¬∃ x:Fin 4→K,eval x G=0∧∀ j,eval x (pderiv j G)=0) ∧
    (¬∃ d:Fin 4→K,d≠0∧eval d (part G 3)=0∧
      (∀ j,eval d (pderiv j (part G 3))=0)∧eval d (part G 2)=0):=by
  classical
  have hline(x v:Fin 4→K):line G x v=line F (U (Fin.cons 1 x)) (U (Fin.cons 0 v)):=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
    · intro t
      simp only [id_eq,eval_line,hEval]
      have he:Fin.cons 1 (x+t•v)=Fin.cons 1 x+t•Fin.cons 0 v:=by
        funext i
        refine Fin.cases ?_ (fun j=>?_) i <;> simp [Pi.add_apply,Pi.smul_apply]
      rw [he,map_add,map_smul]
    · exact max_lt ((line_degree_general _ _ _ _ hG).trans_lt (by omega))
        ((line_degree_general _ _ _ _ hF.totalDegree_le).trans_lt (by omega))
  have hTop(v:Fin 4→K):eval v (part G 3)=eval (U (Fin.cons 0 v)) F:=by
    rw [←line_coeff_origin,hline,line_coeff_general _ _ _ 3 hF.totalDegree_le,
      homogeneousComponent_eq_self hF]
  have hspan (y:Fin 5→K) (x:Fin 4→K)
      (hhead:(∑ i:Fin 5,U (Fin.cons 1 x) i*eval y (pderiv i F))=0)
      (htail:∀ v:Fin 4→K,∑ i:Fin 5,U (Fin.cons 0 v) i*eval y (pderiv i F)=0):
      ∀ j,eval y (pderiv j F)=0:=by
    intro j
    let z:=U.symm (Pi.single j 1)
    let a:=z 0
    let v:=Fin.tail z-a•x
    have he:z=a•Fin.cons 1 x+Fin.cons 0 v:=by
      funext i
      refine Fin.cases ?_ (fun k=>?_) i
      · simp [a,Pi.add_apply,Pi.smul_apply]
      · simp [v,Fin.tail,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    have heU: (Pi.single j 1:Fin 5→K)=a•U (Fin.cons 1 x)+U (Fin.cons 0 v):=by
      rw [←map_smul,←map_add,←he]
      simp [z]
    have hz:∑ i:Fin 5,(Pi.single j (1:K):Fin 5→K) i*eval y (pderiv i F)=0:=by
      rw [heU]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib]
      have hA:∑ i:Fin 5,a*U (Fin.cons 1 x) i*eval y (pderiv i F)=
          a*(∑ i:Fin 5,U (Fin.cons 1 x) i*eval y (pderiv i F)):=by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      rw [hA,hhead,htail v,mul_zero,add_zero]
    simpa [Pi.single_apply] using hz
  constructor
  · rintro ⟨x,hxz,hxg⟩
    let y:=U (Fin.cons 1 x)
    have hyn:y≠0:=by
      intro h
      have he:Fin.cons 1 x=0:=U.injective (by simpa [y] using h)
      have hh:=congrFun he 0
      simp at hh
    have hyz:eval y F=0:=(hEval x).symm.trans hxz
    obtain ⟨j,hj⟩:=hn y hyn hyz
    apply hj
    apply hspan y x
    · have he:=congrArg (eval y) hF.sum_X_mul_pderiv
      simpa [y,hyz] using he
    · intro v
      have he:=congrArg (fun P:Polynomial K=>P.coeff 1) (hline x v)
      rw [line_coeff_one_deriv,line_coeff_one_deriv] at he
      simpa [hxg,y] using he.symm
  · rintro ⟨d,hd,hz,hgrad,h2⟩
    let y:=U (Fin.cons 0 d)
    have hyn:y≠0:=by
      intro h
      have he:Fin.cons 0 d=0:=U.injective (by simpa [y] using h)
      exact hd (congrArg Fin.tail he)
    have hyz:eval y F=0:=(hTop d).symm.trans hz
    obtain ⟨j,hj⟩:=hn y hyn hyz
    apply hj
    apply hspan y 0
    · have he:=congrArg (fun P:Polynomial K=>P.coeff 2) (hline 0 d)
      rw [line_coeff_origin,affine_line_coeff_two F hF.totalDegree_le _ _ hq] at he
      have hPart2:part F 2=0:=by rw [show part F 2=homogeneousComponent 2 F from rfl,homogeneousComponent_of_mem hF]; simp
      have hPart3:part F 3=F:=homogeneousComponent_eq_self hF
      rw [h2,hPart2,hPart3,map_zero,zero_add] at he
      exact he.symm
    · intro v
      have he:line (part G 3) d v=line F y (U (Fin.cons 0 v)):=by
        apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
        · intro t
          simp only [id_eq,eval_line,hTop]
          have hV:Fin.cons 0 (d+t•v)=Fin.cons 0 d+t•Fin.cons 0 v:=by
            funext i;refine Fin.cases ?_ (fun k=>?_) i <;> simp [Pi.add_apply,Pi.smul_apply]
          rw [hV,map_add,map_smul]
        · exact max_lt ((line_part_degree G d v 3).trans_lt (by omega))
            ((line_degree_general _ _ _ _ hF.totalDegree_le).trans_lt (by omega))
      have hh:=congrArg (fun P:Polynomial K=>P.coeff 1) he
      rw [line_coeff_one_deriv,line_coeff_one_deriv] at hh
      simpa [hgrad] using hh.symm

end TwistNewGreen68ChartNonsingular
end

/-! Inlined helper: Green68ExactAffineChartNonsingular -/
section

/-! Use exactly the affine numerator and bind₁ chart polynomial of
TwistNewGreen68AnisotropicTernaryChart. Avoid loading heavyweight orbit proof
just to transfer rational projective nonsingularity. The local
`affineForm` definition is definitionally identical to that module's.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68ChartNonsingular
open TwistNewGreen68SmoothPole
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def affineForm (U:(Fin 5→K)≃ₗ[K](Fin 5→K)) (j:Fin 5) :
    MvPolynomial (Fin 4) K :=
  C (U (Pi.single 0 1) j) +
    ∑ k:Fin 4,C (U (Pi.single k.succ 1) j)*X k

lemma affineForm_degree (U:(Fin 5→K)≃ₗ[K](Fin 5→K)) (j:Fin 5):
    (affineForm U j).totalDegree ≤ 1:=by
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) ?_
  apply totalDegree_finsetSum_le
  intro k hk
  exact (totalDegree_mul _ _).trans (by simp)

lemma affineForm_eval (U:(Fin 5→K)≃ₗ[K](Fin 5→K)) (x:Fin 4→K) (j:Fin 5):
    eval x (affineForm U j)=U (Fin.cons 1 x) j:=by
  classical
  let z:Fin 5→K:=Fin.cons 1 x
  have hz:∑ k:Fin 5,z k•(Pi.single k 1:Fin 5→K)=z:=by
    funext l
    rw [Finset.sum_apply,Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · simp
  change eval x (affineForm U j)=U z j
  conv_rhs=>rw [←hz,map_sum,Fin.sum_univ_succ]
  simp [affineForm,z,mul_comm]

lemma chart_bind_as_clear (F:MvPolynomial (Fin 5) K)
    (U:(Fin 5→K)≃ₗ[K](Fin 5→K)):
    bind₁ (affineForm U) F=projectiveClear F (affineForm U) 1:=by
  classical
  change eval₂ C (affineForm U) F=_
  rw [MvPolynomial.eval₂_eq',projectiveClear]
  simp

theorem exact_affine_chart_nonsingular
    (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3)
    (hq:4 < Fintype.card K)
    (hn:∀ y:Fin 5→K,y≠0→eval y F=0→∃ j,eval y (pderiv j F)≠0)
    (U:(Fin 5→K)≃ₗ[K](Fin 5→K)):
    let G:=bind₁ (affineForm U) F
    (¬∃ x:Fin 4→K,eval x G=0∧∀ j,eval x (pderiv j G)=0) ∧
    (¬∃ d:Fin 4→K,d≠0∧eval d (part G 3)=0∧
      (∀ j,eval d (pderiv j (part G 3))=0)∧eval d (part G 2)=0):=by
  dsimp only
  let G:=bind₁ (affineForm U) F
  have hG:G.totalDegree ≤ 3:=by
    rw [show G=bind₁ (affineForm U) F from rfl,chart_bind_as_clear]
    exact projectiveClear_degree F hF.totalDegree_le _ _ (affineForm_degree U) (by simp)
  have hEval(x:Fin 4→K):eval x G=eval (U (Fin.cons 1 x)) F:=by
    rw [show G=bind₁ (affineForm U) F from rfl]
    change eval₂Hom (RingHom.id K) x (bind₁ (affineForm U) F)=_
    rw [eval₂Hom_bind₁]
    change eval (fun j=>eval x (affineForm U j)) F=_
    simp_rw [affineForm_eval]
  exact projective_chart_nonsingular_core F hF G hG hq hn U hEval

end TwistNewGreen68ChartNonsingular
end

/-! Inlined helper: Green68TraceChartTangentTransfer -/
section

/-! Full projective linear chart tangent transfer for one trace layer.
The invertible normalization may depend arbitrarily on c. Credit
@eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68VaryingPole
open TwistNewGreen68SmoothPole
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The normalized 3-dimensional affine slice is y₀=0.
The homogeneous chart maps it onto original x₀=c·x∞. -/
private def MapsTrace (L:(Fin 5→K)≃ₗ[K](Fin 5→K)) (c:K):Prop:=
  ∀ z:Fin 5→K,(L z) 1=c*(L z) 0 ↔ z 1=0

theorem trace_chart_pole_tangent
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (N:Fin 4→MvPolynomial (Fin 4) K) (Q:MvPolynomial (Fin 4) K)
    (hN:∀ i,(N i).totalDegree ≤ 1) (hQ:Q.totalDegree ≤ 1) (hq:3 < Fintype.card K)
    (L:(Fin 5→K)≃ₗ[K](Fin 5→K)) (c:K) (htrace:MapsTrace L c)
    (hchart:∀ y:Fin 4→K,Fin.cons (eval y Q) (fun i=>eval y (N i))=L (Fin.cons 1 y))
    (hpole:eval (0:Fin 4→K) Q=0)
    (hzero:eval (0:Fin 4→K) (projectiveClear F N Q)=0)
    (hgrad:∀ w:Fin 4→K,w 0=0→eval w (part (projectiveClear F N Q) 1)=0):
    PoleTangent F c (Fin.tail (L (Fin.cons 1 (0:Fin 4→K)))):=by
  classical
  let d:=Fin.tail (L (Fin.cons 1 (0:Fin 4→K)))
  let U:=fun w:Fin 4→K=>Fin.tail (L (Fin.cons 0 w))
  let b:=fun w:Fin 4→K=>(L (Fin.cons 0 w)) 0
  have hh:=hchart 0
  have hhpole:(L (Fin.cons 1 (0:Fin 4→K))) 0=0:=by rw [←hh];exact hpole
  have hdn:d=(fun i=>eval (0:Fin 4→K) (N i)):=by dsimp [d];rw [←hh];rfl
  have hd0:d 0=0:=by
    have hh' := (htrace (Fin.cons 1 (0:Fin 4→K))).2 (by simp)
    simpa [d,Fin.tail,hhpole] using hh'
  have hd:d≠0:=by
    intro he
    have hz:L (Fin.cons 1 (0:Fin 4→K))=0:=by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact hhpole
      · exact congrFun he j
    have hhh:L (Fin.cons 1 (0:Fin 4→K))=L 0:=by simpa using hz
    have hh0:=congrFun (L.injective hhh) 0
    exact (one_ne_zero : (1:K)≠0) (by simpa using hh0)
  have hF3:eval d (part F 3)=0:=by
    rw [hdn]
    exact (projectiveClear_at_pole F hF N Q _ hpole).symm.trans hzero
  have hEuler:∑ j:Fin 4,d j*eval d (pderiv j (part F 3))=0:=by
    have e:=congrArg (eval d) ((part_homogeneous F 3).sum_X_mul_pderiv)
    simpa [hF3] using e
  have hline(w:Fin 4→K)(t:K):
      L (Fin.cons 1 (t•w))=L (Fin.cons 1 (0:Fin 4→K))+t•L (Fin.cons 0 w):=by
    rw [←map_smul,←map_add]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [Pi.add_apply,Pi.smul_apply]
  have hNline(w:Fin 4→K)(t:K)(i:Fin 4):eval (t•w) (N i)=d i+t*U w i:=by
    have he:=congrFun ((hchart (t•w)).trans (hline w t)) i.succ
    simpa [d,U,Fin.tail,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using he
  have hQline(w:Fin 4→K)(t:K):eval (t•w) Q=b w*t:=by
    have he:=congrFun ((hchart (t•w)).trans (hline w t)) 0
    simpa [b,hhpole,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using he
  refine ⟨hd,hd0,hF3,?_⟩
  intro β u hu
  let z:=L.symm (Fin.cons β u)
  let w:=Fin.tail z
  let a:=z 0
  have hz1:z 1=0:=by
    apply (htrace z).1
    simpa [z] using hu
  have hw0:w 0=0:=by exact hz1
  have he:z=Fin.cons 0 w+a•Fin.cons 1 (0:Fin 4→K):=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [a]
    · simp [w,Fin.tail]
  have hL:Fin.cons β u=L (Fin.cons 0 w)+a•L (Fin.cons 1 (0:Fin 4→K)):=by
    rw [←map_smul,←map_add,←he]
    simp [z]
  have hb:b w=β:=by
    have e:=congrFun hL 0
    simpa [b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hhpole] using e.symm
  have hu':u=U w+a•d:=by
    funext j
    have e:=congrFun hL j.succ
    simpa [d,U,Fin.tail,Pi.add_apply,Pi.smul_apply] using e
  have hegrad:=projective_gradient_direction F hF N Q hN hQ hq w d (U w) (b w) (hNline w) (hQline w)
  rw [hgrad w hw0] at hegrad
  rw [hu',←hb]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib]
  have heSum:∑ j:Fin 4,a*d j*eval d (pderiv j (part F 3))=
      a*(∑ j:Fin 4,d j*eval d (pderiv j (part F 3))):=by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [heSum,hEuler,mul_zero,add_zero]
  exact hegrad.symm

end TwistNewGreen68VaryingPole
end

/-! Inlined helper: Green68HeavyConicPoleZero -/
section

/-! A heavy conic also forces its reciprocal pole onto the cubic,
without assuming the pole value vanishes. Credit @eetswa7 with
OpenAI Dot agents. -/
open Finset Polynomial
namespace TwistNewGreen68VaryingPole
open TwistNewGreen68SmoothPole
variable {K ι:Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

private noncomputable def conicFull (F:MvPolynomial ι K) (v u:ι→K) (a c:K):Polynomial K:=
  Polynomial.C (MvPolynomial.eval (0:ι→K) F)*(conicQ c)^3+conicP F v u a c

lemma conicFull_degree (F:MvPolynomial ι K) (v u:ι→K) (a c:K):
    (conicFull F v u a c).natDegree ≤ 6:=by
  unfold conicFull
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le ..).trans (by simpa using natDegree_pow_le_of_le 3 (conicQ_degree c))
  · exact (conicP_degree F v u a c).trans (by decide)

lemma conicFull_top (F:MvPolynomial ι K) (v u:ι→K) (a c:K):
    (conicFull F v u a c).coeff 6=MvPolynomial.eval (0:ι→K) F:=by
  unfold conicFull
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt ((conicP_degree F v u a c).trans_lt (by decide:5 < 6)),
    add_zero,coeff_C_mul]
  have ht:((conicQ c)^3).coeff 6=1:=by
    simpa [conicQ_top] using (coeff_pow_of_natDegree_le (m:=3) (conicQ_degree c))
  rw [ht,mul_one]

lemma conicFull_eval (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (v u:ι→K) (a c t:K) (hd:t^2+c≠0):
    (conicFull F v u a c).eval t=(t^2+c)^3*MvPolynomial.eval (curveT v u a c t) F:=by
  conv_rhs=>rw [sum_parts_three F hF]
  simp only [MvPolynomial.eval_add]
  rw [curveT,hom_eval_smul _ 0 (part_homogeneous F 0),hom_eval_smul _ 1 (part_homogeneous F 1),
      hom_eval_smul _ 2 (part_homogeneous F 2),hom_eval_smul _ 3 (part_homogeneous F 3)]
  have hz:MvPolynomial.eval (v+t•u) (part F 0)=MvPolynomial.eval (0:ι→K) F:=by
    rw [part,MvPolynomial.homogeneousComponent_zero,MvPolynomial.eval_C,MvPolynomial.eval_zero]
    rfl
  simp only [hz,conicFull,conicP,eval_add,eval_mul,eval_C,eval_pow,conicQ,eval_X,
    TwistNewGreen68AlignedConicAnchor.eval_line]
  field_simp [hd]
  <;> ring

theorem heavy_conic_pole_zero (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (v u:ι→K) (a c:K) (T:Finset K) (ht:6 < T.card)
    (hden:∀ t∈T,t^2+c≠0)
    (hz:∀ t∈T,MvPolynomial.eval (curveT v u a c t) F=0):
    MvPolynomial.eval (0:ι→K) F=0:=by
  classical
  let P:=conicFull F v u a c
  have hP:P=0:=by
    by_contra hne
    have hs:T⊆P.roots.toFinset:=by
      intro t ht'
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hne).mpr
      change P.eval t=0
      rw [show P=conicFull F v u a c from rfl,conicFull_eval F hF v u a c t (hden t ht'),hz t ht',mul_zero]
    have hb:T.card ≤ 6:=(card_le_card hs).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (conicFull_degree F v u a c)))
    omega
  have hh:=conicFull_top F v u a c
  change P.coeff 6=_ at hh
  rw [hP,Polynomial.coeff_zero] at hh
  exact hh.symm

end TwistNewGreen68VaryingPole
end

/-! Inlined helper: Green68VaryingTracePoleBound -/
section

/-! A genuinely independently varying reciprocal chart across trace
layers: anisotropy on the common infinity line plus the original
projective nonsingularity allow at most one heavy layer, with no
common-pole or common-chart hypothesis. Credit @eetswa7 with OpenAI
Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68VaryingPole
open TwistNewGreen68SmoothPole
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

/-- A heavy layer produces an original projective tangent pole. -/
theorem heavy_varying_layer_tangent
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (hq:3 < Fintype.card K)
    (c:K)
    (N:Fin 4→MvPolynomial (Fin 4) K) (Q:MvPolynomial (Fin 4) K)
    (hN:∀ i,(N i).totalDegree ≤ 1) (hQ:Q.totalDegree ≤ 1)
    (L:(Fin 5→K)≃ₗ[K](Fin 5→K)) (htrace:MapsTrace L c)
    (hchart:∀ y:Fin 4→K,Fin.cons (eval y Q) (fun i=>eval y (N i))=L (Fin.cons 1 y))
    (hpole:eval (0:Fin 4→K) Q=0)
    (er es eh:Fin 4→K) (hspan:spansLayer 0 er es eh)
    (n k:K) (hn:n≠0) (hk:k≠0)
    (B:Finset (K×K×K)) (hc:c∈heavyC B)
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n*P.2.1^3≠0 ∨ P.1≠c)
    (hz:∀ P∈B,P.1=c→eval (twistPointT er es eh n k P.2.1 P.2.2)
      (projectiveClear F N Q)=0):
    PoleTangent F c (Fin.tail (L (Fin.cons 1 (0:Fin 4→K)))):=by
  classical
  let G:=projectiveClear F N Q
  have hG:G.totalDegree ≤ 3:=projectiveClear_degree F hF N Q hN hQ
  have hhc:6 < (heavyS B c).card:=(mem_filter.mp hc).2
  have hnonzero(s:K)(hs:s∈heavyS B c):s≠0:=by
    have ht:6 < (layerParams B c s).card:=(mem_filter.mp hs).2
    obtain ⟨t,ht'⟩:=card_pos.mp (by omega:0 < (layerParams B c s).card)
    obtain ⟨P,hP,_⟩:=mem_image.mp ht'
    obtain ⟨hPB,_,he⟩:=mem_filter.mp hP
    exact he ▸ hS P hPB
  have hheavy(s:K)(hs:s∈heavyS B c):HeavyLabel G er es eh n k s:=by
    refine ⟨layerParams B c s,(mem_filter.mp hs).2,?_,?_⟩
    · intro t ht
      obtain ⟨P,hP,rfl⟩:=mem_image.mp ht
      obtain ⟨hPB,hc',hs'⟩:=mem_filter.mp hP
      rw [←hs']
      exact (hden P hPB).resolve_right (by simp [hc'])
    · intro t ht
      obtain ⟨P,hP,rfl⟩:=mem_image.mp ht
      obtain ⟨hPB,hc',hs'⟩:=mem_filter.mp hP
      rw [←hs']
      exact hz P hPB hc'
  obtain ⟨s,hs⟩:=card_pos.mp (by omega:0 < (heavyS B c).card)
  obtain ⟨T,hT,hTd,hTZ⟩:=hheavy s hs
  have hG0:eval (0:Fin 4→K) G=0:=
    heavy_conic_pole_zero G hG (er+s•es) eh (-k*s) (n*s^3) T hT hTd hTZ
  obtain ⟨hr,hs,hh⟩:=many_heavy_labels_axes G hG hG0 er es eh n k hn hk
    (heavyS B c) hhc hnonzero hheavy
  have hgrad:∀ w:Fin 4→K,w 0=0→eval w (part G 1)=0:=by
    intro w hw
    exact gradient_zero_on_layer G 0 _ _ _ hspan hr hs hh w (by simpa using hw)
  exact trace_chart_pole_tangent F hF N Q hN hQ hq L c htrace hchart hpole hG0 hgrad

theorem varying_trace_parameter_bound
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (hq:3 < Fintype.card K)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (hparent:¬∃ v:Fin 4→K,v≠0 ∧ eval v (part F 3)=0 ∧
      (∀ j,eval v (pderiv j (part F 3))=0) ∧ eval v (part F 2)=0)
    (N:K→Fin 4→MvPolynomial (Fin 4) K) (Q:K→MvPolynomial (Fin 4) K)
    (hN:∀ c i,(N c i).totalDegree ≤ 1) (hQ:∀ c,(Q c).totalDegree ≤ 1)
    (L:K→(Fin 5→K)≃ₗ[K](Fin 5→K)) (htrace:∀ c,MapsTrace (L c) c)
    (hchart:∀ c (y:Fin 4→K),Fin.cons (eval y (Q c)) (fun i=>eval y (N c i))=L c (Fin.cons 1 y))
    (hpole:∀ c,eval (0:Fin 4→K) (Q c)=0)
    (er es eh:K→Fin 4→K) (hspan:∀ c,spansLayer 0 (er c) (es c) (eh c))
    (n k:K→K) (hn:∀ c,n c≠0) (hk:∀ c,k c≠0)
    (B:Finset (K×K×K))
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n P.1*P.2.1^3≠0)
    (hz:∀ P∈B,eval (twistPointT (er P.1) (es P.1) (eh P.1)
      (n P.1) (k P.1) P.2.1 P.2.2) (projectiveClear F (N P.1) (Q P.1))=0):
    B.card ≤ 13*(Fintype.card K)^2:=by
  classical
  have htan(c:K)(hc:c∈heavyC B):
      PoleTangent F c (Fin.tail (L c (Fin.cons 1 (0:Fin 4→K)))):=by
    apply heavy_varying_layer_tangent F hF hq c (N c) (Q c) (hN c) (hQ c)
      (L c) (htrace c) (hchart c) (hpole c) (er c) (es c) (eh c) (hspan c)
      (n c) (k c) (hn c) (hk c) B hc hS
    · intro P hP
      by_cases he:P.1=c
      · left
        simpa [he] using hden P hP
      · exact Or.inr he
    · intro P hP he
      simpa [he] using hz P hP
  have hhc:(heavyC B).card ≤ 1:=by
    apply Finset.card_le_one.mpr
    intro c hc d hd
    exact tangent_trace_unique F hq han hparent c d _ _ (htan c hc) (htan d hd)
  rw [show B.card=∑ c∈(univ:Finset K),(B.filter fun P=>P.1=c).card from
    card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun P _=>mem_univ _)]
  calc
    _ ≤ ∑ c:K,(12*Fintype.card K+if c∈heavyC B then (Fintype.card K)^2 else 0):=by
      apply sum_le_sum
      intro c _
      by_cases hc:c∈heavyC B
      · rw [if_pos hc]
        exact (row_card_trivial B c).trans (by omega)
      · rw [if_neg hc,add_zero]
        exact row_card_light B c hc
    _=12*(Fintype.card K)^2+(heavyC B).card*(Fintype.card K)^2:=by
      rw [sum_add_distrib]
      simp [Finset.sum_ite_mem,pow_two,mul_left_comm,mul_comm,mul_assoc]
    _ ≤ 13*(Fintype.card K)^2:=by
      have hh:=Nat.mul_le_mul_right ((Fintype.card K)^2) hhc
      omega

end TwistNewGreen68VaryingPole
end

/-! Inlined helper: FinitePoleTangent -/
section

/-! Rational finite reciprocal poles: seven heavy conic labels give
a tangent trace hyperplane, with no assumptions of cap density.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68FinitePole
open TwistNewGreen68SmoothPole TwistNewGreen68VaryingPole TwistNewGreen68ChartNonsingular
open TwistNewGreen68AlignedConicAnchor (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def NormPole (D:K) (a:Fin 4→K):Fin 5→K := Fin.cons D (D•a)

theorem homogeneous_trace_chart_pole_tangent
    (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3)
    (hq:3 < Fintype.card K) (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (c:K) (htrace:MapsTrace L c)
    (G:MvPolynomial (Fin 4) K) (hG:G.totalDegree ≤ 3)
    (hEval:∀ x:Fin 4→K,eval x G=eval (L (Fin.cons 1 x)) F)
    (hzero:eval (0:Fin 4→K) G=0)
    (hgrad:∀ w:Fin 4→K,w 0=0→eval w (part G 1)=0):
    let y:=L (Fin.cons 1 (0:Fin 4→K))
    eval y F=0 ∧ ∀ u:Fin 5→K,u 1=c*u 0→
      ∑ j:Fin 5,u j*eval y (pderiv j F)=0:=by
  classical
  dsimp
  let y:=L (Fin.cons 1 (0:Fin 4→K))
  have hy:eval y F=0:=(hEval 0).symm.trans hzero
  refine ⟨hy,?_⟩
  intro u hu
  let z:=L.symm u
  let w:=Fin.tail z
  let a:=z 0
  have hz1:z 1=0:= (htrace z).1 (by simpa [z] using hu)
  have hw0:w 0=0:=hz1
  have he:z=a•Fin.cons 1 (0:Fin 4→K)+Fin.cons 0 w:=by
    funext i
    refine Fin.cases ?_ (fun k=>?_) i
    · simp [a,Pi.add_apply,Pi.smul_apply]
    · simp [w,Fin.tail,Pi.add_apply,Pi.smul_apply]
  have heL:u=a•y+L (Fin.cons 0 w):=by
    rw [←map_smul,←map_add,←he]
    simp [z]
  have hl:line G 0 w=line F y (L (Fin.cons 0 w)):=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
    · intro t
      simp only [id_eq,eval_line,zero_add,hEval]
      have h:Fin.cons 1 (t•w)=Fin.cons 1 (0:Fin 4→K)+t•Fin.cons 0 w:=by
        funext i
        refine Fin.cases ?_ (fun j=>?_) i <;> simp [Pi.add_apply,Pi.smul_apply]
      rw [h,map_add,map_smul]
    · exact max_lt ((line_degree_general _ _ _ _ hG).trans_lt hq)
        ((line_degree_general _ _ _ _ hF.totalDegree_le).trans_lt hq)
  have htw:∑ j:Fin 5,L (Fin.cons 0 w) j*eval y (pderiv j F)=0:=by
    have h:=congrArg (fun P:Polynomial K=>P.coeff 1) hl
    rw [line_coeff_one_at_origin,line_coeff_one_deriv,hgrad w hw0] at h
    exact h.symm
  have hty:∑ j:Fin 5,y j*eval y (pderiv j F)=0:=by
    have h:=congrArg (eval y) hF.sum_X_mul_pderiv
    simpa [hy] using h
  rw [heL]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib]
  have h:∑ j:Fin 5,a*y j*eval y (pderiv j F)=a*(∑ j:Fin 5,y j*eval y (pderiv j F)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [h,hty,htw,mul_zero,add_zero]

theorem heavy_layer_gradient
    (G:MvPolynomial (Fin 4) K) (hG:G.totalDegree ≤ 3)
    (c:K)
    (er es eh:Fin 4→K) (hspan:spansLayer 0 er es eh)
    (n k:K) (hn:n≠0) (hk:k≠0)
    (B:Finset (K×K×K)) (hc:c∈heavyC B)
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n*P.2.1^3≠0 ∨ P.1≠c)
    (hz:∀ P∈B,P.1=c→eval (twistPointT er es eh n k P.2.1 P.2.2) G=0):
    eval (0:Fin 4→K) G=0 ∧ ∀ w:Fin 4→K,w 0=0→eval w (part G 1)=0:=by
  classical
  have hhc:6 < (heavyS B c).card:=(mem_filter.mp hc).2
  have hnonzero(s:K)(hs:s∈heavyS B c):s≠0:=by
    have ht:6 < (layerParams B c s).card:=(mem_filter.mp hs).2
    obtain ⟨t,ht'⟩:=card_pos.mp (by omega:0 < (layerParams B c s).card)
    obtain ⟨P,hP,_⟩:=mem_image.mp ht'
    obtain ⟨hPB,_,he⟩:=mem_filter.mp hP
    exact he ▸ hS P hPB
  have hheavy(s:K)(hs:s∈heavyS B c):HeavyLabel G er es eh n k s:=by
    refine ⟨layerParams B c s,(mem_filter.mp hs).2,?_,?_⟩
    · intro t ht
      obtain ⟨P,hP,rfl⟩:=mem_image.mp ht
      obtain ⟨hPB,hc',hs'⟩:=mem_filter.mp hP
      rw [←hs']
      exact (hden P hPB).resolve_right (by simp [hc'])
    · intro t ht
      obtain ⟨P,hP,rfl⟩:=mem_image.mp ht
      obtain ⟨hPB,hc',hs'⟩:=mem_filter.mp hP
      rw [←hs']
      exact hz P hPB hc'
  obtain ⟨s,hs⟩:=card_pos.mp (by omega:0 < (heavyS B c).card)
  obtain ⟨T,hT,hTd,hTZ⟩:=hheavy s hs
  have hG0:eval (0:Fin 4→K) G=0:=
    heavy_conic_pole_zero G hG (er+s•es) eh (-k*s) (n*s^3) T hT hTd hTZ
  obtain ⟨hr,hs,hh⟩:=many_heavy_labels_axes G hG hG0 er es eh n k hn hk
    (heavyS B c) hhc hnonzero hheavy
  refine ⟨hG0,?_⟩
  intro w hw
  exact gradient_zero_on_layer G 0 _ _ _ hspan hr hs hh w (by simpa using hw)

theorem homogeneous_heavy_trace_tangent
    (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3)
    (hq:3 < Fintype.card K)
    (c:K) (L:(Fin 5→K)≃ₗ[K](Fin 5→K)) (htrace:MapsTrace L c)
    (er es eh:Fin 4→K) (hspan:spansLayer 0 er es eh)
    (n k:K) (hn:n≠0) (hk:k≠0)
    (B:Finset (K×K×K)) (hc:c∈heavyC B)
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n*P.2.1^3≠0 ∨ P.1≠c)
    (hz:∀ P∈B,P.1=c→eval (L (Fin.cons 1 (twistPointT er es eh n k P.2.1 P.2.2))) F=0):
    let y:=L (Fin.cons 1 (0:Fin 4→K))
    eval y F=0 ∧ ∀ u:Fin 5→K,u 1=c*u 0→
      ∑ j:Fin 5,u j*eval y (pderiv j F)=0:=by
  let G:=bind₁ (affineForm L) F
  have hG:G.totalDegree ≤ 3:=by
    rw [show G=bind₁ (affineForm L) F from rfl,chart_bind_as_clear]
    exact projectiveClear_degree F hF.totalDegree_le _ _ (affineForm_degree L) (by simp)
  have hEval(x:Fin 4→K):eval x G=eval (L (Fin.cons 1 x)) F:=by
    rw [show G=bind₁ (affineForm L) F from rfl]
    change eval₂Hom (RingHom.id K) x (bind₁ (affineForm L) F)=_
    rw [eval₂Hom_bind₁]
    change eval (fun j=>eval x (affineForm L j)) F=_
    simp_rw [affineForm_eval]
  have h:=heavy_layer_gradient G hG c er es eh hspan n k hn hk B hc hS hden (by
    intro P hP he
    rw [hEval]
    exact hz P hP he)
  exact homogeneous_trace_chart_pole_tangent F hF hq L c htrace G hG hEval h.1 h.2

end TwistNewGreen68FinitePole
end

/-! Inlined helper: RationalPoleCount -/
section
open Finset MvPolynomial
namespace TwistNewGreen68FinitePole
open TwistNewGreen68SmoothPole TwistNewGreen68VaryingPole TwistNewGreen68ChartNonsingular
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι] 

private noncomputable def composePoly (F:MvPolynomial ι K) (V:ι→Polynomial K):Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C V F

lemma composePoly_eval (F:MvPolynomial ι K) (V:ι→Polynomial K) (t:K):
    (composePoly F V).eval t=eval (fun i=>(V i).eval t) F:=by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [composePoly]
  | add f g hf hg =>
    have h:composePoly (f+g) V=composePoly f V+composePoly g V:=by simp [composePoly]
    rw [h,Polynomial.eval_add,hf,hg,map_add]
  | mul_X f k hf =>
    have h:composePoly (f*X k) V=composePoly f V*V k:=by simp [composePoly]
    rw [h,Polynomial.eval_mul,hf,map_mul,MvPolynomial.eval_X]

lemma composePoly_derivative_eval (F:MvPolynomial ι K) (V:ι→Polynomial K) (t:K):
    (composePoly F V).derivative.eval t=
      ∑ i:ι,(V i).derivative.eval t*eval (fun j=>(V j).eval t) (pderiv i F):=by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [composePoly]
  | add f g hf hg =>
    have h:composePoly (f+g) V=composePoly f V+composePoly g V:=by simp [composePoly]
    rw [h,Polynomial.derivative_add,Polynomial.eval_add,hf,hg]
    simp [map_add,mul_add,sum_add_distrib]
  | mul_X f k hf =>
    have h:composePoly (f*X k) V=composePoly f V*V k:=by simp [composePoly]
    rw [h,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,hf,composePoly_eval]
    simp only [MvPolynomial.pderiv_mul,map_add,map_mul,MvPolynomial.eval_X,mul_add,sum_add_distrib]
    have he:∑ i:ι,(V i).derivative.eval t*(eval (fun j=>(V j).eval t) (pderiv i f)*(V k).eval t)=
        (∑ i:ι,(V i).derivative.eval t*eval (fun j=>(V j).eval t) (pderiv i f))*(V k).eval t:=by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro i hi
      ring
    have hXsum:∑ i:ι,(V i).derivative.eval t*(eval (fun j=>(V j).eval t) f*eval (fun j=>(V j).eval t) (pderiv i (X k)))=
        eval (fun j=>(V j).eval t) f*(V k).derivative.eval t:=by
      rw [Finset.sum_eq_single k]
      · simp <;> ring
      · intro i hi hik
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hik)]
      · simp
    rw [he,hXsum]

lemma composePoly_degree (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (V:ι→Polynomial K) (d:ℕ) (hV:∀ i,(V i).natDegree ≤ d):
    (composePoly F V).natDegree ≤ 3*d:=by
  classical
  rw [composePoly,MvPolynomial.eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hmdeg:=TwistNewGreen68AlignedConicAnchor.support_degree F hF m hm
  apply (Polynomial.natDegree_C_mul_le ..).trans
  have hprod:(∏ i:ι,(V i)^m i).natDegree ≤ ∑ i:ι,m i*d:=by
    apply (Polynomial.natDegree_prod_le _ _).trans
    apply sum_le_sum
    intro i hi
    exact (Polynomial.natDegree_pow_le ..).trans (Nat.mul_le_mul_left _ (hV i))
  calc
    _ ≤ ∑ i:ι,m i*d:=hprod
    _=(∑ i:ι,m i)*d:=by rw [sum_mul]
    _ ≤ 3*d:=Nat.mul_le_mul_right _ hmdeg

variable [Fintype K] [DecidableEq K]

/-- The rational curve of candidate tangent poles: homogeneous
numerator coordinates (D,cD,R1,R2,R3). This parameterization may
have poles; these are excluded from the finite branch. -/
private noncomputable def rationalPole (D:Polynomial K) (R:Fin 3→Polynomial K):Fin 5→Polynomial K :=
  Fin.cons D (Fin.cons (Polynomial.X*D) R)

lemma rationalPole_degree (D:Polynomial K) (R:Fin 3→Polynomial K) (d:ℕ)
    (hD:D.natDegree ≤ d) (hR:∀ i,(R i).natDegree ≤ d):
    ∀ j, (rationalPole D R j).natDegree ≤ d+1:=by
  intro j
  refine Fin.cases ?_ (fun i=>?_) j
  · exact hD.trans (Nat.le_succ _)
  · refine Fin.cases ?_ (fun i=>?_) i
    · change (Polynomial.X*D).natDegree ≤ d+1
      exact (Polynomial.natDegree_mul_le ..).trans (by simp;omega)
    · exact (hR i).trans (Nat.le_succ _)

/-- A finite transversal tangent pole forces a simple root of the
univariate polynomial evaluating the homogeneous cubic on the rational
family. If the polynomial is identically zero, no such poles exist. -/
theorem rational_pole_simple_root
    (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3)
    (hn:∀ y:Fin 5→K,y≠0→eval y F=0→∃ j,eval y (pderiv j F)≠0)
    (D:Polynomial K) (R:Fin 3→Polynomial K) (c:K) (hD:D.eval c≠0)
    (y:Fin 5→K) (hy:y≠0) (hyF:eval y F=0)
    (hw:∀ u:Fin 5→K,u 1=c*u 0→∑ j:Fin 5,u j*eval y (pderiv j F)=0)
    (a:K) (ha:a≠0) (he: (fun j=>(rationalPole D R j).eval c)=a•y):
    let P:=composePoly F (rationalPole D R)
    P.eval c=0 ∧ P.derivative.eval c≠0:=by
  classical
  dsimp
  let V:=rationalPole D R
  let z:=fun j=>(V j).eval c
  let v:=fun j=>(V j).derivative.eval c
  let δ:=fun j:Fin 5=>eval y (pderiv j F)
  have hz:z=a•y:=he
  have hzF:eval z F=0:=by rw [hz,hom_eval_smul _ 3 hF,hyF,mul_zero]
  have hδ(j:Fin 5):eval z (pderiv j F)=a^2*δ j:=by
    rw [hz]
    exact hom_eval_smul _ 2 (by simpa using hF.pderiv (i:=j)) a y
  have hδ1:δ 1≠0:=by
    intro h
    obtain ⟨j,hj⟩:=hn y hy hyF
    apply hj
    let u:Fin 5→K:=Pi.single j 1+(c* (Pi.single j (1:K):Fin 5→K) 0 -
      (Pi.single j (1:K):Fin 5→K) 1)•Pi.single 1 1
    have hu:u 1=c*u 0:=by
      simp [u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    have H:=hw u hu
    simp [u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,Pi.single_apply,show eval y (pderiv (1:Fin 5) F)=0 from h] at H
    exact H
  have hvc:v 1-c*v 0=D.eval c:=by
    change (Polynomial.X*D).derivative.eval c-c*D.derivative.eval c=_
    rw [Polynomial.derivative_mul]
    simp
  let u:=v-(D.eval c)•Pi.single 1 1
  have hu:u 1=c*u 0:=by
    simp [u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    linear_combination hvc
  have hs:=hw u hu
  have hsum:∑ j:Fin 5,v j*δ j=D.eval c*δ 1:=by
    change ∑ j:Fin 5,u j*δ j=0 at hs
    simp only [u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,sum_sub_distrib] at hs
    rw [show (∑ j:Fin 5,D.eval c*(Pi.single 1 (1:K):Fin 5→K) j*δ j)=D.eval c*δ 1 by
      rw [sum_eq_single 1]
      · simp
      · intro j _ hj
        simp [Pi.single_apply,hj,Ne.symm hj]
      · simp] at hs
    exact sub_eq_zero.mp hs
  refine ⟨(composePoly_eval _ _ _).trans hzF,?_⟩
  rw [composePoly_derivative_eval]
  change ∑ j:Fin 5,v j*eval z (pderiv j F)≠0
  simp_rw [hδ]
  rw [show (∑ j:Fin 5,v j*(a^2*δ j))=a^2*(∑ j:Fin 5,v j*δ j) by
    rw [mul_sum];apply sum_congr rfl;intro i hi;ring,hsum]
  exact mul_ne_zero (pow_ne_zero _ ha) (mul_ne_zero hD hδ1)

end TwistNewGreen68FinitePole
end

/-! Inlined helper: FiniteRationalPacking -/
section

/-! Arbitrary varying reciprocal charts whose finite poles follow a
bounded-degree rational curve. The only heavy rows lie among simple
roots of the pole substitution polynomial. Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68FinitePole
open TwistNewGreen68SmoothPole TwistNewGreen68VaryingPole
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem rational_heavy_trace_card
    (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3) (hq:3 < Fintype.card K)
    (hns:∀ y:Fin 5→K,y≠0→eval y F=0→∃ j,eval y (pderiv j F)≠0)
    (D:Polynomial K) (R:Fin 3→Polynomial K) (d:ℕ)
    (hdegree:∀ j,(rationalPole D R j).natDegree ≤ d)
    (L:K→(Fin 5→K)≃ₗ[K](Fin 5→K)) (htrace:∀ c,MapsTrace (L c) c)
    (B:Finset (K×K×K))
    (hD:∀ c∈heavyC B,D.eval c≠0)
    (hpole:∀ c∈heavyC B,∃ a:K,a≠0 ∧
      (fun j=>(rationalPole D R j).eval c)=a•L c (Fin.cons 1 (0:Fin 4→K)))
    (er es eh:K→Fin 4→K) (hspan:∀ c,spansLayer 0 (er c) (es c) (eh c))
    (n k:K→K) (hn:∀ c,n c≠0) (hk:∀ c,k c≠0)
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n P.1*P.2.1^3≠0)
    (hz:∀ P∈B,eval (L P.1 (Fin.cons 1 (twistPointT (er P.1) (es P.1) (eh P.1)
      (n P.1) (k P.1) P.2.1 P.2.2))) F=0):
    (heavyC B).card ≤ 3*d:=by
  classical
  let P:=composePoly F (rationalPole D R)
  have hroot(c:K)(hc:c∈heavyC B):P.eval c=0 ∧ P.derivative.eval c≠0:=by
    have ht:=homogeneous_heavy_trace_tangent F hF hq c (L c) (htrace c)
        (er c) (es c) (eh c) (hspan c) (n c) (k c) (hn c) (hk c) B hc hS (by
          intro X hX
          by_cases he:X.1=c
          · left;simpa [he] using hden X hX
          · exact Or.inr he) (by intro X hX he;simpa [he] using hz X hX)
    let y:=L c (Fin.cons 1 (0:Fin 4→K))
    have hy:y≠0:=by
      intro he
      have h:Fin.cons (1:K) (0:Fin 4→K)=0:=(L c).injective (by simpa [y] using he)
      have hh:=congrFun h 0
      simp at hh
    obtain ⟨a,ha,he⟩:=hpole c hc
    exact rational_pole_simple_root F hF hns D R c (hD c hc) y hy ht.1 ht.2 a ha he
  by_cases hP:P=0
  · have hEmpty:heavyC B=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      have he:=(hroot c hc).2
      rw [hP,Polynomial.derivative_zero,Polynomial.eval_zero] at he
      exact he rfl
    simp [hEmpty]
  · have hsub:heavyC B⊆P.roots.toFinset:=by
      intro c hc
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hroot c hc).1)
    exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (composePoly_degree F hF.totalDegree_le _ d hdegree)))

theorem rational_trace_parameter_bound
    (F:MvPolynomial (Fin 5) K) (hF:F.IsHomogeneous 3) (hq:3 < Fintype.card K)
    (hns:∀ y:Fin 5→K,y≠0→eval y F=0→∃ j,eval y (pderiv j F)≠0)
    (D:Polynomial K) (R:Fin 3→Polynomial K) (d:ℕ)
    (hdegree:∀ j,(rationalPole D R j).natDegree ≤ d)
    (L:K→(Fin 5→K)≃ₗ[K](Fin 5→K)) (htrace:∀ c,MapsTrace (L c) c)
    (B:Finset (K×K×K))
    (hD:∀ c∈heavyC B,D.eval c≠0)
    (hpole:∀ c∈heavyC B,∃ a:K,a≠0 ∧
      (fun j=>(rationalPole D R j).eval c)=a•L c (Fin.cons 1 (0:Fin 4→K)))
    (er es eh:K→Fin 4→K) (hspan:∀ c,spansLayer 0 (er c) (es c) (eh c))
    (n k:K→K) (hn:∀ c,n c≠0) (hk:∀ c,k c≠0)
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n P.1*P.2.1^3≠0)
    (hz:∀ P∈B,eval (L P.1 (Fin.cons 1 (twistPointT (er P.1) (es P.1) (eh P.1)
      (n P.1) (k P.1) P.2.1 P.2.2))) F=0):
    B.card ≤ (3*d+12)*(Fintype.card K)^2:=by
  classical
  have hhc:=rational_heavy_trace_card F hF hq hns D R d hdegree L htrace B hD hpole
    er es eh hspan n k hn hk hS hden hz
  rw [show B.card=∑ c∈(univ:Finset K),(B.filter fun P=>P.1=c).card from
    card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun P _=>mem_univ _)]
  calc
    _ ≤ ∑ c:K,(12*Fintype.card K+if c∈heavyC B then (Fintype.card K)^2 else 0):=by
      apply sum_le_sum
      intro c _
      by_cases hc:c∈heavyC B
      · rw [if_pos hc]
        exact (row_card_trivial B c).trans (by omega)
      · rw [if_neg hc,add_zero]
        exact row_card_light B c hc
    _=12*(Fintype.card K)^2+(heavyC B).card*(Fintype.card K)^2:=by
      rw [sum_add_distrib]
      simp [Finset.sum_ite_mem,pow_two,mul_left_comm,mul_comm,mul_assoc]
    _ ≤ (3*d+12)*(Fintype.card K)^2:=by
      have hh:=Nat.mul_le_mul_right ((Fintype.card K)^2) hhc
      rw [add_mul]
      omega

end TwistNewGreen68FinitePole
end

/-! Inlined helper: LightHomogenize -/
section
/-! Actual cubic homogenization and rational projective singularity bridge.
Credit @eetswa7 with OpenAI Dot agents. -/
namespace TwistNewGreen68LightHomogenize
open MvPolynomial Finset TwistNewGreen68SmoothPole
variable {K:Type*} [Field K]

private def RationalNonsingular (F:MvPolynomial (Fin 5) K):Prop:=
  ∀ y:Fin 5→K,y≠0→¬(eval y F=0 ∧ ∀ j,eval y (pderiv j F)=0)

private noncomputable def homogenize3 (F:MvPolynomial (Fin 4) K) : MvPolynomial (Fin 5) K :=
  X 0^3*rename Fin.succ (homogeneousComponent 0 F) +
  X 0^2*rename Fin.succ (homogeneousComponent 1 F) +
  X 0*rename Fin.succ (homogeneousComponent 2 F) +
  rename Fin.succ (homogeneousComponent 3 F)

theorem components3 (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) :
    homogeneousComponent 0 F+homogeneousComponent 1 F+homogeneousComponent 2 F+homogeneousComponent 3 F=F := by
  classical
  have hs : ∑ k∈range 4, homogeneousComponent k F=F := by
    ext1 m
    rw [coeff_sum]
    simp only [coeff_homogeneousComponent]
    by_cases hm : m.degree < 4
    · rw [sum_eq_single_of_mem m.degree (mem_range.mpr hm)]
      · simp
      · intro j hj hne; simp [Ne.symm hne]
    · have hz : coeff m F=0 := by
        apply coeff_eq_zero_of_totalDegree_lt
        change F.totalDegree < m.degree
        omega
      simp [hz]
  simpa [Finset.sum_range_succ] using hs

theorem homogenize3_hom (F:MvPolynomial (Fin 4) K) : (homogenize3 F).IsHomogeneous 3 := by
  have hh (k:ℕ) : (rename Fin.succ (homogeneousComponent k F) : MvPolynomial (Fin 5) K).IsHomogeneous k :=
    (homogeneousComponent_isHomogeneous k F).rename_isHomogeneous
  unfold homogenize3
  exact (((isHomogeneous_X_pow (R:=K) (0:Fin 5) 3).mul (hh 0)).add
    ((isHomogeneous_X_pow (R:=K) (0:Fin 5) 2).mul (hh 1))).add
    ((isHomogeneous_X K (0:Fin 5)).mul (hh 2)) |>.add (hh 3)

theorem homogenize3_eval (F:MvPolynomial (Fin 4) K) (y:Fin 5→K) :
    eval y (homogenize3 F)=y 0^3*eval (Fin.tail y) (homogeneousComponent 0 F)+
      y 0^2*eval (Fin.tail y) (homogeneousComponent 1 F)+
      y 0*eval (Fin.tail y) (homogeneousComponent 2 F)+
      eval (Fin.tail y) (homogeneousComponent 3 F) := by
  simp [homogenize3,eval_rename,Function.comp_def,show Fin.tail y=(fun j=>y j.succ) from rfl]

theorem homogenize3_affine_eval (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (x:Fin 4→K) :
    eval (Fin.cons 1 x) (homogenize3 F)=eval x F := by
  rw [homogenize3_eval]
  conv_rhs => rw [←components3 F hF]
  simp

theorem pderiv_zero_rename (H:MvPolynomial (Fin 4) K) : pderiv 0 (rename Fin.succ H)=0 := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f j hf => simp [pderiv_mul,hf,pderiv_X_of_ne (Fin.succ_ne_zero j)]

theorem homogenize3_tail_deriv (F:MvPolynomial (Fin 4) K) (y:Fin 5→K) (j:Fin 4) :
    eval y (pderiv j.succ (homogenize3 F))=
      y 0^3*eval (Fin.tail y) (pderiv j (homogeneousComponent 0 F))+
      y 0^2*eval (Fin.tail y) (pderiv j (homogeneousComponent 1 F))+
      y 0*eval (Fin.tail y) (pderiv j (homogeneousComponent 2 F))+
      eval (Fin.tail y) (pderiv j (homogeneousComponent 3 F)) := by
  simp [homogenize3,pderiv_mul,pderiv_pow,pderiv_X_of_ne (Ne.symm (Fin.succ_ne_zero j)),
    pderiv_rename (Fin.succ_injective 4),eval_rename,Function.comp_def,show Fin.tail y=(fun j=>y j.succ) from rfl]

theorem homogenize3_first_deriv (F:MvPolynomial (Fin 4) K) (y:Fin 5→K) :
    eval y (pderiv 0 (homogenize3 F))=
      3*y 0^2*eval (Fin.tail y) (homogeneousComponent 0 F)+
      2*y 0*eval (Fin.tail y) (homogeneousComponent 1 F)+
      eval (Fin.tail y) (homogeneousComponent 2 F) := by
  simp [homogenize3,pderiv_mul,pderiv_pow,pderiv_zero_rename,eval_rename,Function.comp_def,show Fin.tail y=(fun j=>y j.succ) from rfl]
  ring

theorem homogenize3_affine_deriv (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (x:Fin 4→K) (j:Fin 4) :
    eval (Fin.cons 1 x) (pderiv j.succ (homogenize3 F))=eval x (pderiv j F) := by
  rw [homogenize3_tail_deriv]
  conv_rhs => rw [←components3 F hF]
  simp

private def NoAffineSingular (F:MvPolynomial (Fin 4) K) : Prop :=
  ∀ x,¬(eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0)

private def NoInfinitySingular (F:MvPolynomial (Fin 4) K) : Prop :=
  ∀ v:Fin 4→K,v≠0→¬(eval v (homogeneousComponent 3 F)=0 ∧
    (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧
    eval v (homogeneousComponent 2 F)=0)

variable [Fintype K] [DecidableEq K]

theorem homogenize3_nonsingular (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (hA:NoAffineSingular F) (hI:NoInfinitySingular F) :
    RationalNonsingular (homogenize3 F) := by
  intro y hy hs
  by_cases h0:y 0=0
  · let v := Fin.tail y
    have hv : v≠0 := by
      intro h
      apply hy
      funext j
      refine Fin.cases ?_ (fun k=>?_) j
      · exact h0
      · exact congrFun h k
    apply hI v hv
    refine ⟨?_,?_,?_⟩
    · have hh:=hs.1
      rw [homogenize3_eval,h0] at hh
      simpa [v] using hh
    · intro j
      have hh:=hs.2 j.succ
      rw [homogenize3_tail_deriv,h0] at hh
      simpa [v] using hh
    · have hh:=hs.2 0
      rw [homogenize3_first_deriv,h0] at hh
      simpa [v] using hh
  · let x : Fin 4→K := fun j=> (y 0)⁻¹*y j.succ
    have hxy : (y 0)⁻¹ • y=Fin.cons 1 x := by
      funext j
      refine Fin.cases ?_ (fun k=>?_) j
      · simp [h0]
      · rfl
    apply hA x
    refine ⟨?_,?_⟩
    · rw [←homogenize3_affine_eval F hF x,←hxy,hom_eval_smul _ 3 (homogenize3_hom F),hs.1,mul_zero]
    · intro j
      rw [←homogenize3_affine_deriv F hF x j,←hxy,
        hom_eval_smul _ 2 (by simpa using (homogenize3_hom F).pderiv (i:=j.succ)),hs.2 j.succ,mul_zero]

end TwistNewGreen68LightHomogenize
end

/-! Inlined helper: MixedRationalPoleTrace -/
section

/-! Mix arbitrary trace-wise infinity poles with finite poles from a
rational family. The global cubic may have singular trace sections;
the original two nonsingularity conditions and binary anisotropy
give at most one heavy infinity-pole layer.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68FinitePole
open TwistNewGreen68SmoothPole TwistNewGreen68VaryingPole TwistNewGreen68LightHomogenize
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem homogeneous_infinity_pole_tangent
    (F:MvPolynomial (Fin 4) K) (c:K) (y:Fin 5→K)
    (hy:y≠0) (hy0:y 0=0) (hy1:y 1=c*y 0)
    (hz:eval y (homogenize3 F)=0)
    (ht:∀ u:Fin 5→K,u 1=c*u 0→∑ j:Fin 5,u j*eval y (pderiv j (homogenize3 F))=0):
    PoleTangent F c (Fin.tail y):=by
  classical
  let v:=Fin.tail y
  have hv:v≠0:=by
    intro he
    apply hy
    funext j
    refine Fin.cases ?_ (fun k=>?_) j
    · exact hy0
    · exact congrFun he k
  have hv0:v 0=0:=by simpa [v,Fin.tail,hy0] using hy1
  have hvz:eval v (part F 3)=0:=by
    rw [homogenize3_eval,hy0] at hz
    simpa [part,v] using hz
  refine ⟨hv,hv0,hvz,?_⟩
  intro β u hu
  have hh:=ht (Fin.cons β u) hu
  rw [Fin.sum_univ_succ,homogenize3_first_deriv,hy0] at hh
  simp only [Fin.cons_zero,Fin.cons_succ,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,one_ne_zero,
     mul_zero,zero_mul,zero_add] at hh
  have htail(j:Fin 4):eval y (pderiv j.succ (homogenize3 F))=eval v (pderiv j (part F 3)):=by
    rw [homogenize3_tail_deriv,hy0]
    simp [v,part]
  simp_rw [htail] at hh
  rw [add_comm]
  simpa [part,v] using hh

theorem mixed_heavy_trace_card
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (hq:3 < Fintype.card K)
    (hA:NoAffineSingular F) (hI:NoInfinitySingular F)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (D:Polynomial K) (R:Fin 3→Polynomial K) (d:ℕ)
    (hdegree:∀ j,(rationalPole D R j).natDegree ≤ d)
    (L:K→(Fin 5→K)≃ₗ[K](Fin 5→K)) (htrace:∀ c,MapsTrace (L c) c)
    (B:Finset (K×K×K))
    (hD:∀ c∈heavyC B,(L c (Fin.cons 1 (0:Fin 4→K))) 0≠0→D.eval c≠0)
    (hpole:∀ c∈heavyC B,(L c (Fin.cons 1 (0:Fin 4→K))) 0≠0→∃ a:K,a≠0 ∧
      (fun j=>(rationalPole D R j).eval c)=a•L c (Fin.cons 1 (0:Fin 4→K)))
    (er es eh:K→Fin 4→K) (hspan:∀ c,spansLayer 0 (er c) (es c) (eh c))
    (n k:K→K) (hn:∀ c,n c≠0) (hk:∀ c,k c≠0)
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n P.1*P.2.1^3≠0)
    (hz:∀ P∈B,eval (L P.1 (Fin.cons 1 (twistPointT (er P.1) (es P.1) (eh P.1)
      (n P.1) (k P.1) P.2.1 P.2.2))) (homogenize3 F)=0):
    (heavyC B).card ≤ 3*d+1:=by
  classical
  let G:=homogenize3 F
  have hG:=homogenize3_hom F
  have hns(y:Fin 5→K)(hy:y≠0)(hz:eval y G=0):∃ j,eval y (pderiv j G)≠0:=by
    by_contra! h
    exact homogenize3_nonsingular F hF hA hI y hy ⟨hz,h⟩
  let y:=fun c:K=>L c (Fin.cons 1 (0:Fin 4→K))
  have hy(c:K):y c≠0:=by
    intro he
    have h:Fin.cons (1:K) (0:Fin 4→K)=0:=(L c).injective (by simpa [y] using he)
    have hh:=congrFun h 0
    simp at hh
  have ht(c:K)(hc:c∈heavyC B):eval (y c) G=0 ∧ ∀ u:Fin 5→K,u 1=c*u 0→
      ∑ j:Fin 5,u j*eval (y c) (pderiv j G)=0:=
    homogeneous_heavy_trace_tangent G hG hq c (L c) (htrace c)
        (er c) (es c) (eh c) (hspan c) (n c) (k c) (hn c) (hk c) B hc hS (by
          intro X hX
          by_cases he:X.1=c
          · left;simpa [he] using hden X hX
          · exact Or.inr he) (by intro X hX he;simpa [he] using hz X hX)
  let SBI:=(heavyC B).filter fun c=>y c 0=0
  let SBA:=(heavyC B).filter fun c=>y c 0≠0
  have hSBI:SBI.card ≤ 1:=by
    apply card_le_one.mpr
    intro c hc c' hc'
    obtain ⟨hc,hc0⟩:=mem_filter.mp hc
    obtain ⟨hc',hc'0⟩:=mem_filter.mp hc'
    have htracec:(y c) 1=c*y c 0:=(htrace c _).2 (by simp)
    have htracec':(y c') 1=c'*y c' 0:=(htrace c' _).2 (by simp)
    have htc:=homogeneous_infinity_pole_tangent F c (y c) (hy c) hc0 htracec (ht c hc).1 (ht c hc).2
    have htc':=homogeneous_infinity_pole_tangent F c' (y c') (hy c') hc'0 htracec' (ht c' hc').1 (ht c' hc').2
    exact tangent_trace_unique F hq han (by
      rintro ⟨v,hv,hz,hg,h2⟩
      exact hI v hv ⟨hz,hg,h2⟩) c c' _ _ htc htc'
  let P:=composePoly G (rationalPole D R)
  have hroot(c:K)(hc:c∈SBA):P.eval c=0 ∧ P.derivative.eval c≠0:=by
    obtain ⟨hc,hy0⟩:=mem_filter.mp hc
    obtain ⟨a,ha,he⟩:=hpole c hc hy0
    exact rational_pole_simple_root G hG hns D R c (hD c hc hy0) (y c) (hy c) (ht c hc).1 (ht c hc).2 a ha he
  have hSBA:SBA.card ≤ 3*d:=by
    by_cases hP:P=0
    · have hEmpty:SBA=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro c hc
        have he:=(hroot c hc).2
        rw [hP,Polynomial.derivative_zero,Polynomial.eval_zero] at he
        exact he rfl
      simp [hEmpty]
    · have hsub:SBA⊆P.roots.toFinset:=by
        intro c hc
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hroot c hc).1)
      exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (composePoly_degree G hG.totalDegree_le _ d hdegree)))
  have hEq:(heavyC B).card=SBI.card+SBA.card:=by
    rw [←card_filter_add_card_filter_not (s:=heavyC B) (p:=fun c=>y c 0=0)]
  omega

theorem mixed_trace_parameter_bound
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (hq:3 < Fintype.card K)
    (hA:NoAffineSingular F) (hI:NoInfinitySingular F)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (D:Polynomial K) (R:Fin 3→Polynomial K) (d:ℕ)
    (hdegree:∀ j,(rationalPole D R j).natDegree ≤ d)
    (L:K→(Fin 5→K)≃ₗ[K](Fin 5→K)) (htrace:∀ c,MapsTrace (L c) c)
    (B:Finset (K×K×K))
    (hD:∀ c∈heavyC B,(L c (Fin.cons 1 (0:Fin 4→K))) 0≠0→D.eval c≠0)
    (hpole:∀ c∈heavyC B,(L c (Fin.cons 1 (0:Fin 4→K))) 0≠0→∃ a:K,a≠0 ∧
      (fun j=>(rationalPole D R j).eval c)=a•L c (Fin.cons 1 (0:Fin 4→K)))
    (er es eh:K→Fin 4→K) (hspan:∀ c,spansLayer 0 (er c) (es c) (eh c))
    (n k:K→K) (hn:∀ c,n c≠0) (hk:∀ c,k c≠0)
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n P.1*P.2.1^3≠0)
    (hz:∀ P∈B,eval (L P.1 (Fin.cons 1 (twistPointT (er P.1) (es P.1) (eh P.1)
      (n P.1) (k P.1) P.2.1 P.2.2))) (homogenize3 F)=0):
    B.card ≤ (3*d+13)*(Fintype.card K)^2:=by
  classical
  have hhc:=mixed_heavy_trace_card F hF hq hA hI han D R d hdegree L htrace B hD hpole
    er es eh hspan n k hn hk hS hden hz
  rw [show B.card=∑ c∈(univ:Finset K),(B.filter fun P=>P.1=c).card from
    card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun P _=>mem_univ _)]
  calc
    _ ≤ ∑ c:K,(12*Fintype.card K+if c∈heavyC B then (Fintype.card K)^2 else 0):=by
      apply sum_le_sum
      intro c _
      by_cases hc:c∈heavyC B
      · rw [if_pos hc]
        exact (row_card_trivial B c).trans (by omega)
      · rw [if_neg hc,add_zero]
        exact row_card_light B c hc
    _=12*(Fintype.card K)^2+(heavyC B).card*(Fintype.card K)^2:=by
      rw [sum_add_distrib]
      simp [Finset.sum_ite_mem,pow_two,mul_left_comm,mul_comm,mul_assoc]
    _ ≤ (3*d+13)*(Fintype.card K)^2:=by
      have hh:=Nat.mul_le_mul_right ((Fintype.card K)^2) hhc
      rw [show 3*d+13=12+(3*d+1) by omega,add_mul]
      exact Nat.add_le_add_left hh _
end TwistNewGreen68FinitePole
end

/-! Inlined helper: ProjectiveTwistGeometry -/
section

/-! Projective square-twist surfaces: all contacts outside conic
chart are on explicit projective lines or the cubic cusp at infinity.
No cap-density or additional regularity hypotheses. 
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68FinitePole
open TwistNewGreen68SmoothPole
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def dehom (y:Fin 5→K):Fin 4→K:=fun i=>y i.succ/y 0

private def point (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (er es eh:Fin 4→K) (r s h w:K):Fin 5→K:=
  L (Fin.cons w (r•er+s•es+h•eh))

lemma point_scale (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (er es eh:Fin 4→K) (r s h w a:K):
    point L er es eh (a*r) (a*s) (a*h) (a*w)=a•point L er es eh r s h w:=by
  unfold point
  rw [←map_smul]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · simp [Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring

lemma dehom_scale (y:Fin 5→K) (a:K) (ha:a≠0):
    dehom (a•y)=dehom y:=by
  funext i
  simp only [dehom,Pi.smul_apply,smul_eq_mul]
  rw [mul_div_mul_left _ _ ha]

lemma dehom_scaled_point (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (er es eh:Fin 4→K) (r s h w a:K) (ha:a≠0):
    dehom (point L er es eh (a*r) (a*s) (a*h) (a*w))=
      dehom (point L er es eh r s h w):=by
  rw [point_scale,dehom_scale _ _ ha]

private def exceptionalPoint (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (er es eh:Fin 4→K) (n:K) (j:Fin 4) (t:K):Fin 5→K:=
  if j=0 then point L er es eh 0 0 t 1
  else if j=1 then point L er es eh 0 0 1 0
  else if j=2 then point L er es eh 1 0 0 t
  else point L er es eh 1 (-t^2/n) (-t^3/n) 0

/-- The exceptional charts have at most four one-parameter families;
the fourth is the standard rational parametrization of the cusp at
w=0. -/
theorem projective_exception_cover (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (er es eh:Fin 4→K) (n k:K) (hn:n≠0)
    (r s h w:K) (he:r*h^2+n*s^3+k*r*s*w=0)
    (hpoint:point L er es eh r s h w 0≠0)
    (hex:r=0∨s=0∨w=0):
    ∃ j:Fin 4,∃ t:K,dehom (point L er es eh r s h w)=
      dehom (exceptionalPoint L er es eh n j t):=by
  by_cases hr:r=0
  · have hs:s=0:=by
      have hi:n*s^3=0:=by simpa [hr] using he
      exact by_contra fun hne=>pow_ne_zero 3 hne ((mul_eq_zero.mp hi).resolve_left hn)
    by_cases hw:w=0
    · have hh:h≠0:=by
        intro hh
        apply hpoint
        simp only [point,hr,hs,hw,hh,zero_smul,add_zero]
        have hc:(Fin.cons (0:K) (0:Fin 4→K):Fin 5→K)=0:=by
          funext i
          refine Fin.cases ?_ (fun j=>?_) i <;> rfl
        rw [hc,map_zero]
        rfl
      refine ⟨1,0,?_⟩
      simp only [exceptionalPoint,show (1:Fin 4)≠0 by decide,if_false,if_true]
      have H:=dehom_scaled_point L er es eh r s h w h⁻¹ (inv_ne_zero hh)
      simpa [hr,hs,hw,hh] using H.symm
    · refine ⟨0,h/w,?_⟩
      simp only [exceptionalPoint,if_true]
      have H:=dehom_scaled_point L er es eh r s h w w⁻¹ (inv_ne_zero hw)
      simpa [hr,hs,hw,div_eq_mul_inv,mul_comm] using H.symm
  · by_cases hs:s=0
    · have hh:h=0:=by
        have hi:r*h^2=0:=by simpa [hs] using he
        exact by_contra fun hne=>pow_ne_zero 2 hne ((mul_eq_zero.mp hi).resolve_left hr)
      refine ⟨2,w/r,?_⟩
      simp only [exceptionalPoint,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,if_false,if_true]
      have H:=dehom_scaled_point L er es eh r s h w r⁻¹ (inv_ne_zero hr)
      simpa [hr,hs,hh,div_eq_mul_inv,mul_comm] using H.symm
    · have hw:w=0:=(hex.resolve_left hr).resolve_left hs
      let t:=h/s
      have hsr:s/r= -t^2/n:=by
        dsimp [t]
        field_simp [hn,hr,hs]
        simp [hw] at he
        linear_combination he
      have hhr:h/r= -t^3/n:=by
        calc
          h/r=t*(s/r):=by dsimp [t];field_simp [hs,hr]
          _= -t^3/n:=by rw [hsr];ring
      refine ⟨3,t,?_⟩
      simp only [exceptionalPoint,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,
        show (3:Fin 4)≠2 by decide,if_false]
      have H:=dehom_scaled_point L er es eh r s h w r⁻¹ (inv_ne_zero hr)
      have hs':r⁻¹*s= -t^2/n:=by simpa [div_eq_mul_inv,mul_comm] using hsr
      have hh':r⁻¹*h= -t^3/n:=by simpa [div_eq_mul_inv,mul_comm] using hhr
      simpa [hs',hh',hr,hw] using H.symm

theorem projective_interior_cover (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (er es eh:Fin 4→K) (n k:K) (hk:k≠0)
    (r s h w:K) (he:r*h^2+n*s^3+k*r*s*w=0)
    (hr:r≠0) (hs:s≠0) (hw:w≠0):
    ∃ S T:K,S≠0 ∧ T^2+n*S^3≠0 ∧
      L (Fin.cons 1 (twistPointT er es eh n k S T))=
      w⁻¹•point L er es eh r s h w:=by
  let S:=s/r
  let T:=h/r
  have hS:S≠0:=div_ne_zero hs hr
  have heq:(T^2+n*S^3)*r/w = -k*S:=by
    dsimp [T,S]
    field_simp [hr,hw]
    first | linear_combination he | linear_combination r*he | linear_combination r^2*he
  have hden:T^2+n*S^3≠0:=by
    intro h
    rw [h,zero_mul,zero_div] at heq
    exact mul_ne_zero (neg_ne_zero.mpr hk) hS heq.symm
  have hcoef:(-k*S)/(T^2+n*S^3)=r/w:=by
    apply (div_eq_iff hden).2
    rw [←heq]
    ring
  refine ⟨S,T,hS,hden,?_⟩
  unfold point
  rw [←map_smul]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [hw]
  · change (twistPointT er es eh n k S T) j = w⁻¹ * ((r•er+s•es+h•eh) j)
    unfold twistPointT curveT
    rw [hcoef]
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    dsimp [S,T]
    field_simp [hr,hw]
    <;> ring

end TwistNewGreen68FinitePole
end

/-! Inlined helper: ArbitraryCriticalPoleBound -/
section

/-! Exact reduction of arbitrary trace-varying projective twist
contact counting to the number of finite critical values of the
trace projection on the original nonsingular-at-rational-points cubic.
No bounded-degree rational family, no common pole, no density.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68FinitePole
open TwistNewGreen68SmoothPole TwistNewGreen68VaryingPole TwistNewGreen68LightHomogenize
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def CriticalTrace (F:MvPolynomial (Fin 4) K) (c:K):Prop:=
  ∃ x:Fin 4→K,x 0=c ∧ eval x F=0 ∧ eval x (pderiv 0 F)≠0 ∧
    ∀ j:Fin 4,j≠0→eval x (pderiv j F)=0

private noncomputable def criticalValues (F:MvPolynomial (Fin 4) K):Finset K:=by
  classical
  exact univ.filter (CriticalTrace F)

theorem homogeneous_finite_pole_critical
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (hA:NoAffineSingular F)
    (c:K) (y:Fin 5→K)
    (hy0:y 0≠0) (hy1:y 1=c*y 0)
    (hz:eval y (homogenize3 F)=0)
    (ht:∀ u:Fin 5→K,u 1=c*u 0→∑ j:Fin 5,u j*eval y (pderiv j (homogenize3 F))=0):
    CriticalTrace F c:=by
  classical
  let x:=dehom y
  have hxy:(y 0)⁻¹•y=Fin.cons 1 x:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [Pi.smul_apply,smul_eq_mul,hy0]
    · simp [x,dehom,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hx0:x 0=c:=by
    change y 1/y 0=c
    rw [hy1]
    field_simp [hy0]
  have hxz:eval x F=0:=by
    rw [←homogenize3_affine_eval F hF x,←hxy,hom_eval_smul _ 3 (homogenize3_hom F),hz,mul_zero]
  have hgrad(j:Fin 4)(hj:j≠0):eval x (pderiv j F)=0:=by
    let u:Fin 5→K:=Pi.single j.succ 1
    have hu:u 1=c*u 0:=by
      have h1:j.succ≠(1:Fin 5):=by intro h;apply hj;exact Fin.succ_injective _ h
      simp [u,Pi.single_apply,Fin.succ_ne_zero,h1,Ne.symm h1]
    have hh:=ht u hu
    have he:eval y (pderiv j.succ (homogenize3 F))=0:=by simpa [u,Pi.single_apply] using hh
    rw [←homogenize3_affine_deriv F hF x j,←hxy,
      hom_eval_smul _ 2 (by simpa using (homogenize3_hom F).pderiv (i:=j.succ)),he,mul_zero]
  refine ⟨x,hx0,hxz,?_,hgrad⟩
  intro he
  apply hA x
  exact ⟨hxz,fun j=>if h:j=0 then h ▸ he else hgrad j h⟩

theorem arbitrary_heavy_trace_card
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (hq:3 < Fintype.card K)
    (hA:NoAffineSingular F) (hI:NoInfinitySingular F)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (L:K→(Fin 5→K)≃ₗ[K](Fin 5→K)) (htrace:∀ c,MapsTrace (L c) c)
    (B:Finset (K×K×K))
    (er es eh:K→Fin 4→K) (hspan:∀ c,spansLayer 0 (er c) (es c) (eh c))
    (n k:K→K) (hn:∀ c,n c≠0) (hk:∀ c,k c≠0)
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n P.1*P.2.1^3≠0)
    (hz:∀ P∈B,eval (L P.1 (Fin.cons 1 (twistPointT (er P.1) (es P.1) (eh P.1)
      (n P.1) (k P.1) P.2.1 P.2.2))) (homogenize3 F)=0):
    (heavyC B).card ≤ (criticalValues F).card+1:=by
  classical
  let G:=homogenize3 F
  have hG:=homogenize3_hom F
  let y:=fun c:K=>L c (Fin.cons 1 (0:Fin 4→K))
  have hy(c:K):y c≠0:=by
    intro he
    have h:Fin.cons (1:K) (0:Fin 4→K)=0:=(L c).injective (by simpa [y] using he)
    have hh:=congrFun h 0
    simp at hh
  have ht(c:K)(hc:c∈heavyC B):eval (y c) G=0 ∧ ∀ u:Fin 5→K,u 1=c*u 0→
      ∑ j:Fin 5,u j*eval (y c) (pderiv j G)=0:=
    homogeneous_heavy_trace_tangent G hG hq c (L c) (htrace c)
        (er c) (es c) (eh c) (hspan c) (n c) (k c) (hn c) (hk c) B hc hS (by
          intro X hX
          by_cases he:X.1=c
          · left;simpa [he] using hden X hX
          · exact Or.inr he) (by intro X hX he;simpa [he] using hz X hX)
  let SBI:=(heavyC B).filter fun c=>y c 0=0
  let SBA:=(heavyC B).filter fun c=>y c 0≠0
  have hSBI:SBI.card ≤ 1:=by
    apply card_le_one.mpr
    intro c hc c' hc'
    obtain ⟨hc,hc0⟩:=mem_filter.mp hc
    obtain ⟨hc',hc'0⟩:=mem_filter.mp hc'
    have htracec:(y c) 1=c*y c 0:=(htrace c _).2 (by simp)
    have htracec':(y c') 1=c'*y c' 0:=(htrace c' _).2 (by simp)
    have htc:=homogeneous_infinity_pole_tangent F c (y c) (hy c) hc0 htracec (ht c hc).1 (ht c hc).2
    have htc':=homogeneous_infinity_pole_tangent F c' (y c') (hy c') hc'0 htracec' (ht c' hc').1 (ht c' hc').2
    exact tangent_trace_unique F hq han (by
      rintro ⟨v,hv,hz,hg,h2⟩
      exact hI v hv ⟨hz,hg,h2⟩) c c' _ _ htc htc'
  have hSBA:SBA.card ≤ (criticalValues F).card:=by
    apply card_le_card
    intro c hc
    obtain ⟨hc,hc0⟩:=mem_filter.mp hc
    have hc1:(y c) 1=c*y c 0:=(htrace c _).2 (by simp)
    have h:=homogeneous_finite_pole_critical F hF hA c (y c) hc0 hc1 (ht c hc).1 (ht c hc).2
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  have hEq:(heavyC B).card=SBI.card+SBA.card:=by
    rw [←card_filter_add_card_filter_not (s:=heavyC B) (p:=fun c=>y c 0=0)]
  omega

theorem arbitrary_trace_parameter_bound
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (hq:3 < Fintype.card K)
    (hA:NoAffineSingular F) (hI:NoInfinitySingular F)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (L:K→(Fin 5→K)≃ₗ[K](Fin 5→K)) (htrace:∀ c,MapsTrace (L c) c)
    (B:Finset (K×K×K))
    (er es eh:K→Fin 4→K) (hspan:∀ c,spansLayer 0 (er c) (es c) (eh c))
    (n k:K→K) (hn:∀ c,n c≠0) (hk:∀ c,k c≠0)
    (hS:∀ P∈B,P.2.1≠0)
    (hden:∀ P∈B,P.2.2^2+n P.1*P.2.1^3≠0)
    (hz:∀ P∈B,eval (L P.1 (Fin.cons 1 (twistPointT (er P.1) (es P.1) (eh P.1)
      (n P.1) (k P.1) P.2.1 P.2.2))) (homogenize3 F)=0):
    B.card ≤ ((criticalValues F).card+13)*(Fintype.card K)^2:=by
  classical
  have hhc:=arbitrary_heavy_trace_card F hF hq hA hI han L htrace B er es eh hspan n k hn hk hS hden hz
  rw [show B.card=∑ c∈(univ:Finset K),(B.filter fun P=>P.1=c).card from
    card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun P _=>mem_univ _)]
  calc
    _ ≤ ∑ c:K,(12*Fintype.card K+if c∈heavyC B then (Fintype.card K)^2 else 0):=by
      apply sum_le_sum
      intro c _
      by_cases hc:c∈heavyC B
      · rw [if_pos hc]
        exact (row_card_trivial B c).trans (by omega)
      · rw [if_neg hc,add_zero]
        exact row_card_light B c hc
    _=12*(Fintype.card K)^2+(heavyC B).card*(Fintype.card K)^2:=by
      rw [sum_add_distrib]
      simp [Finset.sum_ite_mem,pow_two,mul_left_comm,mul_comm,mul_assoc]
    _ ≤ ((criticalValues F).card+13)*(Fintype.card K)^2:=by
      have hh:=Nat.mul_le_mul_right ((Fintype.card K)^2) hhc
      rw [show (criticalValues F).card+13=12+((criticalValues F).card+1) by omega,add_mul]
      exact Nat.add_le_add_left hh _

end TwistNewGreen68FinitePole
end

/-! Inlined helper: ArbitraryProjectiveTwistPacking -/
section

namespace TwistNewGreen68FinitePole
open Finset MvPolynomial TwistNewGreen68SmoothPole TwistNewGreen68VaryingPole TwistNewGreen68LightHomogenize
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

/-- All projective twist contacts follow one of the explicit conic
parameters or the four exceptional one-parameter families. A may be
arbitrary sparse; the bound does not assume equal slice sizes. -/
theorem full_arbitrary_pole_twist_bound
    (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (hq:3 < Fintype.card K)
    (hA:NoAffineSingular F) (hI:NoInfinitySingular F)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (L:K→(Fin 5→K)≃ₗ[K](Fin 5→K)) (htrace:∀ c,MapsTrace (L c) c)
    (er es eh:K→Fin 4→K) (hspan:∀ c,spansLayer 0 (er c) (es c) (eh c))
    (n k:K→K) (hn:∀ c,n c≠0) (hk:∀ c,k c≠0)
    (A:Finset (Fin 4→K))
    (hAz:∀ a∈A,eval a F=0)
    (hcover:∀ a∈A,∃ c r s h w:K,r*h^2+n c*s^3+k c*r*s*w=0 ∧
      let y:=point (L c) (er c) (es c) (eh c) r s h w
      y 0≠0 ∧ a=dehom y):
    A.card ≤ ((criticalValues F).card+17)*(Fintype.card K)^2:=by
  classical
  let G:=homogenize3 F
  have hG:=homogenize3_hom F
  let Y:=fun P:K×K×K=>L P.1 (Fin.cons 1 (twistPointT (er P.1) (es P.1) (eh P.1)
      (n P.1) (k P.1) P.2.1 P.2.2))
  let B:Finset (K×K×K):=univ.filter fun P=>
    P.2.1≠0 ∧ P.2.2^2+n P.1*P.2.1^3≠0 ∧ eval (Y P) G=0
  let X:=fun P:K×Fin 4×K=>dehom (exceptionalPoint (L P.1) (er P.1) (es P.1) (eh P.1) (n P.1) P.2.1 P.2.2)
  let E:Finset (Fin 4→K):=univ.image X
  have hB:B.card ≤ ((criticalValues F).card+13)*(Fintype.card K)^2:=by
    apply arbitrary_trace_parameter_bound F hF hq hA hI han L htrace B er es eh hspan n k hn hk
    · intro P hP
      exact (mem_filter.mp hP).2.1
    · intro P hP
      exact (mem_filter.mp hP).2.2.1
    · intro P hP
      exact (mem_filter.mp hP).2.2.2
  have hE:E.card ≤ 4*(Fintype.card K)^2:=by
    apply card_image_le.trans
    simp only [card_univ,Fintype.card_prod,Fintype.card_fin]
    ring_nf; omega
  have hsub:A⊆B.image (fun P=>dehom (Y P))∪E:=by
    intro a ha
    obtain ⟨c,r,s,h,w,he,hy0,hay⟩:=hcover a ha
    let y:=point (L c) (er c) (es c) (eh c) r s h w
    have hy:y=y 0•Fin.cons 1 a:=by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [Pi.smul_apply,smul_eq_mul]
      · simp [hay,y,dehom,Pi.smul_apply,smul_eq_mul]
        field_simp [hy0]
    have hyF:eval y G=0:=by
      rw [hy,hom_eval_smul _ 3 hG]
      change y 0 ^ 3 * eval (Fin.cons 1 a) (homogenize3 F)=0
      rw [homogenize3_affine_eval F hF a,hAz a ha,mul_zero]
    by_cases hex:r=0∨s=0∨w=0
    · obtain ⟨j,t,H⟩:=projective_exception_cover (L c) (er c) (es c) (eh c) (n c) (k c)
          (hn c) r s h w he hy0 hex
      apply mem_union.mpr
      right
      apply mem_image.mpr
      exact ⟨(c,j,t),mem_univ _,by simpa [X,hay] using H.symm⟩
    · push_neg at hex
      obtain ⟨S,T,hS,hden,H⟩:=projective_interior_cover (L c) (er c) (es c) (eh c)
        (n c) (k c) (hk c) r s h w he hex.1 hex.2.1 hex.2.2
      have hY:Y (c,S,T)=w⁻¹•y:=H
      have hYZ:eval (Y (c,S,T)) G=0:=by
        rw [hY,hom_eval_smul _ 3 hG,hyF,mul_zero]
      apply mem_union.mpr
      left
      apply mem_image.mpr
      refine ⟨(c,S,T),mem_filter.mpr ⟨mem_univ _,hS,hden,hYZ⟩,?_⟩
      rw [hY,dehom_scale _ _ (inv_ne_zero hex.2.2)]
      exact hay.symm
  calc
    A.card ≤ (B.image (fun P=>dehom (Y P))∪E).card:=card_le_card hsub
    _ ≤ (B.image (fun P=>dehom (Y P))).card+E.card:=card_union_le _ _
    _ ≤ B.card+E.card:=Nat.add_le_add_right card_image_le _
    _ ≤ ((criticalValues F).card+13)*(Fintype.card K)^2+4*(Fintype.card K)^2:=Nat.add_le_add hB hE
    _=((criticalValues F).card+17)*(Fintype.card K)^2:=by ring

end TwistNewGreen68FinitePole
end

/-! Inlined helper: UniformOriginalTwistBound -/
section

/-! Unconditional uniform quadratic bound for sparse point sets of
the original nonsingular-at-rational-points affine cubic with arbitrary
trace-dependent projective square-twist model coverage. No common pole,
no rational family, no separate conic-contact cover, no density.
Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68FinitePole
open TwistNewGreen68SmoothPole TwistNewGreen68VaryingPole TwistNewGreen68LightHomogenize TwistNewGreen68CriticalTrace

lemma criticalValue_finset_compare {K:Type*} [Field K] [Fintype K] [DecidableEq K]
    (F:MvPolynomial (Fin 4) K):
    criticalValues F=criticalTraceFinset F:=by
  classical
  ext c
  rw [mem_criticalTraceFinset]
  simp [criticalValues,CriticalTrace,criticalTraceSet]

theorem uniform_actual_projective_twist_bound :
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime],3 < p→
    ∀ (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
    (¬∃ x:Fin 4→ZMod p,eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0)→
    (¬∃ v:Fin 4→ZMod p,v≠0 ∧ eval v (part F 3)=0 ∧
      (∀ j,eval v (pderiv j (part F 3))=0) ∧ eval v (part F 2)=0)→
    (∀ w:Fin 4→ZMod p,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)→
    ∀ (L:ZMod p→(Fin 5→ZMod p)≃ₗ[ZMod p](Fin 5→ZMod p)),(∀ c,MapsTrace (L c) c)→
    ∀ (er es eh:ZMod p→Fin 4→ZMod p),(∀ c,spansLayer 0 (er c) (es c) (eh c))→
    ∀ (n k:ZMod p→ZMod p),(∀ c,n c≠0)→(∀ c,k c≠0)→
    ∀ (A:Finset (Fin 4→ZMod p)),(∀ a∈A,eval a F=0)→
    (∀ a∈A,∃ c r s h w:ZMod p,r*h^2+n c*s^3+k c*r*s*w=0 ∧
      let y:=point (L c) (er c) (es c) (eh c) r s h w
      y 0≠0 ∧ a=dehom y)→
    A.card ≤ C*p^2:=by
  obtain ⟨C,hC⟩:=uniform_prime_critical_value_bound 3
  refine ⟨C+17,?_⟩
  intro p _ hp F hF hA hI han L htrace er es eh hspan n k hn hk A hAz hcover
  have hq:3 < Fintype.card (ZMod p):=by simpa [ZMod.card] using hp
  have hh:=full_arbitrary_pole_twist_bound F hF hq
    (fun x hx=>hA ⟨x,hx⟩) (fun v hv h=>hI ⟨v,hv,h⟩) han
    L htrace er es eh hspan n k hn hk A hAz hcover
  have hc:(criticalValues F).card ≤ C:=by
    rw [criticalValue_finset_compare]
    exact hC p F hF
  exact (by simpa [ZMod.card] using hh : A.card ≤ ((criticalValues F).card+17)*p^2).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hc _))

end TwistNewGreen68FinitePole
end

/-! Inlined helper: TwistCoveredTraceTrim -/
section

/-! Remove all occupied trace rows that are wholly covered by a
projective square-twist carrier, choosing independently a chart for
each trace. Uniform quadratic loss for the union, and every retained
row has no such cover. Credit @eetswa7 with OpenAI Dot agents. -/
open Finset MvPolynomial
namespace TwistNewGreen68FinitePole
open TwistNewGreen68SmoothPole TwistNewGreen68VaryingPole
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def defaultTraceChart (c:K):(Fin 5→K)≃ₗ[K](Fin 5→K) where
  toFun z i := if i=1 then z i+c*z 0 else z i
  invFun z i := if i=1 then z i-c*z 0 else z i
  left_inv z := by
    funext i
    fin_cases i <;> simp <;> ring
  right_inv z := by
    funext i
    fin_cases i <;> simp <;> ring
  map_add' x y:=by
    funext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' a x:=by
    funext i
    fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring

theorem defaultTraceChart_maps (c:K):MapsTrace (defaultTraceChart c) c:=by
  intro z
  change z 1+c*z 0=c*z 0 ↔ z 1=0
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h,zero_add]

lemma default_trace_axes : spansLayer (0:K) (Pi.single 1 1) (Pi.single 2 1) (Pi.single 3 1):=by
  intro w hw
  have hw0:w 0=0:=by simpa using hw
  refine ⟨w 1,w 2,w 3,?_⟩
  funext i
  fin_cases i <;> simp [Pi.single_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hw0]

private def TwistCoveredTrace (A:Finset (Fin 4→K)) (c:K):Prop:=
  ∃ (L:(Fin 5→K)≃ₗ[K](Fin 5→K)) (er es eh:Fin 4→K) (n k:K),
    MapsTrace L c ∧ spansLayer 0 er es eh ∧ n≠0 ∧ k≠0 ∧
    ∀ a∈A,a 0=c→∃ r s h w:K,r*h^2+n*s^3+k*r*s*w=0 ∧
      let y:=point L er es eh r s h w
      y 0≠0 ∧ a=dehom y

theorem uniform_twist_covered_trace_trim:
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime],3 < p→
    ∀ (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
    (¬∃ x:Fin 4→ZMod p,eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0)→
    (¬∃ v:Fin 4→ZMod p,v≠0 ∧ eval v (part F 3)=0 ∧
      (∀ j,eval v (pderiv j (part F 3))=0) ∧ eval v (part F 2)=0)→
    (∀ w:Fin 4→ZMod p,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)→
    ∀ (A:Finset (Fin 4→ZMod p)),(∀ a∈A,eval a F=0)→
    ∃ B:Finset (Fin 4→ZMod p),B⊆A ∧ A.card ≤ B.card+C*p^2 ∧
      ∀ a∈B,¬TwistCoveredTrace B (a 0):=by
  classical
  obtain ⟨C,hC⟩:=uniform_actual_projective_twist_bound
  refine ⟨C,?_⟩
  intro p _ hp F hF hA hI han A hAz
  let B:=A.filter fun a=>¬TwistCoveredTrace A (a 0)
  let D:=A.filter fun a=>TwistCoveredTrace A (a 0)
  have he(c:ZMod p):∃ (L:(Fin 5→ZMod p)≃ₗ[ZMod p](Fin 5→ZMod p)) (er es eh:Fin 4→ZMod p) (n k:ZMod p),
    MapsTrace L c ∧ spansLayer 0 er es eh ∧ n≠0 ∧ k≠0 ∧
    (TwistCoveredTrace A c→∀ a∈A,a 0=c→∃ r s h w:ZMod p,r*h^2+n*s^3+k*r*s*w=0 ∧
      let y:=point L er es eh r s h w
      y 0≠0 ∧ a=dehom y):=by
    by_cases hc:TwistCoveredTrace A c
    · obtain ⟨L,er,es,eh,n,k,hL,hs,hn,hk,hcov⟩:=hc
      exact ⟨L,er,es,eh,n,k,hL,hs,hn,hk,fun _=>hcov⟩
    · exact ⟨defaultTraceChart c,Pi.single 1 1,Pi.single 2 1,Pi.single 3 1,1,1,
        defaultTraceChart_maps c,default_trace_axes,one_ne_zero,one_ne_zero,
        fun h=>False.elim (hc h)⟩
  choose L er es eh n k hL hs hn hk hcov using he
  have hD:D.card ≤ C*p^2:=by
    apply hC p hp F hF hA hI han L hL er es eh hs n k hn hk D
    · intro a ha
      exact hAz a (mem_filter.mp ha).1
    · intro a ha
      obtain ⟨haA,haG⟩:=mem_filter.mp ha
      obtain ⟨r,s,h,w,he,hyw,hay⟩:=hcov (a 0) haG a haA rfl
      exact ⟨a 0,r,s,h,w,he,hyw,hay⟩
  have hBA:B⊆A:=filter_subset _ _
  refine ⟨B,hBA,?_ ,?_⟩
  · have he:A.card=B.card+D.card:=by
      simpa [B,D,Nat.add_comm] using (card_filter_add_card_filter_not (s:=A) (fun a=>TwistCoveredTrace A (a 0))).symm
    omega
  · intro a ha hgood
    have hbad:¬TwistCoveredTrace A (a 0):=(mem_filter.mp ha).2
    apply hbad
    obtain ⟨L,er,es,eh,n,k,hL,hs,hn,hk,hcov⟩:=hgood
    refine ⟨L,er,es,eh,n,k,hL,hs,hn,hk,?_⟩
    intro b hb hb0
    have hbB:b∈B:=mem_filter.mpr ⟨hb,by simpa [hb0] using hbad⟩
    exact hcov b hbB hb0

end TwistNewGreen68FinitePole
end

/-! Inlined helper: ExactSmoothTraceReduction -/
section

/-! Credit @eetswa7 with OpenAI Dot agents.
Experimental exact-parent wrapper using verified local helper modules.
Before upstream submission inline helpers and use only permitted imports;
not original-checker accepted. -/
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1
open MvPolynomial Finset
open TwistNewGreen68CriticalTrace TwistNewGreen68FinitePole TwistNewGreen68SmoothPole

/-- All finite affine critical trace slices have been removed.
Binary anisotropy is absent along the fixed common infinity line. -/
def H1 : Prop :=
  ∀ ε:ℝ,0 < ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3 < p→
    ∀ B:Finset (Fin 4→ZMod p), Green68.MeetsLinesInAtMost 2 B→
    ∀ F:MvPolynomial (Fin 4) (ZMod p),Irreducible F→F.totalDegree=3→
      (¬∃ a:Fin 4→ZMod p,eval a F=0 ∧ ∀ j,eval a (pderiv j F)=0)→
      (¬∃ v:Fin 4→ZMod p,v≠0 ∧ eval v (homogeneousComponent 3 F)=0 ∧
        (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧
        eval v (homogeneousComponent 2 F)=0)→
      (let G : MvPolynomial (Fin 5) (ZMod p) :=
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^3*rename Fin.succ (homogeneousComponent 0 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^2*rename Fin.succ (homogeneousComponent 1 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))*rename Fin.succ (homogeneousComponent 2 F) +
         rename Fin.succ (homogeneousComponent 3 F);
       ¬∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
        letI : Field E := hE
        letI : Fintype E := hEfin
        ∃ (_:CharP E p) (i:ZMod p→+*E), (Fintype.card E=p^2 ∨ Fintype.card E=p^3) ∧
          ∃ v:Fin 5→E,v≠0 ∧ eval₂ i v G=0 ∧ ∀ j,eval₂ i v (pderiv j G)=0)→
      (∀ x∈B,eval x F=0)→
      (¬ ∀ w:Fin 4→ZMod p,w 0=0→w 3=0→w≠0→eval w (homogeneousComponent 3 F)≠0)→
      (∀ x∈B,x 0∉TwistNewGreen68CriticalTrace.criticalTraceSet F)→(B.card:ℝ) ≤ C*(p:ℝ)^(2+ε)

/-- Binary anisotropy holds. Finite critical slices and all trace rows
admitting a projective square-twist cover have been removed. -/
def H2 : Prop :=
  ∀ ε:ℝ,0 < ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3 < p→
    ∀ B:Finset (Fin 4→ZMod p), Green68.MeetsLinesInAtMost 2 B→
    ∀ F:MvPolynomial (Fin 4) (ZMod p),Irreducible F→F.totalDegree=3→
      (¬∃ a:Fin 4→ZMod p,eval a F=0 ∧ ∀ j,eval a (pderiv j F)=0)→
      (¬∃ v:Fin 4→ZMod p,v≠0 ∧ eval v (homogeneousComponent 3 F)=0 ∧
        (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧
        eval v (homogeneousComponent 2 F)=0)→
      (let G : MvPolynomial (Fin 5) (ZMod p) :=
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^3*rename Fin.succ (homogeneousComponent 0 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^2*rename Fin.succ (homogeneousComponent 1 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))*rename Fin.succ (homogeneousComponent 2 F) +
         rename Fin.succ (homogeneousComponent 3 F);
       ¬∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
        letI : Field E := hE
        letI : Fintype E := hEfin
        ∃ (_:CharP E p) (i:ZMod p→+*E), (Fintype.card E=p^2 ∨ Fintype.card E=p^3) ∧
          ∃ v:Fin 5→E,v≠0 ∧ eval₂ i v G=0 ∧ ∀ j,eval₂ i v (pderiv j G)=0)→
      (∀ x∈B,eval x F=0)→
      (∀ w:Fin 4→ZMod p,w 0=0→w 3=0→w≠0→eval w (homogeneousComponent 3 F)≠0)→
      (∀ x∈B,x 0∉TwistNewGreen68CriticalTrace.criticalTraceSet F)→
      (∀ x∈B,¬TwistNewGreen68FinitePole.TwistCoveredTrace B (x 0))→(B.card:ℝ) ≤ C*(p:ℝ)^(2+ε)

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R2.H2 := by
  classical
  intro h1 h2 ε hε
  obtain ⟨C1,hC1⟩:=h1 ε hε
  obtain ⟨C2,hC2⟩:=h2 ε hε
  obtain ⟨K,hK⟩:=uniform_finite_critical_trace_trim
  obtain ⟨T,hT⟩:=uniform_twist_covered_trace_trim
  refine ⟨max C1 C2+(K:ℝ)+T,?_⟩
  intro p _ hp B hcap F hf hF hA hI hExt hB
  obtain ⟨S,hSB,hScap,hcard,hnocrit⟩:=hK p F hF.le B hcap
  have hSzero:∀ a∈S,eval a F=0:=fun a ha=>hB a (hSB ha)
  have hp1:(1:ℝ) ≤ (p:ℝ):=by exact_mod_cast (show 1 ≤ p by omega)
  have hpow:(p:ℝ)^2 ≤ (p:ℝ)^(2+ε):=by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num;linarith)
  have hpow0:0 ≤ (p:ℝ)^(2+ε):=Real.rpow_nonneg (by positivity) _
  have hcardR:(B.card:ℝ) ≤ (S.card:ℝ)+(K:ℝ)*(p:ℝ)^2:=by exact_mod_cast hcard
  have hKpow:(K:ℝ)*(p:ℝ)^2 ≤ (K:ℝ)*(p:ℝ)^(2+ε):=mul_le_mul_of_nonneg_left hpow (by positivity)
  have hTpow:(T:ℝ)*(p:ℝ)^2 ≤ (T:ℝ)*(p:ℝ)^(2+ε):=mul_le_mul_of_nonneg_left hpow (by positivity)
  by_cases han:∀ w:Fin 4→ZMod p,w 0=0→w 3=0→w≠0→eval w (homogeneousComponent 3 F)≠0
  · obtain ⟨A,hAS,hcard',hbad⟩:=hT p hp F hF.le hA hI han S hSzero
    have hAcap:Green68.MeetsLinesInAtMost 2 A:=by
      intro X hX hc
      exact hScap X (hX.trans hAS) hc
    have hAz:∀ a∈A,eval a F=0:=fun a ha=>hSzero a (hAS ha)
    have hAnocrit:∀ a∈A,a 0∉criticalTraceSet F:=fun a ha=>hnocrit a (hAS ha)
    have hbound:=hC2 p hp A hAcap F hf hF hA hI hExt hAz han hAnocrit hbad
    have hcardR':(S.card:ℝ) ≤ (A.card:ℝ)+(T:ℝ)*(p:ℝ)^2:=by exact_mod_cast hcard'
    have hm:=mul_le_mul_of_nonneg_right (le_max_right C1 C2) hpow0
    linarith
  · have hbound:=hC1 p hp S hScap F hf hF hA hI hExt hSzero han hnocrit
    have hm:=mul_le_mul_of_nonneg_right (le_max_left C1 C2) hpow0
    have ht0:0 ≤ (T:ℝ)*(p:ℝ)^(2+ε):=mul_nonneg (by positivity) hpow0
    linarith

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1
end
