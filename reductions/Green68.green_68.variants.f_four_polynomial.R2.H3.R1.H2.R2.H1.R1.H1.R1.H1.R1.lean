import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H1_R1
import Mathlib

section
/- Copied from Green68ProjectiveChartLossBound.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Local official reduction support. Credit @eetswa7 with OpenAI Dot agents.
Arbitrary rational projective chart loses at most two q² points of a cap,
with no line-free hypothesis. -/
namespace Green68ProjectiveChartLossBound
open Finset
variable {K : Type*} [Field K]
theorem affine_equiv_collinear (f : (Fin 4→K) ≃ (Fin 4→K)) (D : (Fin 4→K)→(Fin 4→K))
    (hl : ∀ x v (t : K), f (x+t • v)=f x+t • D v)
    (S : Set (Fin 4→K)) (hS : Collinear K S) : Collinear K (f '' S) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simpa using hS
  · rw [collinear_iff_of_mem ha] at hS
    obtain ⟨v,hv⟩ := hS
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨f a,D v,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨s,hs⟩ := hv x hx
    change x=s • v+a at hs
    have hx' : x=a+s • v := by simpa [add_comm] using hs
    refine ⟨s,?_⟩
    change f x=s • D v+f a
    rw [hx',hl,add_comm]

theorem affine_equiv_cap (f : (Fin 4→K) ≃ (Fin 4→K)) (D : (Fin 4→K)→(Fin 4→K))
    (hl : ∀ x v (t : K), f.symm (x+t • v)=f.symm x+t • D v)
    (B : Finset (Fin 4→K)) (cap : (∀ S⊆B,S.card=3 → ¬ Collinear K (S : Set (Fin 4→K)))) :
    (∀ S⊆B.map f.toEmbedding,S.card=3 → ¬ Collinear K (S : Set (Fin 4→K))) := by
  classical
  intro S hS hcard hcol
  let T:=S.map f.symm.toEmbedding
  have hT : T⊆B := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_map.mp hx
    obtain ⟨z,hz,hzy⟩ := mem_map.mp (hS hy)
    have he : f z=y:=hzy
    have he' : f.symm y=x:=hxy
    rw [← he,f.symm_apply_apply] at he'
    simpa [← he'] using hz
  apply cap T hT (by simpa [T] using hcard)
  have h := affine_equiv_collinear f.symm D hl (S : Set (Fin 4→K)) hcol
  simpa [T] using h


end Green68ProjectiveChartLossBound
end

section
/- Copied from Green68FixedRCubicTop.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Credit @eetswa7 (AI-assisted). Exact fixed-r quadratic/cubic
coefficient decomposition of normalized cubic sheets. -/
namespace Green68FixedRCubicTop
open Finset MvPolynomial
variable {K:Type*} [Field K]

private noncomputable def qCoeff (Q:MvPolynomial (Fin 3) K) (r:K) (b c:ℕ) : K :=
  ∑ m∈Q.support, if m 1=b ∧ m 2=c then Q.coeff m*r^(m 0) else 0

lemma monomial_degree (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (m:Fin 3→₀ℕ) (hm:m∈Q.support) : m 0+m 1+m 2≤3 := by
  have hh:=(MvPolynomial.le_totalDegree hm).trans hQ
  simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hh

lemma qCoeff_top_constant (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (r:K) (b c:ℕ) (hbc:b+c=3) :
    qCoeff Q r b c=qCoeff Q 0 b c := by
  classical
  unfold qCoeff
  apply Finset.sum_congr rfl
  intro m hm
  split_ifs with h
  · have hd:=monomial_degree Q hQ m hm
    have hm0:m 0=0:=by omega
    simp [hm0]
  · rfl

private noncomputable def top (Q:MvPolynomial (Fin 3) K) (u v:K) : K :=
  qCoeff Q 0 3 0*u^3+qCoeff Q 0 2 1*u^2*v+qCoeff Q 0 1 2*u*v^2+qCoeff Q 0 0 3*v^3

theorem exact_expansion (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r u v:K) :
    eval ![r,u,v] Q =
      qCoeff Q r 0 0+qCoeff Q r 1 0*u+qCoeff Q r 0 1*v+
      qCoeff Q r 2 0*u^2+qCoeff Q r 1 1*u*v+qCoeff Q r 0 2*v^2+top Q u v := by
  classical
  unfold top
  rw [←qCoeff_top_constant Q hQ r 3 0 (by decide),
      ←qCoeff_top_constant Q hQ r 2 1 (by decide),
      ←qCoeff_top_constant Q hQ r 1 2 (by decide),
      ←qCoeff_top_constant Q hQ r 0 3 (by decide)]
  have ev : eval ![r,u,v] Q = ∑ m∈Q.support,Q.coeff m*(r^(m 0)*u^(m 1)*v^(m 2)) := by
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro m hm
    simp [Fin.prod_univ_three]
  rw [ev]
  simp only [qCoeff,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hd:=monomial_degree Q hQ m hm
  have hcases : (m 1=0∧m 2=0)∨(m 1=1∧m 2=0)∨(m 1=0∧m 2=1)∨
    (m 1=2∧m 2=0)∨(m 1=1∧m 2=1)∨(m 1=0∧m 2=2)∨
    (m 1=3∧m 2=0)∨(m 1=2∧m 2=1)∨(m 1=1∧m 2=2)∨(m 1=0∧m 2=3) := by omega
  rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|
    ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  all_goals simp [h1,h2] <;> ring


end Green68FixedRCubicTop
end

section
/- Copied from Green68LinearSubstitution.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Credit @eetswa7 (AI-assisted). Linear coordinate substitutions preserve
total degree, and invertible binary changes preserve the exact cap and
no-line hypotheses in normalized smooth sheets. -/
namespace Green68LinearSubstitution
open Finset MvPolynomial
variable {K:Type*} [Field K]

theorem degree_bind_le {σ τ:Type*} [Fintype σ]
    (f:σ→MvPolynomial τ K) (hf:∀ i,(f i).totalDegree≤1)
    (Q:MvPolynomial σ K) : (bind₁ f Q).totalDegree≤Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ i∈m.support,m i := by
      apply sum_le_sum
      intro i hi
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
    _ ≤ Q.totalDegree := by simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hm

theorem eval_bind {σ τ:Type*} (f:σ→MvPolynomial τ K)
    (Q:MvPolynomial σ K) (y:τ→K) : eval y (bind₁ f Q)=eval (fun i=>eval y (f i)) Q := by
  change aeval y (bind₁ f Q)=aeval (fun i=>aeval y (f i)) Q
  rw [aeval_bind₁]


end Green68LinearSubstitution
end

section
/- Copied from Green68CubicRootNormalization.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Credit @eetswa7 (AI-assisted). A rational root of the binary cubic
leading term allows an invertible direction change removing the pure
u³ term. Rootless leading cubic forbids every nonconstant fixed-r line
at nonzero r, regardless of lower terms. -/
namespace Green68CubicRootNormalization
open Finset MvPolynomial
open Green68FixedRCubicTop Green68LinearSubstitution
variable {K:Type*} [Field K]

theorem third_diff (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (r u v a b:K) :
    eval ![r,u+3*a,v+3*b] Q-3*eval ![r,u+2*a,v+2*b] Q+
      3*eval ![r,u+a,v+b] Q-eval ![r,u,v] Q=6*top Q a b := by
  rw [exact_expansion Q hQ,exact_expansion Q hQ,exact_expansion Q hQ,exact_expansion Q hQ]
  unfold top
  ring

theorem top_degreeOf (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (h:top Q 1 0=0) : Q.degreeOf 1≤2 := by
  classical
  have hC:qCoeff Q 0 3 0=0 := by simpa [top] using h
  apply degreeOf_le_iff.mpr
  intro m hm
  have hd:=monomial_degree Q hQ m hm
  by_contra! hn
  have hm0:m 0=0:=by omega
  have hm1:m 1=3:=by omega
  have hm2:m 2=0:=by omega
  unfold qCoeff at hC
  rw [Finset.sum_eq_single m] at hC
  · have hz:Q.coeff m=0:=by simpa [hm0,hm1,hm2] using hC
    exact (Finsupp.mem_support_iff.mp hm) hz
  · intro n hn hnm
    split_ifs with he
    · exfalso
      have hnd:=monomial_degree Q hQ n hn
      apply hnm
      ext i; fin_cases i
      · simp only [Fin.zero_eta] at *
        omega
      · exact he.1.trans hm1.symm
      · exact he.2.trans hm2.symm
    · rfl
  · exact fun hnm=>False.elim (hnm hm)


end Green68CubicRootNormalization
end

section
/- Copied from Green68TernaryCubicTop.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Credit @eetswa7 (AI-assisted). For genuinely nonquadric fixed-t
sections the third directional difference of Q is exactly its homogeneous
degree-three component; a rational root direction permits a quadratic
coordinate chart. -/
namespace Green68TernaryCubicTop
open Finset MvPolynomial
variable {K:Type*} [Field K]

private noncomputable def diff (Q:MvPolynomial (Fin 3) K) (r u v a b c:K) : K :=
  eval ![r+3*a,u+3*b,v+3*c] Q-3*eval ![r+2*a,u+2*b,v+2*c] Q+
    3*eval ![r+a,u+b,v+c] Q-eval ![r,u,v] Q

theorem third_diff_top (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r u v a b c:K) :
    diff Q r u v a b c=6*eval ![a,b,c] (homogeneousComponent 3 Q) := by
  classical
  have ev (x y z:K) : eval ![x,y,z] Q=
      ∑ m∈Q.support,Q.coeff m*(x^(m 0)*y^(m 1)*z^(m 2)) := by
    rw [MvPolynomial.eval_eq']
    apply sum_congr rfl; intro m hm; simp [Fin.prod_univ_three]
  have evtop : eval ![a,b,c] (homogeneousComponent 3 Q)=
      ∑ m∈Q.support,if m.degree=3 then Q.coeff m*(a^(m 0)*b^(m 1)*c^(m 2)) else 0 := by
    rw [homogeneousComponent_apply,map_sum,Finset.sum_filter]
    apply sum_congr rfl
    intro m hm
    split_ifs with h
    · rw [eval_monomial]
      simp [Finsupp.prod_fintype,Fin.prod_univ_three]
    · rfl
  simp only [diff,ev,evtop,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  have hd:=Green68FixedRCubicTop.monomial_degree Q hQ m hm
  have hdeg:m.degree=m 0+m 1+m 2 := by
    change m.sum (fun _ e=>e)=_
    rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_three]
  rw [hdeg]
  have h0:m 0≤3:=by omega
  have h1:m 1≤3:=by omega
  have h2:m 2≤3:=by omega
  interval_cases e0:m 0 <;> interval_cases e1:m 1 <;> interval_cases e2:m 2
  all_goals first | omega | (norm_num <;> ring)

theorem diff_independent (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r u v a b c:K) :
    diff Q r u v a b c=diff Q 0 0 0 a b c := by
  rw [third_diff_top Q hQ,third_diff_top Q hQ]

theorem degreeOf_u_from_diff (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (h6:(6:K)≠0) (h:diff Q 0 0 0 0 1 0=0) : Q.degreeOf 1≤2 := by
  have hh:=Green68CubicRootNormalization.third_diff Q hQ 0 0 0 1 0
  have he:6*Green68FixedRCubicTop.top Q 1 0=0 := by
    calc
      _ = diff Q 0 0 0 0 1 0 := by simpa [diff] using hh.symm
      _ = 0 := h
  exact Green68CubicRootNormalization.top_degreeOf Q hQ ((mul_eq_zero.mp he).resolve_left h6)


end Green68TernaryCubicTop
end

section
/- Copied from Green68FixedTNonquadric.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Credit @eetswa7 (AI-assisted). The fixed-t nonquadric hypothesis forces a
nonzero ternary homogeneous cubic direction. -/
namespace Green68FixedTNonquadric
open Finset MvPolynomial
open Green68TernaryCubicTop
variable {K:Type*} [Field K]

private noncomputable def coef3 (Q:MvPolynomial (Fin 3) K) (a b c:ℕ) : K :=
  ∑ m∈Q.support,if m 0=a ∧ m 1=b ∧ m 2=c then Q.coeff m else 0

theorem quadratic_eval (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤2) (x y z:K) :
    eval ![x,y,z] Q =
      coef3 Q 0 0 0+coef3 Q 1 0 0*x+coef3 Q 0 1 0*y+coef3 Q 0 0 1*z+
      coef3 Q 2 0 0*x^2+coef3 Q 0 2 0*y^2+coef3 Q 0 0 2*z^2+
      coef3 Q 1 1 0*x*y+coef3 Q 1 0 1*x*z+coef3 Q 0 1 1*y*z := by
  classical
  have ev:eval ![x,y,z] Q=∑ m∈Q.support,Q.coeff m*(x^(m 0)*y^(m 1)*z^(m 2)) := by
    rw [MvPolynomial.eval_eq']
    apply sum_congr rfl; intro m hm; simp [Fin.prod_univ_three]
  rw [ev]
  simp only [coef3,Finset.sum_mul,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have hd:m 0+m 1+m 2≤2 := by
    have hh:=(MvPolynomial.le_totalDegree hm).trans hQ
    simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hh
  have h0:m 0≤2:=by omega
  have h1:m 1≤2:=by omega
  have h2:m 2≤2:=by omega
  interval_cases e0:m 0 <;> interval_cases e1:m 1 <;> interval_cases e2:m 2
  all_goals first | omega | (simp <;> ring)


end Green68FixedTNonquadric
end

section
/- Copied from Green68RootedBinaryPencil.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Credit @eetswa7 (AI-assisted). In the root-aligned binary cubic
residual, fixed r,v gives a binary quadratic in t,u. Its determinant
has the special form r*(A*r+B*v+C)-b². If nontrivial, singular fibres
cost at most 6p² cap points; if globally zero, F is affine in u. -/
namespace Green68RootedBinaryPencil
open Finset MvPolynomial
open Green68FixedRCubicTop
variable {K:Type*} [Field K]

theorem qCoeff_quad_affine (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r:K) :
    qCoeff Q r 2 0=(qCoeff Q 1 2 0-qCoeff Q 0 2 0)*r+qCoeff Q 0 2 0 := by
  classical
  simp only [qCoeff,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  by_cases h:m 1=2∧m 2=0
  · have hd:=monomial_degree Q hQ m hm
    have hh:m 0=0∨m 0=1:=by omega
    rcases hh with h0|h0 <;> simp [h,h0]
  · simp [h]

theorem no_u_cubic (Q:MvPolynomial (Fin 3) K) (hd:Q.degreeOf 1≤2) :
    qCoeff Q 0 3 0=0 := by
  classical
  unfold qCoeff
  apply sum_eq_zero
  intro m hm
  have hh: m 1≤2:=(degreeOf_le_iff.mp hd) m hm
  have h:m 1≠3:=by omega
  simp [h]


end Green68RootedBinaryPencil
end

section
/- Copied from Green68FixedTRootUQuadratic.lean (private @eetswa7, AI-assisted research; original attribution retained). -/
open Finset MvPolynomial
open Green68FixedRCubicTop Green68FixedTNonquadric Green68RootedBinaryPencil
namespace Green68FixedTRootUQuadratic
variable {K:Type*} [Field K]

private noncomputable def embedP (P:MvPolynomial (Fin 2) K) : MvPolynomial (Fin 3) K :=
  rename (fun i:Fin 2=>i.succ) P
private noncomputable def p2 (P:MvPolynomial (Fin 2) K) : K := coef3 (embedP P) 0 2 0
private noncomputable def p1 (P:MvPolynomial (Fin 2) K) (v:K) : K :=
  coef3 (embedP P) 0 1 0+coef3 (embedP P) 0 1 1*v

theorem embedP_eval (P:MvPolynomial (Fin 2) K) (u v:K) :
    eval ![0,u,v] (embedP P)=eval ![u,v] P := by
  unfold embedP
  rw [eval_rename]
  congr 1

theorem P_expand (P:MvPolynomial (Fin 2) K) (hP:P.totalDegree≤2) (u v:K) :
    eval ![u,v] P=p2 P*u^2+p1 P v*u+eval ![0,v] P := by
  have hd:(embedP P).totalDegree≤2 := (totalDegree_rename_le _ _).trans hP
  rw [←embedP_eval P u v,←embedP_eval P 0 v,quadratic_eval _ hd,quadratic_eval _ hd]
  unfold p2 p1
  ring

private noncomputable def q2 (Q:MvPolynomial (Fin 3) K) (r v:K) : K :=
  qCoeff Q r 2 0+qCoeff Q 0 2 1*v
private noncomputable def q1 (Q:MvPolynomial (Fin 3) K) (r v:K) : K :=
  qCoeff Q r 1 0+qCoeff Q r 1 1*v+qCoeff Q 0 1 2*v^2

theorem Q_expand (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (hu:Q.degreeOf 1≤2) (r u v:K) :
    eval ![r,u,v] Q=q2 Q r v*u^2+q1 Q r v*u+eval ![r,0,v] Q := by
  rw [exact_expansion Q hQ r u v,exact_expansion Q hQ r 0 v]
  unfold q2 q1 top
  rw [no_u_cubic Q hu]
  ring

theorem q2_affine (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r v:K) :
    q2 Q r v=(qCoeff Q 1 2 0-qCoeff Q 0 2 0)*r+qCoeff Q 0 2 1*v+qCoeff Q 0 2 0 := by
  rw [q2,qCoeff_quad_affine Q hQ]
  ring


end Green68FixedTRootUQuadratic
end

section
/- Copied from Green68PencilSimple.lean (private @eetswa7, AI-assisted research; original attribution retained). -/
/-! Credit @eetswa7 (AI-assisted, matrix_diagonal_bridge).
A simple rational generalized eigenvalue of a symmetric ternary pencil
forces a nonisotropic eigenvector and simultaneous 1+2 block form. -/
open Matrix Polynomial
namespace Green68PencilSimple
variable {K:Type*} [Field K]
private abbrev Mat (K:Type*) := Matrix (Fin 3) (Fin 3) K

end Green68PencilSimple
end

section
/- Copied from Green68PencilCapTransport.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Credit @eetswa7 (AI-assisted), matrix_diagonal_bridge.
Invertible fixed-label ternary congruence preserves exact Green68 cap and line-free
hypotheses and cubic degree. A zero pencil pivot is a coordinate-linear graph;
the other branch separates a single quadratic coordinate from a binary pencil. -/
open Matrix Finset MvPolynomial
open Green68PencilSimple
namespace Green68PencilCapTransport
variable {K:Type*} [Field K]

private def lift (S:Mat K) (x:Fin 4→K) : Fin 4→K :=
  Fin.cons (x 0) (S*ᵥFin.tail x)

lemma lift_comp (S T:Mat K) (x:Fin 4→K) : lift S (lift T x)=lift (S*T) x := by
  simp [lift,Matrix.mulVec_mulVec]

lemma lift_one (x:Fin 4→K) : lift (1:Mat K) x=x := by
  simp [lift,Matrix.one_mulVec,Fin.cons_self_tail]

private noncomputable def liftEquiv (S:Mat K) (hS:S.det≠0) : (Fin 4→K) ≃ (Fin 4→K) where
  toFun:=lift S
  invFun:=lift S⁻¹
  left_inv:=by
    intro x
    rw [lift_comp,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS),lift_one]
  right_inv:=by
    intro x
    rw [lift_comp,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS),lift_one]

lemma lift_line (S:Mat K) (x v:Fin 4→K) (s:K) :
    lift S (x+s•v)=lift S x+s•lift S v := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [lift,Pi.add_apply,Pi.smul_apply]
  · simp [lift,Fin.tail,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply]
    ring

lemma lift_zero (S:Mat K) : lift S (0:Fin 4→K)=0 := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [lift]
  · simp [lift,Fin.tail,Matrix.mulVec,dotProduct]


end Green68PencilCapTransport
end

section
/- Copied from Green68PolynomialGraphAffineTransport.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Affine transports of cubic polynomial graphs, including choosing a
rational root direction of the homogeneous cubic part as the middle variable.
Credit @eetswa7 with OpenAI Dot agents. -/
namespace Green68PolynomialGraphAffineTransport
open Finset MvPolynomial Matrix
open Green68PencilSimple Green68PencilCapTransport Green68TernaryCubicTop
variable {K:Type*} [Field K]

private def shift (c:Fin 3→K) : Fin 4→K := Fin.cons 0 c
private def aff (S:Mat K) (c:Fin 3→K) (x:Fin 4→K) : Fin 4→K := lift S x+shift c

private noncomputable def affEquiv (S:Mat K) (hS:S.det≠0) (c:Fin 3→K) :
    (Fin 4→K) ≃ (Fin 4→K) where
  toFun := aff S c
  invFun := fun x=> (liftEquiv S hS).symm (x-shift c)
  left_inv := by
    intro x
    change (liftEquiv S hS).symm (lift S x+shift c-shift c)=x
    rw [add_sub_cancel_right]
    exact (liftEquiv S hS).symm_apply_apply x
  right_inv := by
    intro x
    change (liftEquiv S hS) ((liftEquiv S hS).symm (x-shift c))+shift c=x
    rw [Equiv.apply_symm_apply,sub_add_cancel]

theorem aff_line (S:Mat K) (c:Fin 3→K) (x v:Fin 4→K) (s:K) :
    aff S c (x+s•v)=aff S c x+s•lift S v := by
  unfold aff
  rw [lift_line]
  abel

private noncomputable def subVar (S:Mat K) (c:Fin 3→K) (i:Fin 3) : MvPolynomial (Fin 3) K :=
  (∑ j:Fin 3,C (S i j)*X j)+C (c i)

private noncomputable def pull (S:Mat K) (c:Fin 3→K) (P:MvPolynomial (Fin 3) K) :
    MvPolynomial (Fin 3) K := bind₁ (subVar S c) P

theorem subVar_degree (S:Mat K) (c:Fin 3→K) (i:Fin 3) : (subVar S c i).totalDegree≤1 := by
  unfold subVar
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro j hj
    exact (totalDegree_mul _ _).trans (by simp)
  · simp

theorem pull_degree (S:Mat K) (c:Fin 3→K) (P:MvPolynomial (Fin 3) K) :
    (pull S c P).totalDegree≤P.totalDegree :=
  Green68LinearSubstitution.degree_bind_le _ (subVar_degree S c) P

theorem pull_eval (S:Mat K) (c:Fin 3→K) (P:MvPolynomial (Fin 3) K) (x:Fin 3→K) :
    eval x (pull S c P)=eval (S*ᵥx+c) P := by
  rw [pull,Green68LinearSubstitution.eval_bind]
  congr 2
  funext i
  simp [subVar,Matrix.mulVec,dotProduct,Pi.add_apply]

lemma aff_head (S:Mat K) (c:Fin 3→K) (x:Fin 4→K) : aff S c x 0=x 0 := by simp [aff,lift,shift,Pi.add_apply]
lemma aff_tail (S:Mat K) (c:Fin 3→K) (x:Fin 4→K) : Fin.tail (aff S c x)=S*ᵥFin.tail x+c := by
  funext i
  simp [aff,lift,shift,Fin.tail,Pi.add_apply]

theorem graph_transport (S:Mat K) (hS:S.det≠0) (c:Fin 3→K)
    (P:MvPolynomial (Fin 3) K) (B:Finset (Fin 4→K))
    (cap:∀ T⊆B,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hg:∀ x∈B,x 0=eval (Fin.tail x) P) :
    ∃ V:Finset (Fin 4→K),V.card=B.card ∧
      (∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧
      ∀ y∈V,y 0=eval (Fin.tail y) (pull S c P) := by
  classical
  let e:=affEquiv S hS c
  let V:=B.map e.symm.toEmbedding
  refine ⟨V,card_map _,?_,?_⟩
  · exact Green68ProjectiveChartLossBound.affine_equiv_cap e.symm (lift S) (aff_line S c) B cap
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    let z:=e.symm x
    have he:aff S c z=x:=e.apply_symm_apply x
    have h0:z 0=x 0:=by rw [←he,aff_head]
    have ht:S*ᵥFin.tail z+c=Fin.tail x:=by rw [←he,aff_tail]
    change z 0=eval (Fin.tail z) (pull S c P)
    rw [h0,pull_eval,ht]
    exact hg x hx

/-- Every nonzero vector is the middle column of an invertible matrix. -/
theorem alignment (d:Fin 3→K) (hd:d≠0) :
    ∃ S:Mat K,S.det≠0 ∧ S*ᵥ(![0,1,0]:Fin 3→K)=d := by
  by_cases h0:d 0=0
  · by_cases h1:d 1=0
    · have h2:d 2≠0:=by intro h; apply hd; funext i; fin_cases i <;> assumption
      let S:Mat K:=!![1,d 0,0;0,d 1,1;0,d 2,0]
      refine ⟨S,?_,?_⟩
      · simpa [S,Matrix.det_fin_three] using h2
      · funext i; fin_cases i <;> simp [S,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    · let S:Mat K:=!![1,d 0,0;0,d 1,0;0,d 2,1]
      refine ⟨S,?_,?_⟩
      · simpa [S,Matrix.det_fin_three] using h1
      · funext i; fin_cases i <;> simp [S,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  · let S:Mat K:=!![0,d 0,0;1,d 1,0;0,d 2,1]
    refine ⟨S,?_,?_⟩
    · simpa [S,Matrix.det_fin_three] using h0
    · funext i; fin_cases i <;> simp [S,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem graph_root_aligned
    (P:MvPolynomial (Fin 3) K) (hP:P.totalDegree≤3) (h6:(6:K)≠0)
    (d:Fin 3→K) (hd:d≠0) (hroot:eval d (homogeneousComponent 3 P)=0)
    (B:Finset (Fin 4→K)) (cap:∀ T⊆B,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hg:∀ x∈B,x 0=eval (Fin.tail x) P) :
    ∃ V:Finset (Fin 4→K),∃ Q:MvPolynomial (Fin 3) K,
      V.card=B.card ∧ (∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧
      Q.totalDegree≤3 ∧ Q.degreeOf 1≤2 ∧ ∀ y∈V,y 0=eval (Fin.tail y) Q := by
  obtain ⟨S,hS,hcol⟩:=alignment d hd
  let Q:=pull S 0 P
  have hQ:Q.totalDegree≤3:=(pull_degree S 0 P).trans hP
  obtain ⟨V,hV,hcap,hgraph⟩:=graph_transport S hS 0 P B cap hg
  have he (s:K) : eval ![0,s,0] Q=eval (s•d) P := by
    rw [show Q=pull S 0 P from rfl,pull_eval,add_zero]
    have hh : S*ᵥ(![0,s,0]:Fin 3→K)=s•(S*ᵥ(![0,1,0]:Fin 3→K)) := by
      funext i
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.smul_apply]
      ring
    rw [hh,hcol]
  have hdiff:diff Q 0 0 0 0 1 0=0 := by
    unfold diff
    simp only [mul_zero,zero_add,mul_one]
    rw [he,he,he,he]
    have hh:=third_diff_top P hP 0 0 0 (d 0) (d 1) (d 2)
    have hv (s:K) : (![s*d 0,s*d 1,s*d 2]:Fin 3→K)=s•d := by
      funext i;fin_cases i <;> rfl
    have hd':(![d 0,d 1,d 2]:Fin 3→K)=d:=by funext i;fin_cases i <;> rfl
    simp only [diff,zero_add,hv,hd',hroot,mul_zero] at hh
    have hz : (![0,0,0]:Fin 3→K)=0:=by funext i;fin_cases i <;> rfl
    simpa [hz] using hh
  exact ⟨V,Q,hV,hcap,hQ,degreeOf_u_from_diff Q hQ h6 hdiff,hgraph⟩

end Green68PolynomialGraphAffineTransport
end

section
/- Copied from Green68PolynomialGraphRootExpansion.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Exact coefficient expansion of a root-aligned cubic polynomial graph.
Credit @eetswa7 with OpenAI Dot agents. -/
namespace Green68PolynomialGraphRootExpansion
open Finset MvPolynomial
open Green68FixedRCubicTop Green68FixedTNonquadric Green68FixedTRootUQuadratic
variable {K:Type*} [Field K]

private def quad (A B C D E F r v:K):K := A*r^2+B*r*v+C*v^2+D*r+E*v+F

private noncomputable def quadPoly (A B D E F G:K):MvPolynomial (Fin 2) K :=
  C A*X 0^2+C B*X 0*X 1+C D*X 1^2+C E*X 0+C F*X 1+C G

theorem quadPoly_eval (A B D E F G r v:K) :
    eval ![r,v] (quadPoly A B D E F G)=quad A B D E F G r v := by
  simp [quadPoly,quad]

theorem quadPoly_degree (A B D E F G:K) :
    (quadPoly A B D E F G).totalDegree≤2 := by
  unfold quadPoly
  have h0:(C A*X (0:Fin 2)^2:MvPolynomial (Fin 2) K).totalDegree≤2 :=
    (totalDegree_mul _ _).trans (by simp [totalDegree_pow])
  have hm:(C B*X (0:Fin 2):MvPolynomial (Fin 2) K).totalDegree≤1 :=
    (totalDegree_mul _ _).trans (by simp)
  have h1:(C B*X (0:Fin 2)*X 1:MvPolynomial (Fin 2) K).totalDegree≤2 :=
    (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  have h2:(C D*X (1:Fin 2)^2:MvPolynomial (Fin 2) K).totalDegree≤2 :=
    (totalDegree_mul _ _).trans (by simp [totalDegree_pow])
  have h3:(C E*X (0:Fin 2):MvPolynomial (Fin 2) K).totalDegree≤2 :=
    (totalDegree_mul _ _).trans (by simp)
  have h4:(C F*X (1:Fin 2):MvPolynomial (Fin 2) K).totalDegree≤2 :=
    (totalDegree_mul _ _).trans (by simp)
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le
          ((totalDegree_add _ _).trans (max_le h0 h1)) h2)) h3)) h4)) (by simp))

private noncomputable def constPoly (Q:MvPolynomial (Fin 3) K) : MvPolynomial (Fin 2) K :=
  bind₁ ![X (0:Fin 2),0,X 1] Q

theorem constPoly_degree (Q:MvPolynomial (Fin 3) K) :
    (constPoly Q).totalDegree≤Q.totalDegree := by
  unfold constPoly
  apply Green68LinearSubstitution.degree_bind_le
  intro i; fin_cases i <;> simp

theorem constPoly_eval (Q:MvPolynomial (Fin 3) K) (r v:K) :
    eval ![r,v] (constPoly Q)=eval ![r,0,v] Q := by
  rw [constPoly,Green68LinearSubstitution.eval_bind]
  congr 2
  funext i; fin_cases i <;> simp

lemma middle_coeff (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r v:K) :
    q1 Q r v=quad (coef3 Q 2 1 0) (coef3 Q 1 1 1) (coef3 Q 0 1 2)
      (coef3 Q 1 1 0) (coef3 Q 0 1 1) (coef3 Q 0 1 0) r v := by
  classical
  unfold q1 qCoeff coef3 quad
  simp only [Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hd:=monomial_degree Q hQ m hm
  have h0:m 0≤3:=by omega
  have h1:m 1≤3:=by omega
  have h2:m 2≤3:=by omega
  interval_cases e0:m 0 <;> interval_cases e1:m 1 <;> interval_cases e2:m 2
  all_goals first | omega | (simp <;> ring)

/-- Degree≤2 in the middle coordinate means its quadratic coefficient is
affine in the remaining two coordinates, its linear coefficient quadratic,
and constant term cubic. -/
theorem root_expansion (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (hu:Q.degreeOf 1≤2) :
    ∃ a b c A B D E F G:K,∃ R:MvPolynomial (Fin 2) K,
      R.totalDegree≤3 ∧ ∀ r u v:K,
        eval ![r,u,v] Q=(a*r+b*v+c)*u^2+quad A B D E F G r v*u+eval ![r,v] R := by
  refine ⟨qCoeff Q 1 2 0-qCoeff Q 0 2 0,qCoeff Q 0 2 1,qCoeff Q 0 2 0,
    coef3 Q 2 1 0,coef3 Q 1 1 1,coef3 Q 0 1 2,coef3 Q 1 1 0,coef3 Q 0 1 1,
    coef3 Q 0 1 0,constPoly Q,(constPoly_degree Q).trans hQ,?_⟩
  intro r u v
  rw [Q_expand Q hQ hu,q2_affine Q hQ,middle_coeff Q hQ,constPoly_eval]

end Green68PolynomialGraphRootExpansion
end

section
/- Copied from Green68PolynomialGraphScalarNormal.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Quadratic coefficient normalization of a root-aligned cubic graph.
All transformations are affine, not nonlinear square-completions, so
collinearity and cap cardinality are preserved. Credit @eetswa7 with
OpenAI Dot agents. -/
namespace Green68PolynomialGraphScalarNormal
open Finset MvPolynomial Matrix
open Green68PencilSimple Green68PencilCapTransport Green68PolynomialGraphAffineTransport
open Green68PolynomialGraphRootExpansion
variable {K:Type*} [Field K]

theorem transport (S:Mat K) (hS:S.det≠0) (c:Fin 3→K) (B:Finset (Fin 4→K))
    (cap:∀ T⊆B,T.card=3→¬Collinear K (T:Set (Fin 4→K))) :
    ∃ V:Finset (Fin 4→K),V.card=B.card ∧
      (∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧
      ∀ y∈V,aff S c y∈B := by
  classical
  let e:=affEquiv S hS c
  let V:=B.map e.symm.toEmbedding
  refine ⟨V,card_map _,Green68ProjectiveChartLossBound.affine_equiv_cap e.symm (lift S) (aff_line S c) B cap,?_⟩
  intro y hy
  obtain ⟨x,hx,he⟩:=mem_map.mp hy
  change e y∈B
  rw [←he]
  change e (e.symm x)∈B
  rw [e.apply_symm_apply]
  exact hx

private noncomputable def affinePoly (a b c:K):MvPolynomial (Fin 2) K :=
  C a*X 0+C b*X 1+C c

theorem affinePoly_degree (a b c:K) : (affinePoly a b c).totalDegree≤1 := by
  unfold affinePoly
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    exact max_le ((totalDegree_mul _ _).trans (by simp)) ((totalDegree_mul _ _).trans (by simp))
  · simp

theorem affinePoly_eval (a b c r v:K) : eval ![r,v] (affinePoly a b c)=a*r+b*v+c := by
  simp [affinePoly]

private noncomputable def pull2 (a b c d e f:K) (P:MvPolynomial (Fin 2) K): MvPolynomial (Fin 2) K :=
  bind₁ ![affinePoly a b c,affinePoly d e f] P

theorem pull2_degree (a b c d e f:K) (P:MvPolynomial (Fin 2) K) :
    (pull2 a b c d e f P).totalDegree≤P.totalDegree := by
  unfold pull2
  apply Green68LinearSubstitution.degree_bind_le
  intro i; fin_cases i <;> apply affinePoly_degree

theorem pull2_eval (a b c d e f r v:K) (P:MvPolynomial (Fin 2) K) :
    eval ![r,v] (pull2 a b c d e f P)=eval ![a*r+b*v+c,d*r+e*v+f] P := by
  rw [pull2,Green68LinearSubstitution.eval_bind]
  congr 2
  funext i;fin_cases i <;> simp [affinePoly_eval]

theorem exists_quad (P:MvPolynomial (Fin 2) K) (hp:P.totalDegree≤2) :
    ∃ A B D E F G:K,∀ r v:K,eval ![r,v] P=quad A B D E F G r v := by
  let Q:=Green68FixedTRootUQuadratic.embedP P
  have hQ:Q.totalDegree≤2:=(totalDegree_rename_le _ _).trans hp
  open Green68FixedTNonquadric in
  refine ⟨coef3 Q 0 2 0,coef3 Q 0 1 1,coef3 Q 0 0 2,coef3 Q 0 1 0,coef3 Q 0 0 1,coef3 Q 0 0 0,?_⟩
  intro r v
  rw [←Green68FixedTRootUQuadratic.embedP_eval P r v]
  change eval ![0,r,v] Q=_
  rw [Green68FixedTNonquadric.quadratic_eval Q hQ]
  simp [quad]
  ring

private noncomputable def newConst (q b R L:MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  R+q*L^2+b*L

theorem newConst_degree (q b R L:MvPolynomial (Fin 2) K)
    (hq:q.totalDegree≤1) (hb:b.totalDegree≤2) (hR:R.totalDegree≤3) (hL:L.totalDegree≤1) :
    (newConst q b R L).totalDegree≤3 := by
  unfold newConst
  have hL2:(L^2).totalDegree≤2 := (totalDegree_pow _ _).trans (by omega)
  have hqL:(q*L^2).totalDegree≤3 := (totalDegree_mul _ _).trans (by omega)
  have hbL:(b*L).totalDegree≤3 := (totalDegree_mul _ _).trans (by omega)
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hR hqL)) hbL)

private def model (a b c A B D E F G:K) (R:MvPolynomial (Fin 2) K) (x:Fin 4→K) : Prop :=
  x 0=(a*x 1+b*x 3+c)*x 2^2+quad A B D E F G (x 1) (x 3)*x 2+eval ![x 1,x 3] R

/-- General affine transverse change, preserving the middle coordinate. -/
theorem transverse_change (a b c A B D E F G:K) (R:MvPolynomial (Fin 2) K)
    (hR:R.totalDegree≤3) (i j k l m n:K) (hdet:i*m-j*l≠0)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hg:∀ x∈S,model a b c A B D E F G R x) :
    ∃ V:Finset (Fin 4→K),∃ A' B' D' E' F' G':K,∃ R':MvPolynomial (Fin 2) K,
      V.card=S.card ∧ (∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧ R'.totalDegree≤3 ∧
      ∀ x∈V,model (a*i+b*l) (a*j+b*m) (a*k+b*n+c) A' B' D' E' F' G' R' x := by
  let M:Mat K:=!![i,0,j;0,1,0;l,0,m]
  let z:Fin 3→K:=![k,0,n]
  have hM:M.det≠0:=by simpa [M,Matrix.det_fin_three] using hdet
  obtain ⟨V,hV,hcap,hmem⟩:=transport M hM z S cap
  let P:=pull2 i j k l m n (quadPoly A B D E F G)
  let R':=pull2 i j k l m n R
  have hP:P.totalDegree≤2:=(pull2_degree ..).trans (quadPoly_degree ..)
  obtain ⟨A',B',D',E',F',G',hP'⟩:=exists_quad P hP
  refine ⟨V,A',B',D',E',F',G',R',hV,hcap,(pull2_degree ..).trans hR,?_⟩
  intro x hx
  have hh:=hg _ (hmem x hx)
  have hh0 : aff M z x 0=x 0:=aff_head M z x
  have hh1 : aff M z x 1=i*x 1+j*x 3+k:=by
    simp [aff,lift,shift,M,z,Matrix.mulVec,dotProduct,Fin.tail,Fin.sum_univ_three,Pi.add_apply]
  have hh2 : aff M z x 2=x 2:=by
    simp [aff,lift,shift,M,z,Matrix.mulVec,dotProduct,Fin.tail,Fin.sum_univ_three,Pi.add_apply]
  have hh3 : aff M z x 3=l*x 1+m*x 3+n:=by
    simp [aff,lift,shift,M,z,Matrix.mulVec,dotProduct,Fin.tail,Fin.sum_univ_three,Pi.add_apply]
  unfold model at hh ⊢
  rw [hh0,hh1,hh2,hh3] at hh
  have he:=hP' (x 1) (x 3)
  rw [show P=pull2 i j k l m n (quadPoly A B D E F G) from rfl,pull2_eval,quadPoly_eval] at he
  rw [hh,he,show R'=pull2 i j k l m n R from rfl,pull2_eval]
  ring

/-- A nonconstant affine quadratic coefficient becomes exactly the first
transverse coordinate by a cap-preserving affine change. -/
theorem normalize_nonconstant (a b c A B D E F G:K) (R:MvPolynomial (Fin 2) K)
    (hR:R.totalDegree≤3) (hn:a≠0∨b≠0)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hg:∀ x∈S,model a b c A B D E F G R x) :
    ∃ V:Finset (Fin 4→K),∃ A' B' D' E' F' G':K,∃ R':MvPolynomial (Fin 2) K,
      V.card=S.card ∧ (∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧ R'.totalDegree≤3 ∧
      ∀ x∈V,model 1 0 0 A' B' D' E' F' G' R' x := by
  by_cases ha:a=0
  · have hb:b≠0:=hn.resolve_left (by simpa using ha)
    obtain ⟨V,A',B',D',E',F',G',R',hV,hcap,hR',hh⟩:=
      transverse_change a b c A B D E F G R hR 0 1 0 b⁻¹ 0 (-c/b)
        (by simp [hb]) S cap hg
    refine ⟨V,A',B',D',E',F',G',R',hV,hcap,hR',?_⟩
    have hz:b*(-c/b)+c=0:=by field_simp [hb]; ring
    simpa [ha,hb,hz] using hh
  · obtain ⟨V,A',B',D',E',F',G',R',hV,hcap,hR',hh⟩:=
      transverse_change a b c A B D E F G R hR a⁻¹ (-b/a) (-c/a) 0 1 0
        (by simp [ha]) S cap hg
    refine ⟨V,A',B',D',E',F',G',R',hV,hcap,hR',?_⟩
    have h0:a*(-b/a)+b=0:=by field_simp [ha]; ring
    have hz:a*(-c/a)+c=0:=by field_simp [ha]; ring
    simpa [ha,h0,hz] using hh

/-- Shift only the middle fibre coordinate by an affine function to remove
the part of the linear coefficient divisible by the new r coefficient. -/
theorem shear_root (a b c A B D E F G:K) (R:MvPolynomial (Fin 2) K)
    (hR:R.totalDegree≤3) (i j k:K)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hg:∀ x∈S,model a b c A B D E F G R x) :
    ∃ V:Finset (Fin 4→K),∃ R':MvPolynomial (Fin 2) K,
      V.card=S.card ∧ (∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧ R'.totalDegree≤3 ∧
      ∀ x∈V,x 0=(a*x 1+b*x 3+c)*x 2^2+
      (quad A B D E F G (x 1) (x 3)+2*(a*x 1+b*x 3+c)*(i*x 1+j*x 3+k))*x 2+eval ![x 1,x 3] R' := by
  let M:Mat K:=!![1,0,0;i,1,j;0,0,1]
  let z:Fin 3→K:=![0,k,0]
  have hM:M.det≠0:=by simp [M,Matrix.det_fin_three]
  obtain ⟨V,hV,hcap,hmem⟩:=transport M hM z S cap
  let R':=newConst (affinePoly a b c) (quadPoly A B D E F G) R (affinePoly i j k)
  refine ⟨V,R',hV,hcap,newConst_degree _ _ _ _
    (affinePoly_degree ..) (quadPoly_degree ..) hR (affinePoly_degree ..),?_⟩
  intro x hx
  have hh:=hg _ (hmem x hx)
  have hh0 : aff M z x 0=x 0:=aff_head M z x
  have hh1 : aff M z x 1=x 1:=by simp [aff,lift,shift,M,z,Matrix.mulVec,dotProduct,Fin.tail,Fin.sum_univ_three,Pi.add_apply]
  have hh2 : aff M z x 2=x 2+(i*x 1+j*x 3+k):=by
    simp [aff,lift,shift,M,z,Matrix.mulVec,dotProduct,Fin.tail,Fin.sum_univ_three,Pi.add_apply]; ring
  have hh3 : aff M z x 3=x 3:=by simp [aff,lift,shift,M,z,Matrix.mulVec,dotProduct,Fin.tail,Fin.sum_univ_three,Pi.add_apply]
  unfold model at hh
  rw [hh0,hh1,hh2,hh3] at hh
  rw [hh,show R'=newConst _ _ _ _ from rfl]
  simp only [newConst,map_add,map_mul,map_pow,affinePoly_eval,quadPoly_eval]
  ring

theorem nonconstant_normal (A B D E F G:K) (R:MvPolynomial (Fin 2) K)
    (hR:R.totalDegree≤3) (h2:(2:K)≠0)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hg:∀ x∈S,model 1 0 0 A B D E F G R x) :
    ∃ V:Finset (Fin 4→K),∃ R':MvPolynomial (Fin 2) K,
      V.card=S.card ∧ (∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧ R'.totalDegree≤3 ∧
      ∀ x∈V,x 0=x 1*x 2^2+(D*x 3^2+F*x 3+G)*x 2+eval ![x 1,x 3] R' := by
  obtain ⟨V,R',hV,hcap,hR',hh⟩:=shear_root 1 0 0 A B D E F G R hR (-A/2) (-B/2) (-E/2) S cap hg
  refine ⟨V,R',hV,hcap,hR',?_⟩
  intro x hx
  rw [hh x hx]
  unfold quad
  field_simp [h2] <;> ring

theorem constant_normal (c A B D E F G:K) (R:MvPolynomial (Fin 2) K)
    (hR:R.totalDegree≤3) (h2:(2:K)≠0) (hc:c≠0)
    (S:Finset (Fin 4→K)) (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hg:∀ x∈S,model 0 0 c A B D E F G R x) :
    ∃ V:Finset (Fin 4→K),∃ R':MvPolynomial (Fin 2) K,
      V.card=S.card ∧ (∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧ R'.totalDegree≤3 ∧
      ∀ x∈V,x 0=c*x 2^2+(A*x 1^2+B*x 1*x 3+D*x 3^2)*x 2+eval ![x 1,x 3] R' := by
  obtain ⟨V,R',hV,hcap,hR',hh⟩:=shear_root 0 0 c A B D E F G R hR (-E/(2*c)) (-F/(2*c)) (-G/(2*c)) S cap hg
  refine ⟨V,R',hV,hcap,hR',?_⟩
  intro x hx
  rw [hh x hx]
  unfold quad
  field_simp [h2,hc] <;> ring

end Green68PolynomialGraphScalarNormal
end

section
/- Copied from Green68PolynomialGraphRootCases.lean (private @eetswa7, AI-assisted research; original attribution retained). -/

/-! Root/nonconstant-pivot/constant-pivot classification of cubic polynomial
graphs, with the coordinate-linear case completely bounded and zero
nonconstant leading labels removed at O(q²). Credit @eetswa7 with OpenAI Dot
agents. -/
namespace Green68PolynomialGraphRootCases
open Finset MvPolynomial
open Green68PolynomialGraphAffineTransport Green68PolynomialGraphRootExpansion Green68PolynomialGraphScalarNormal
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
private abbrev Cap (S:Finset (Fin 4→K)) := ∀ T⊆S,T.card=3 → ¬Collinear K (T:Set (Fin 4→K))

theorem linear_graph_bound (S:Finset (Fin 4→K)) (cap:Cap S)
    (b c:K→K→K)
    (hg:∀ x∈S,x 0=b (x 1) (x 3)*x 2+c (x 1) (x 3)) :
    S.card≤2*(Fintype.card K)^2 := by
  classical
  let key:=fun x:Fin 4→K=>(x 1,x 3)
  have hf(y:K×K):(S.filter fun x=>key x=y).card≤2:=by
    by_contra! hn
    obtain ⟨T,hTS,hT⟩:=exists_subset_card_eq (by omega:3≤(S.filter fun x=>key x=y).card)
    apply cap T (hTS.trans (filter_subset _ _)) hT
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨![c y.1 y.2,y.1,0,y.2],![b y.1 y.2,0,1,0],?_⟩
    intro x hx
    have hmem:=mem_filter.mp (hTS hx)
    have h1:x 1=y.1:=congrArg Prod.fst hmem.2
    have h3:x 3=y.2:=congrArg Prod.snd hmem.2
    have hh:=hg x hmem.1
    rw [h1,h3] at hh
    refine ⟨x 2,?_⟩
    funext i;fin_cases i <;> simp [hh,h1,h3,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  rw [show S.card=∑ y:K×K,(S.filter fun x=>key x=y).card from
      card_eq_sum_card_fiberwise (f:=key) (t:=univ) (fun _ _=>mem_univ _)]
  calc
    _≤∑ _y:K×K,2:=sum_le_sum (fun y _=>hf y)
    _=_:=by simp [pow_two,Fintype.card_prod,mul_comm,mul_left_comm,mul_assoc]

theorem nonconstant_discard (S:Finset (Fin 4→K)) (cap:Cap S)
    (A B C:K) (R:MvPolynomial (Fin 2) K)
    (hg:∀ x∈S,x 0=x 1*x 2^2+(A*x 3^2+B*x 3+C)*x 2+eval ![x 1,x 3] R) :
    ∃ V⊆S,S.card≤V.card+2*(Fintype.card K)^2 ∧
      ∀ x∈V,x 1≠0 ∧ x 0=x 1*x 2^2+(A*x 3^2+B*x 3+C)*x 2+eval ![x 1,x 3] R := by
  classical
  let W:=S.filter fun x=>x 1=0
  let V:=S.filter fun x=>x 1≠0
  have hW:W.card≤2*(Fintype.card K)^2:=by
    apply linear_graph_bound W (fun T hT=>cap T (hT.trans (filter_subset _ _)))
      (fun _ v=>A*v^2+B*v+C) (fun r v=>eval ![r,v] R)
    intro x hx
    have hS: x∈S∧x 1=0:=mem_filter.mp hx
    simpa [hS.2] using hg x hS.1
  have hpart:W.card+V.card=S.card:=card_filter_add_card_filter_not (s:=S) (p:=fun x=>x 1=0)
  refine ⟨V,filter_subset _ _,by omega,?_⟩
  intro x hx
  exact ⟨(mem_filter.mp hx).2,hg x (mem_filter.mp hx).1⟩

/-- A cubic graph either has rootless homogeneous cubic part or is reduced
to one of the two explicit root-aligned quadratic models, apart from an
already-bounded coordinate-linear class. -/
theorem root_cases (S:Finset (Fin 4→K)) (cap:Cap S)
    (P:MvPolynomial (Fin 3) K) (hP:P.totalDegree≤3) (h2:(2:K)≠0) (h6:(6:K)≠0)
    (hg:∀ x∈S,x 0=eval (Fin.tail x) P) :
    (∀ d:Fin 3→K,d≠0→eval d (homogeneousComponent 3 P)≠0) ∨
    S.card≤2*(Fintype.card K)^2 ∨
    (∃ V:Finset (Fin 4→K),∃ a A B D:K,∃ R:MvPolynomial (Fin 2) K,
      V.card=S.card ∧ Cap V ∧ a≠0 ∧ R.totalDegree≤3 ∧
      ∀ x∈V,x 0=a*x 2^2+(A*x 1^2+B*x 1*x 3+D*x 3^2)*x 2+eval ![x 1,x 3] R) ∨
    (∃ V:Finset (Fin 4→K),∃ D F G:K,∃ R:MvPolynomial (Fin 2) K,
      S.card≤V.card+2*(Fintype.card K)^2 ∧ Cap V ∧ R.totalDegree≤3 ∧
      ∀ x∈V,x 1≠0 ∧ x 0=x 1*x 2^2+(D*x 3^2+F*x 3+G)*x 2+eval ![x 1,x 3] R) := by
  classical
  by_cases hr:∀ d:Fin 3→K,d≠0→eval d (homogeneousComponent 3 P)≠0
  · exact Or.inl hr
  right
  push_neg at hr
  obtain ⟨d,hd,he⟩:=hr
  obtain ⟨V,Q,hV,hcap,hQ,hu,hgraph⟩:=graph_root_aligned P hP h6 d hd he S cap hg
  obtain ⟨a,b,c,A,B,D,E,F,G,R,hR,hm⟩:=root_expansion Q hQ hu
  have hm' : ∀ x∈V,model a b c A B D E F G R x := by
    intro x hx
    have h:=hgraph x hx
    have he':Fin.tail x=![x 1,x 2,x 3]:=by funext i;fin_cases i <;> rfl
    rw [he',hm] at h
    exact h
  by_cases ha:a=0∧b=0
  · by_cases hc:c=0
    · left
      rw [←hV]
      apply linear_graph_bound V hcap (quad A B D E F G) (fun r v=>eval ![r,v] R)
      intro x hx
      simpa [model,ha.1,ha.2,hc] using hm' x hx
    · right; left
      have ht:∀ x∈V,model 0 0 c A B D E F G R x:=by simpa [ha.1,ha.2] using hm'
      obtain ⟨W,R',hW,hWcap,hR',hg'⟩:=constant_normal c A B D E F G R hR h2 hc V hcap ht
      exact ⟨W,c,A,B,D,R',hW.trans hV,hWcap,hc,hR',hg'⟩
  · right; right
    have hne:a≠0∨b≠0:=by tauto
    obtain ⟨W,A',B',D',E',F',G',R',hW,hWcap,hR',hg'⟩:=
      normalize_nonconstant a b c A B D E F G R hR hne V hcap hm'
    obtain ⟨T,R'',hT,hTcap,hR'',hg''⟩:=
      nonconstant_normal A' B' D' E' F' G' R' hR' h2 W hWcap hg'
    obtain ⟨U,hU,hUc,hUg⟩:=nonconstant_discard T hTcap D' F' G' R'' hg''
    refine ⟨U,D',F',G',R'',?_,fun Z hZ=>hTcap Z (hZ.trans hU),hR'',hUg⟩
    rw [←hV,←hW,←hT]
    exact hUc

end Green68PolynomialGraphRootCases
end


/-! Credit @eetswa7 (AI-assisted). Root directions of the homogeneous cubic
part allow a quadratic fibre normal form. Zero affine leading coefficient
is ruled and bounded, a nonzero constant leading coefficient has its lower
linear-fibre terms eliminated by an affine shear, and a nonconstant leading
coefficient is itself a transverse coordinate, with the divisible part
of the middle coefficient eliminated by an affine shear. Rootless cubic
part remains the third independent geometric case. -/
namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
open Finset MvPolynomial

/-- Rootless homogeneous cubic part. -/
def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ S:Finset (Fin 4→ZMod p),Green68.MeetsLinesInAtMost 2 S→
    ∀ N:MvPolynomial (Fin 3) (ZMod p),N.totalDegree≤3→
    (∀ d:Fin 3→ZMod p,d≠0→eval d (homogeneousComponent 3 N)≠0)→
    (∀ x∈S,x 0=eval (Fin.tail x) N)→(S.card:ℝ)≤C*(p:ℝ)^(2+ε)

/-- Nonzero constant leading quadratic coefficient. The linear coefficient
of the root coordinate is now homogeneous quadratic in transverse variables. -/
def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ S:Finset (Fin 4→ZMod p),Green68.MeetsLinesInAtMost 2 S→
    ∀ a A B D:ZMod p,a≠0→∀ R:MvPolynomial (Fin 2) (ZMod p),R.totalDegree≤3→
    (∀ x∈S,x 0=a*x 2^2+(A*x 1^2+B*x 1*x 3+D*x 3^2)*x 2+eval ![x 1,x 3] R)→
    (S.card:ℝ)≤C*(p:ℝ)^(2+ε)

/-- Nonconstant leading coefficient, normalized to the transverse coordinate.
The remaining linear coefficient is independent of that coordinate. -/
def H3 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ S:Finset (Fin 4→ZMod p),Green68.MeetsLinesInAtMost 2 S→
    ∀ D F G:ZMod p,∀ R:MvPolynomial (Fin 2) (ZMod p),R.totalDegree≤3→
    (∀ x∈S,x 1≠0 ∧ x 0=x 1*x 2^2+(D*x 3^2+F*x 3+G)*x 2+eval ![x 1,x 3] R)→
    (S.card:ℝ)≤C*(p:ℝ)^(2+ε)

theorem main : H1→H2→H3→OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  intro h₁ h₂ h₃ ε he
  obtain ⟨C₁,hC₁⟩:=h₁ ε he
  obtain ⟨C₂,hC₂⟩:=h₂ ε he
  obtain ⟨C₃,hC₃⟩:=h₃ ε he
  let M:=max 0 (max C₁ (max C₂ C₃))
  have hM:0≤M:=le_max_left _ _
  have h1:C₁≤M:=(le_max_left _ _).trans (le_max_right _ _)
  have h2:C₂≤M:=((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h3:C₃≤M:=((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨M+2,?_⟩
  intro p hp hp3 S cap N hN hg
  have htwo:(2:ZMod p)≠0:=by
    intro h
    have hh:((2:ℕ):ZMod p)=0:=by exact_mod_cast h
    have hp':= (ZMod.natCast_eq_zero_iff 2 p).1 hh
    have hle:=Nat.le_of_dvd (by decide:0<2) hp'
    omega
  have hthree:(3:ZMod p)≠0:=by
    intro h
    have hh:((3:ℕ):ZMod p)=0:=by exact_mod_cast h
    have hp':= (ZMod.natCast_eq_zero_iff 3 p).1 hh
    have hle:=Nat.le_of_dvd (by decide:0<3) hp'
    omega
  have hsix:(6:ZMod p)≠0:=by simpa only [show (6:ZMod p)=2*3 by norm_num] using mul_ne_zero htwo hthree
  have hp1:1≤(p:ℝ):=by exact_mod_cast hp.out.one_le
  have he2:(p:ℝ)^2≤(p:ℝ)^(2+ε):=by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hpow:0≤(p:ℝ)^(2+ε):=by positivity
  have hCases:=Green68PolynomialGraphRootCases.root_cases S cap N hN htwo hsix hg
  rcases hCases with hr|hsmall|hconst|hvar
  · exact (hC₁ p hp3 S cap N hN hr hg).trans
      (mul_le_mul_of_nonneg_right (by linarith) hpow)
  · have hn:S.card≤2*p^2:=by simpa [ZMod.card] using hsmall
    have hh:(S.card:ℝ)≤2*(p:ℝ)^2:=by exact_mod_cast hn
    calc
      _≤2*(p:ℝ)^2:=hh
      _≤2*(p:ℝ)^(2+ε):=mul_le_mul_of_nonneg_left he2 (by norm_num)
      _≤_:=mul_le_mul_of_nonneg_right (by linarith) hpow
  · obtain ⟨V,a,A,B,D,R,hV,hcap,ha,hR,hg'⟩:=hconst
    have hh:=hC₂ p hp3 V hcap a A B D ha R hR hg'
    rw [hV] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hpow)
  · obtain ⟨V,D,F,G,R,hV,hcap,hR,hg'⟩:=hvar
    have hn:S.card≤V.card+2*p^2:=by simpa [ZMod.card] using hV
    have hh:(S.card:ℝ)≤(V.card:ℝ)+2*(p:ℝ)^2:=by exact_mod_cast hn
    have hv:=hC₃ p hp3 V hcap D F G R hR hg'
    calc
      _≤(V.card:ℝ)+2*(p:ℝ)^2:=hh
      _≤C₃*(p:ℝ)^(2+ε)+2*(p:ℝ)^(2+ε):=
        add_le_add hv (mul_le_mul_of_nonneg_left he2 (by norm_num))
      _≤_:=by rw [←add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hpow

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
