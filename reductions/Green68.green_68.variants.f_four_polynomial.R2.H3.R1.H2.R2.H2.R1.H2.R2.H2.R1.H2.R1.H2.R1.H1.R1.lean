/- Credit @eetswa7, AI-assisted with OpenAI Dot agents. Nondegenerate actual cubic matching-square mass versus exceptional affine signed-height case. -/
import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.ModelTheory.Algebra.Field.Basic
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

section

open Finset Polynomial
namespace CR68N0
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι]

lemma support_degree (F:MvPolynomial ι K) (hF:F.totalDegree ≤ 3)
    (m:ι→₀ℕ) (hm:m∈F.support): (∑ i:ι,m i) ≤ 3:=by
  have h:=(MvPolynomial.le_totalDegree hm).trans hF
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)] at h
  exact h

end CR68N0
end

section

open Finset Polynomial MvPolynomial
namespace CR68N0
variable {K ι:Type*} [Field K] [Fintype K] [DecidableEq K]
variable [Fintype ι] [DecidableEq ι]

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

end CR68N0
end

section

open Finset Polynomial MvPolynomial
namespace CR68N12
open CR68N0 (line eval_line line_product)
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

theorem eval_part_one_affine (F:MvPolynomial ι K) (v u:ι→K) (t:K):
    MvPolynomial.eval (v+t•u) (part F 1)=
      MvPolynomial.eval v (part F 1)+t*MvPolynomial.eval u (part F 1):=by
  rw [←eval_line,line_part_one]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  ring

end CR68N12
end

section

open Finset Polynomial
namespace CR68N12
open CR68N0 (line eval_line)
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

end CR68N12
end

section

open Finset Polynomial
namespace CR68N12
open CR68N0 (line eval_line)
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

end CR68N12
end

section

open Finset MvPolynomial
namespace CR68N12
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

end CR68N12
end

section

open Finset MvPolynomial
namespace CR68N12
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
  have hmdeg:=CR68N0.support_degree F hF m hm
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
  have hdegree:=CR68N0.support_degree F hF m hm
  simp only [map_mul,eval_C,map_pow,map_prod,hnum,mul_pow]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  change F.coeff m*(d^(∑ i:ι,m i)*∏ i:ι,projectiveInverse N Q v i^m i)*
    d^(3-∑ i:ι,m i)=d^3*(F.coeff m*∏ i:ι,projectiveInverse N Q v i^m i)
  rw [show d^3=d^(∑ i:ι,m i)*d^(3-∑ i:ι,m i) by rw [←pow_add,Nat.add_sub_of_le hdegree]]
  ring

end CR68N12
end

section

open Finset MvPolynomial
namespace CR68N12

end CR68N12
end

section

open Finset
namespace CR68N12
open CR68N0 (line eval_line)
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

end CR68N12
end

section

open Finset Polynomial
namespace CR68N12
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N12
end

section

namespace CR68N1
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

end CR68N1

end

section

namespace CR68N13
open Finset MvPolynomial CR68N1
variable {K : Type*} [Field K]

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

end CR68N13
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def BaseSingular (F:MvPolynomial (Fin 4) K) (d:Fin 4→K):Prop:=
  d 0=0 ∧ d 3=1 ∧ eval d (part F 3)=0 ∧
  ∀ u:Fin 4→K,u 0=0 → ∑ j:Fin 4,u j*eval d (pderiv j (part F 3))=0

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
    have hh:=CR68N13.eval_cubic P hpdeg (1:K)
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
      rw [hQ,heq,←hP,CR68N13.eval_cubic P hpdeg]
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

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma base_singular_partial (F:MvPolynomial (Fin 4) K) (e:Fin 4→K)
    (he:BaseSingular F e) (j:Fin 4) (hj:j≠0):
    eval e (pderiv j (part F 3))=0:=by
  have h:=he.2.2.2 (Pi.single j 1) (by simp [Pi.single_apply,hj,Ne.symm hj])
  simpa [Pi.single_apply] using h

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12
open CR68N0 (line eval_line line_product)
variable {K ι:Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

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
        rw [CR68N13.eval_cubic Q hQ]
        simp only [R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
        field_simp [ht]
        ring
    · exact max_lt (hP.trans_lt (by omega)) (hR.trans_lt (by omega))
  change P.coeff 2=Q.coeff 1
  rw [hPR]
  change R.coeff 2=Q.coeff 1
  unfold R
  simp [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]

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

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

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

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12
open CR68N0 (line eval_line)
variable {K ι:Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N2
open CR68N12 CR68N14
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N2
end

section

open Finset MvPolynomial
namespace CR68N2
open CR68N12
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

end CR68N2
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def MapsTrace (L:(Fin 5→K)≃ₗ[K](Fin 5→K)) (c:K):Prop:=
  ∀ z:Fin 5→K,(L z) 1=c*(L z) 0 ↔ z 1=0

end CR68N14
end

section

open Finset Polynomial
namespace CR68N14
open CR68N12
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
    CR68N0.eval_line]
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

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N7
open CR68N12 CR68N14 CR68N2
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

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

end CR68N7
end

section
open Finset MvPolynomial
namespace CR68N7
open CR68N12 CR68N14 CR68N2
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι]

variable [Fintype K] [DecidableEq K]

end CR68N7
end

section

open Finset MvPolynomial
namespace CR68N7
open CR68N12 CR68N14
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N7
end

section

namespace CR68N8
open MvPolynomial Finset CR68N12
variable {K:Type*} [Field K]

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

end CR68N8
end

section

open Finset MvPolynomial
namespace CR68N7
open CR68N12 CR68N14 CR68N8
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

end CR68N7
end

section

open Finset MvPolynomial
namespace CR68N7
open CR68N12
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

end CR68N7
end

section

open Finset MvPolynomial
namespace CR68N7
open CR68N12 CR68N14 CR68N8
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

end CR68N7
end

section
open MvPolynomial
namespace CR68N3
variable {K:Type*} [Field K]
private def criticalTraceSet (F:MvPolynomial (Fin 4) K):Set K :=
  {c | ∃ x:Fin 4→K,x 0=c ∧ eval x F=0 ∧ eval x (pderiv 0 F)≠0 ∧
    ∀ j:Fin 4,j≠0→eval x (pderiv j F)=0}
end CR68N3
end

section

open Finset Filter MvPolynomial
namespace CR68N3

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
  exact TwistNewGreen68CriticalTrace.no_unbounded_critical_family M F d hdeg hchar pts hzero htrace hgrad hinj

end CR68N3
end

section

open Finset MvPolynomial
namespace CR68N3

private def TraceCap (p:ℕ) [Fact p.Prime] (A:Finset (Fin 4→ZMod p)):Prop:=
  ∀ S⊆A,S.card=3→¬Collinear (ZMod p) (S:Set (Fin 4→ZMod p))

end CR68N3
end

section

open Finset MvPolynomial
namespace CR68N3
open CR68N12 CR68N14 CR68N8 CR68N7
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def SingularTrace (F:MvPolynomial (Fin 4) K) (c:K):Prop :=
  ∃ y:Fin 5→K,y≠0 ∧ y 1=c*y 0 ∧ eval y (homogenize3 F)=0 ∧
    ∀ u:Fin 5→K,u 1=c*u 0→∑ j:Fin 5,u j*eval y (pderiv j (homogenize3 F))=0

end CR68N3
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N8 CR68N3 CR68N7
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12
open CR68N0 (line eval_line)
variable {K E:Type*} [Field K] [Field E] [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]

lemma part_map (i:K→+*E) (F:MvPolynomial (Fin 4) K) (d:ℕ):
    part (map i F) d=map i (part F d):=by
  ext m
  simp [part,coeff_homogeneousComponent,coeff_map]
  split_ifs <;> simp

end CR68N14
end

section

open Finset Filter MvPolynomial
namespace CR68N3

theorem uniform_extension_critical_value_bound (d k:ℕ):
    ∃ C:ℕ,∀ (p:ℕ) (K:Type) [Field K] [Fintype K] [CharP K p],
      p.Prime→Fintype.card K ≤ p^k→
      ∀ F:MvPolynomial (Fin 4) K,F.totalDegree ≤ d→(criticalTraceFinset F).card ≤ C:=by
  classical
  by_contra! h
  choose p M hfield hfin hchar hp hsize F hdeg hcard using h
  letI : ∀ n,Field (M n):=hfield
  letI : ∀ n,Fintype (M n):=hfin
  letI (n:ℕ):CharP (M n) (p n):=hchar n
  let A:=fun n=>criticalTraceFinset (F n)
  have hcardA(n:ℕ):n < (A n).card:=hcard n
  have hpgt(n:ℕ):n < (p n)^k:=(hcardA n).trans_le ((card_le_univ (A n)).trans (by simpa using hsize n))
  have hchar'(m:ℕ)(hm:m≠0):∀ᶠ n in (hyperfilter ℕ),(m:M n)≠0:=by
    have hlarge:∀ᶠ n in (hyperfilter ℕ),m^k ≤ n:=
      (eventually_ge_atTop (m^k)).filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [hlarge] with n hn
    intro hz
    have hdvd:p n∣m:=(CharP.cast_eq_zero_iff (M n) (p n) m).mp hz
    have hpm:p n ≤ m:=Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
    exact (not_le_of_gt (hpgt n)) ((Nat.pow_le_pow_left hpm k).trans hn)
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
  exact TwistNewGreen68CriticalTrace.no_unbounded_critical_family M F d hdeg hchar' pts hzero htrace hgrad hinj

end CR68N3
end

section

open MvPolynomial Finset
namespace CR68N14
open CR68N8 CR68N12 CR68N3
variable {K E:Type*} [Field K] [Field E] [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N8 CR68N3

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N8 CR68N3 CR68N12

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N8 CR68N3 CR68N12
variable {K E:Type*} [Field K] [Field E] [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8 CR68N7
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def projectionLeading (F:MvPolynomial (Fin 4) K) (d:Fin 4→K) (c:K):K:=
  eval d (part F 2)+c*eval d (pderiv 0 (part F 3))

theorem singular_projection_line_degree (F:MvPolynomial (Fin 4) K)
    (hF:F.totalDegree ≤ 3) (d:Fin 4→K) (hd:BaseSingular F d) (b:Fin 4→K)
    (hq:4 < Fintype.card K):
    (line F b d).natDegree ≤ 2 ∧ (line F b d).coeff 2=projectionLeading F d (b 0):=by
  have hdeg:(line F b d).natDegree ≤ 3:=line_degree_general F b d 3 hF
  have h3:(line F b d).coeff 3=0:=by
    rw [line_coeff_general F b d 3 hF]
    exact hd.2.2.1
  refine ⟨?_,?_⟩
  · by_contra! he
    have heq:(line F b d).natDegree=3:=by omega
    have hn:line F b d≠0:=by intro hz; simp [hz] at he
    exact (Polynomial.leadingCoeff_ne_zero.mpr hn) (by rw [←Polynomial.coeff_natDegree,heq,h3])
  · rw [affine_line_coeff_two F hF b d hq,projectionLeading]
    congr 1
    rw [Finset.sum_eq_single (0:Fin 4)]
    · intro j _ hj; rw [base_singular_partial F d hd j hj,mul_zero]
    · simp

theorem projection_leading_nonzero (F:MvPolynomial (Fin 4) K) (d:Fin 4→K)
    (hd:BaseSingular F d) (c:K) (hs:¬SingularTrace F c):
    projectionLeading F d c≠0:=by
  intro hz
  apply hs
  let y:Fin 5→K:=Fin.cons 0 d
  have hy:y≠0:=by
    intro he
    have hh:d 3=0:=congrFun he (3:Fin 4).succ
    exact one_ne_zero (hd.2.1.symm.trans hh)
  have h0:y 0=0:=by simp [y]
  have h1:y 1=c*y 0:=by simp [y,hd.1]
  refine ⟨y,hy,h1,?_,?_⟩
  · rw [homogenize3_eval]
    simpa [y,part] using hd.2.2.1
  · intro u hu
    have ht(j:Fin 4):eval y (pderiv j.succ (homogenize3 F))=eval d (pderiv j (part F 3)):=by
      rw [homogenize3_tail_deriv];simp [y,part]
    have hfirst:eval y (pderiv 0 (homogenize3 F))=eval d (part F 2):=by
      rw [homogenize3_first_deriv];simp [y,part]
    rw [Fin.sum_univ_succ,hfirst]
    simp_rw [ht]
    rw [Finset.sum_eq_single (0:Fin 4)]
    · change u 0*eval d (part F 2)+u 1*eval d (pderiv 0 (part F 3))=0
      rw [hu]
      unfold projectionLeading at hz
      linear_combination u 0 * hz
    · intro j _ hj;rw [base_singular_partial F d hd j hj,mul_zero]
    · simp

private noncomputable def projectionBase (d x:Fin 4→K):Fin 4→K:=x-x 3•d

theorem projection_base_identity (d x:Fin 4→K) (hd: d 3=1):
    projectionBase d x 3=0 ∧ x=projectionBase d x+x 3•d:=by
  constructor
  · simp [projectionBase,Pi.smul_apply,smul_eq_mul,hd]
  · unfold projectionBase;abel

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def directionalDerivative (F:MvPolynomial (Fin 4) K) (d:Fin 4→K):MvPolynomial (Fin 4) K:=
  ∑ j:Fin 4,C (d j)*pderiv j F

lemma directionalDerivative_eval (F:MvPolynomial (Fin 4) K) (d b:Fin 4→K):
    eval b (directionalDerivative F d)=(line F b d).coeff 1:=by
  rw [line_coeff_one_deriv]
  simp [directionalDerivative]

lemma pderiv_degree_le_two (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (j:Fin 4):
    (pderiv j F).totalDegree ≤ 2:=by
  conv_lhs=>rw [sum_parts_three F hF]
  simp only [map_add]
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      apply max_le
      · exact ((part_homogeneous F 0).pderiv (i:=j)).totalDegree_le.trans (by decide)
      · exact ((part_homogeneous F 1).pderiv (i:=j)).totalDegree_le.trans (by decide)
    · exact ((part_homogeneous F 2).pderiv (i:=j)).totalDegree_le.trans (by decide)
  · exact ((part_homogeneous F 3).pderiv (i:=j)).totalDegree_le.trans (by decide)

lemma directionalDerivative_degree (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (d:Fin 4→K):
    (directionalDerivative F d).totalDegree ≤ 2:=by
  unfold directionalDerivative
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  simpa using pderiv_degree_le_two F hF j

private noncomputable def projectionDiscriminant (F:MvPolynomial (Fin 4) K) (d b:Fin 4→K):K:=
  (eval b (directionalDerivative F d))^2-4*projectionLeading F d (b 0)*eval b F

private noncomputable def discriminantLine (F:MvPolynomial (Fin 4) K) (d:Fin 4→K) (c b lam:K):Polynomial K:=
  (line (directionalDerivative F d) (![c,0,b,0]:Fin 4→K) (![0,1,0,0]:Fin 4→K))^2-
   Polynomial.C (4*projectionLeading F d c)*line F (![c,0,b,0]:Fin 4→K) (![0,1,0,0]:Fin 4→K)-
   Polynomial.C lam

lemma discriminantLine_eval (F:MvPolynomial (Fin 4) K) (d:Fin 4→K) (c b t lam:K):
    (discriminantLine F d c b lam).eval t=projectionDiscriminant F d (![c,t,b,0]:Fin 4→K)-lam:=by
  unfold discriminantLine projectionDiscriminant
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,eval_line]
  have h:(![c,0,b,0]:Fin 4→K)+t•(![0,1,0,0]:Fin 4→K)=![c,t,b,0]:=by
    funext i;fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp [h]

lemma discriminantLine_nonzero_degree (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (c b lam:K)
    (hlead:eval (![0,1,0,0]:Fin 4→K) (part F 3)≠0)
    (h4:(4:K)≠0) (hδ:projectionLeading F d c≠0):
    discriminantLine F d c b lam≠0 ∧ (discriminantLine F d c b lam).natDegree ≤ 4:=by
  classical
  let P:=line F (![c,0,b,0]:Fin 4→K) (![0,1,0,0]:Fin 4→K)
  let Q:=line (directionalDerivative F d) (![c,0,b,0]:Fin 4→K) (![0,1,0,0]:Fin 4→K)
  let a:=4*projectionLeading F d c
  have ha:a≠0:=mul_ne_zero h4 hδ
  have hPdeg:P.natDegree ≤ 3:=line_degree_general F _ _ 3 hF
  have hP3:P.coeff 3≠0:=by rw [show P.coeff 3=(line F _ _).coeff 3 from rfl,line_coeff_general _ _ _ 3 hF];exact hlead
  have hQdeg:Q.natDegree ≤ 2:=line_degree_general _ _ _ 2 (directionalDerivative_degree F hF d)
  have hQsq:(Q^2).natDegree ≤ 4:=Polynomial.natDegree_pow_le_of_le 2 hQdeg
  have hCP:(Polynomial.C a*P).natDegree ≤ 3:=(Polynomial.natDegree_C_mul_le ..).trans hPdeg
  have hClam:(Polynomial.C lam).natDegree ≤ 4:=by simp
  change Q^2-Polynomial.C a*P-Polynomial.C lam≠0 ∧ _
  refine ⟨?_,?_⟩
  · intro hzero
    by_cases hQ2:Q.coeff 2=0
    · have hd1:Q.natDegree ≤ 1:=by
        by_contra! he
        have heq:Q.natDegree=2:=by omega
        have hn:Q≠0:=by intro hz;simp [hz] at he
        exact (Polynomial.leadingCoeff_ne_zero.mpr hn) (by rw [←Polynomial.coeff_natDegree,heq,hQ2])
      have hsq:(Q^2).natDegree ≤ 2:=Polynomial.natDegree_pow_le_of_le 2 hd1
      have hc:=congrArg (fun T:Polynomial K=>T.coeff 3) hzero
      simp only [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_zero,
        Polynomial.coeff_C,show (3:ℕ)≠0 by decide,if_false,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hsq.trans_lt (by decide:2 < 3)),sub_zero,zero_sub,neg_eq_zero] at hc
      exact (mul_ne_zero ha hP3) hc
    · have hc:=congrArg (fun T:Polynomial K=>T.coeff 4) hzero
      have htop:(Q^2).coeff 4=Q.coeff 2*Q.coeff 2:=by
        rw [pow_two,show (4:ℕ)=2+2 by decide,Polynomial.coeff_mul_add_eq_of_natDegree_le hQdeg hQdeg]
      simp only [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_zero,
        Polynomial.coeff_C,show (4:ℕ)≠0 by decide,if_false,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg.trans_lt (by decide:3 < 4)),mul_zero,sub_zero,htop] at hc
      exact (mul_ne_zero hQ2 hQ2) hc
  · change (Q^2-Polynomial.C a*P-Polynomial.C lam).natDegree ≤ 4
    exact Polynomial.natDegree_sub_le_of_le
      (Polynomial.natDegree_sub_le_of_le hQsq (hCP.trans (by decide:3 ≤ 4))) hClam

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem projection_discriminant_fixed_card (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (hd:BaseSingular F d) (c b lam:K) (hq:4 < Fintype.card K)
    (h4:(4:K)≠0) (hlead:eval (![0,1,0,0]:Fin 4→K) (part F 3)≠0)
    (A:Finset (Fin 4→K))
    (hc:∀ x∈A,x 0=c) (hb:∀ x∈A,projectionBase d x 2=b)
    (hlam:∀ x∈A,projectionDiscriminant F d (projectionBase d x)=lam)
    (hz:∀ x∈A,eval x F=0) (hs:∀ x∈A,¬SingularTrace F (x 0)):
    A.card ≤ 8:=by
  classical
  by_cases hA:A.Nonempty
  · obtain ⟨a,ha⟩:=hA
    have hδ:projectionLeading F d c≠0:=projection_leading_nonzero F d hd c (by simpa [hc a ha] using hs a ha)
    let P:=discriminantLine F d c b lam
    obtain ⟨hPn,hPdeg⟩:=discriminantLine_nonzero_degree F hF d c b lam hlead h4 hδ
    let V:=P.roots.toFinset
    have hV:V.card ≤ 4:=(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hPdeg)
    let f:=fun x:Fin 4→K=>projectionBase d x 1
    have hbase(x:Fin 4→K)(hx:x∈A):projectionBase d x=![c,f x,b,0]:=by
      have h0:projectionBase d x 0=c:=by simp [projectionBase,Pi.smul_apply,smul_eq_mul,hd.1,hc x hx]
      have h3:projectionBase d x 3=0:=(projection_base_identity d x hd.2.1).1
      funext j;fin_cases j <;> simp [f,h0,h3,hb x hx]
    have hf:∀ x∈A,f x∈V:=by
      intro x hx
      apply Multiset.mem_toFinset.mpr
      rw [Polynomial.mem_roots hPn,Polynomial.IsRoot.def,show P.eval (f x)=(discriminantLine F d c b lam).eval (f x) from rfl,
        discriminantLine_eval,←hbase x hx,hlam x hx,sub_self]
    rw [card_eq_sum_card_fiberwise (s:=A) (f:=f) (t:=V) hf]
    have hrow(t:K): (A.filter fun x=>f x=t).card ≤ 2:=by
      let S:=A.filter fun x=>f x=t
      let Q:=line F (![c,t,b,0]:Fin 4→K) d
      have hline:=singular_projection_line_degree F hF d hd (![c,t,b,0]:Fin 4→K) hq
      have hQdeg:Q.natDegree ≤ 2:=hline.1
      have hQ2:Q.coeff 2≠0:=by simpa [Q] using (show (line F (![c,t,b,0]:Fin 4→K) d).coeff 2≠0 from by rw [hline.2];simpa using hδ)
      have hQn:Q≠0:=by intro he;apply hQ2;simp [he]
      have hxb(x:Fin 4→K)(hx:x∈S):x=(![c,t,b,0]:Fin 4→K)+x 3•d:=by
        obtain ⟨hxA,hxt⟩:=mem_filter.mp hx
        have hh:=hbase x hxA
        rw [hxt] at hh
        exact ((projection_base_identity d x hd.2.1).2).trans (by rw [hh])
      have hi:Set.InjOn (fun x:Fin 4→K=>x 3) S:=by
        intro x hx y hy hxy
        change x 3=y 3 at hxy
        rw [hxb x hx,hxb y hy,hxy]
      have hsub:S.image (fun x:Fin 4→K=>x 3)⊆Q.roots.toFinset:=by
        intro r hr
        obtain ⟨x,hx,rfl⟩:=mem_image.mp hr
        apply Multiset.mem_toFinset.mpr
        rw [Polynomial.mem_roots hQn,Polynomial.IsRoot.def,show Q.eval (x 3)=(line F _ d).eval (x 3) from rfl,eval_line,←hxb x hx]
        exact hz x (mem_filter.mp hx).1
      change S.card ≤ 2
      rw [←card_image_of_injOn hi]
      exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQdeg))
    calc
      _ ≤ ∑ t∈V,2:=sum_le_sum fun t _=>hrow t
      _=V.card*2:=by simp
      _ ≤ 8:=by omega
  · simp [not_nonempty_iff_eq_empty.mp hA]

theorem projection_discriminant_repertoire_bound (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (h4:(4:K)≠0) (hlead:eval (![0,1,0,0]:Fin 4→K) (part F 3)≠0)
    (A:Finset (Fin 4→K)) (L:K→Finset K) (m:ℕ)
    (hm:∀ c,(L c).card ≤ m)
    (hL:∀ x∈A,projectionDiscriminant F d (projectionBase d x)∈L (x 0))
    (hz:∀ x∈A,eval x F=0) (hs:∀ x∈A,¬SingularTrace F (x 0)):
    A.card ≤ 8*m*(Fintype.card K)^2:=by
  classical
  rw [card_eq_sum_card_fiberwise (s:=A) (f:=fun x:Fin 4→K=>x 0) (t:=univ) (fun x _=>mem_univ _)]
  have hrow(c:K):(A.filter fun x=>x 0=c).card ≤ 8*m*Fintype.card K:=by
    let R:=A.filter fun x=>x 0=c
    let f:=fun x:Fin 4→K=>projectionBase d x 2
    change R.card ≤ _
    rw [card_eq_sum_card_fiberwise (s:=R) (f:=f) (t:=univ) (fun x _=>mem_univ _)]
    have hcol(b:K):(R.filter fun x=>f x=b).card ≤ 8*m:=by
      let S:=R.filter fun x=>f x=b
      let g:=fun x:Fin 4→K=>projectionDiscriminant F d (projectionBase d x)
      have hg:∀ x∈S,g x∈L c:=by
        intro x hx
        obtain ⟨hxR,_⟩:=mem_filter.mp hx
        obtain ⟨hxA,hxc⟩:=mem_filter.mp hxR
        simpa [g,hxc] using hL x hxA
      change S.card ≤ _
      rw [card_eq_sum_card_fiberwise (s:=S) (f:=g) (t:=L c) hg]
      have hsmall(lam:K):(S.filter fun x=>g x=lam).card ≤ 8:=by
        let T:=S.filter fun x=>g x=lam
        have hTA:T⊆A:=(filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _))
        exact projection_discriminant_fixed_card F hF d hd c b lam hq h4 hlead T
          (fun x hx=>(mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2)
          (fun x hx=>(mem_filter.mp (mem_filter.mp hx).1).2)
          (fun x hx=>(mem_filter.mp hx).2)
          (fun x hx=>hz x (hTA hx)) (fun x hx=>hs x (hTA hx))
      calc
        _ ≤ ∑ lam∈L c,8:=sum_le_sum fun lam _=>hsmall lam
        _=(L c).card*8:=by simp
        _ ≤ 8*m:=by have h:=hm c;omega
    calc
      _ ≤ ∑ b:K,8*m:=sum_le_sum fun b _=>hcol b
      _=8*m*Fintype.card K:=by simp [mul_comm]
  calc
    _ ≤ ∑ c:K,8*m*Fintype.card K:=sum_le_sum fun c _=>hrow c
    _=8*m*(Fintype.card K)^2:=by simp [pow_two,mul_comm,mul_left_comm,mul_assoc]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def projectedDiscriminantLine (F:MvPolynomial (Fin 4) K) (d b r:Fin 4→K) (lam:K):Polynomial K:=
  (line (directionalDerivative F d) b r)^2-
   Polynomial.C (4*projectionLeading F d (b 0))*line F b r-Polynomial.C lam

lemma projectedDiscriminantLine_eval (F:MvPolynomial (Fin 4) K) (d b r:Fin 4→K) (t lam:K) (hr:r 0=0):
    (projectedDiscriminantLine F d b r lam).eval t=projectionDiscriminant F d (b+t•r)-lam:=by
  unfold projectedDiscriminantLine projectionDiscriminant
  simp [eval_line,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hr]

lemma projectedDiscriminantLine_nonzero_degree (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d b r:Fin 4→K) (lam:K)
    (hlead:eval r (part F 3)≠0)
    (h4:(4:K)≠0) (hδ:projectionLeading F d (b 0)≠0):
    projectedDiscriminantLine F d b r lam≠0 ∧ (projectedDiscriminantLine F d b r lam).natDegree ≤ 4:=by
  classical
  let P:=line F b r
  let Q:=line (directionalDerivative F d) b r
  let a:=4*projectionLeading F d (b 0)
  have ha:a≠0:=mul_ne_zero h4 hδ
  have hPdeg:P.natDegree ≤ 3:=line_degree_general F _ _ 3 hF
  have hP3:P.coeff 3≠0:=by rw [show P.coeff 3=(line F _ _).coeff 3 from rfl,line_coeff_general _ _ _ 3 hF];exact hlead
  have hQdeg:Q.natDegree ≤ 2:=line_degree_general _ _ _ 2 (directionalDerivative_degree F hF d)
  have hQsq:(Q^2).natDegree ≤ 4:=Polynomial.natDegree_pow_le_of_le 2 hQdeg
  have hCP:(Polynomial.C a*P).natDegree ≤ 3:=(Polynomial.natDegree_C_mul_le ..).trans hPdeg
  have hClam:(Polynomial.C lam).natDegree ≤ 4:=by simp
  change Q^2-Polynomial.C a*P-Polynomial.C lam≠0 ∧ _
  refine ⟨?_,?_⟩
  · intro hzero
    by_cases hQ2:Q.coeff 2=0
    · have hd1:Q.natDegree ≤ 1:=by
        by_contra! he
        have heq:Q.natDegree=2:=by omega
        have hn:Q≠0:=by intro hz;simp [hz] at he
        exact (Polynomial.leadingCoeff_ne_zero.mpr hn) (by rw [←Polynomial.coeff_natDegree,heq,hQ2])
      have hsq:(Q^2).natDegree ≤ 2:=Polynomial.natDegree_pow_le_of_le 2 hd1
      have hc:=congrArg (fun T:Polynomial K=>T.coeff 3) hzero
      simp only [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_zero,
        Polynomial.coeff_C,show (3:ℕ)≠0 by decide,if_false,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hsq.trans_lt (by decide:2 < 3)),sub_zero,zero_sub,neg_eq_zero] at hc
      exact (mul_ne_zero ha hP3) hc
    · have hc:=congrArg (fun T:Polynomial K=>T.coeff 4) hzero
      have htop:(Q^2).coeff 4=Q.coeff 2*Q.coeff 2:=by
        rw [pow_two,show (4:ℕ)=2+2 by decide,Polynomial.coeff_mul_add_eq_of_natDegree_le hQdeg hQdeg]
      simp only [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_zero,
        Polynomial.coeff_C,show (4:ℕ)≠0 by decide,if_false,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg.trans_lt (by decide:3 < 4)),mul_zero,sub_zero,htop] at hc
      exact (mul_ne_zero hQ2 hQ2) hc
  · change (Q^2-Polynomial.C a*P-Polynomial.C lam).natDegree ≤ 4
    exact Polynomial.natDegree_sub_le_of_le
      (Polynomial.natDegree_sub_le_of_le hQsq (hCP.trans (by decide:3 ≤ 4))) hClam

theorem projection_discriminant_general_line_fixed_card (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d b r:Fin 4→K) (hd:BaseSingular F d) (hr:r 0=0) (lam:K)
    (hq:4 < Fintype.card K) (h4:(4:K)≠0) (hlead:eval r (part F 3)≠0)
    (A:Finset (Fin 4→K)) (t:(Fin 4→K)→K)
    (hb:∀ x∈A,projectionBase d x=b+t x•r)
    (hlam:∀ x∈A,projectionDiscriminant F d (projectionBase d x)=lam)
    (hz:∀ x∈A,eval x F=0) (hs:∀ x∈A,¬SingularTrace F (x 0)):
    A.card ≤ 8:=by
  classical
  have hc(x:Fin 4→K)(hx:x∈A):x 0=b 0:=by
    have hh:=congrFun (hb x hx) 0
    simpa [projectionBase,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hd.1,hr] using hh
  by_cases hA:A.Nonempty
  · obtain ⟨a,ha⟩:=hA
    have hδ:projectionLeading F d (b 0)≠0:=projection_leading_nonzero F d hd (b 0) (by simpa [hc a ha] using hs a ha)
    let P:=projectedDiscriminantLine F d b r lam
    obtain ⟨hPn,hPdeg⟩:=projectedDiscriminantLine_nonzero_degree F hF d b r lam hlead h4 hδ
    let V:=P.roots.toFinset
    have hV:V.card ≤ 4:=(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hPdeg)
    have hf:∀ x∈A,t x∈V:=by
      intro x hx
      apply Multiset.mem_toFinset.mpr
      rw [Polynomial.mem_roots hPn,Polynomial.IsRoot.def,show P.eval (t x)=(projectedDiscriminantLine F d b r lam).eval (t x) from rfl,
        projectedDiscriminantLine_eval F d b r (t x) lam hr,←hb x hx,hlam x hx,sub_self]
    rw [card_eq_sum_card_fiberwise (s:=A) (f:=t) (t:=V) hf]
    have hrow(v:K): (A.filter fun x=>t x=v).card ≤ 2:=by
      let S:=A.filter fun x=>t x=v
      let Q:=line F (b+v•r) d
      have hline:=singular_projection_line_degree F hF d hd (b+v•r) hq
      have hQdeg:Q.natDegree ≤ 2:=hline.1
      have hQ2:Q.coeff 2≠0:=by rw [show Q.coeff 2=(line F (b+v•r) d).coeff 2 from rfl,hline.2];simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hr] using hδ
      have hQn:Q≠0:=by intro he;apply hQ2;simp [he]
      have hxb(x:Fin 4→K)(hx:x∈S):x=(b+v•r)+x 3•d:=by
        obtain ⟨hxA,hxt⟩:=mem_filter.mp hx
        have hh:=hb x hxA
        rw [hxt] at hh
        exact ((projection_base_identity d x hd.2.1).2).trans (by rw [hh])
      have hi:Set.InjOn (fun x:Fin 4→K=>x 3) S:=by
        intro x hx y hy hxy
        change x 3=y 3 at hxy
        rw [hxb x hx,hxb y hy,hxy]
      have hsub:S.image (fun x:Fin 4→K=>x 3)⊆Q.roots.toFinset:=by
        intro u hu
        obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
        apply Multiset.mem_toFinset.mpr
        rw [Polynomial.mem_roots hQn,Polynomial.IsRoot.def,show Q.eval (x 3)=(line F _ d).eval (x 3) from rfl,eval_line,←hxb x hx]
        exact hz x (mem_filter.mp hx).1
      change S.card ≤ 2
      rw [←card_image_of_injOn hi]
      exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQdeg))
    calc
      _ ≤ ∑ v∈V,2:=sum_le_sum fun v _=>hrow v
      _=V.card*2:=by simp
      _ ≤ 8:=by omega
  · simp [not_nonempty_iff_eq_empty.mp hA]

end CR68N14
end

section

open Finset
namespace CR68N9
variable {X Y V I:Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq V] [Fintype I] [DecidableEq I]

private def fibre (f:I→X→Y) (A:Finset X) (i:I) (y:Y):Finset X:=A.filter fun x=>f i x=y

private def repertoire (f:I→X→Y) (v:X→V) (A:Finset X) (i:I) (y:Y):Finset V:=
  (fibre f A i y).image v

end CR68N9
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N9
variable {K I:Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

private noncomputable def baseDirectionParam (d r x:Fin 4→K):K:=
  if r 1=0 then projectionBase d x 2/r 2 else projectionBase d x 1/r 1

private noncomputable def baseDirectionLabel (d r x:Fin 4→K):K×K:=
  (x 0,if r 1=0 then projectionBase d x 1 else projectionBase d x 2-baseDirectionParam d r x*r 2)

private def baseDirectionAnchor (r:Fin 4→K) (y:K×K):Fin 4→K:=
  if r 1=0 then ![y.1,y.2,0,0] else ![y.1,0,y.2,0]

lemma baseDirection_representation (d r x:Fin 4→K) (hd0:d 0=0) (hd3:d 3=1)
    (hr0:r 0=0) (hr3:r 3=0) (hrn:r≠0):
    projectionBase d x=baseDirectionAnchor r (baseDirectionLabel d r x)+baseDirectionParam d r x•r:=by
  have hx0:projectionBase d x 0=x 0:=by simp [projectionBase,Pi.smul_apply,smul_eq_mul,hd0]
  have hx3:projectionBase d x 3=0:=(projection_base_identity d x hd3).1
  unfold baseDirectionAnchor baseDirectionLabel baseDirectionParam
  by_cases hr1:r 1=0
  · have hr2:r 2≠0:=by intro hr2;apply hrn;funext j;fin_cases j <;> assumption
    simp only [if_pos hr1]
    funext j;fin_cases j <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx0,hx3,hr0,hr1,hr3,hr2]
  · simp only [if_neg hr1]
    funext j;fin_cases j <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx0,hx3,hr0,hr3,hr1]

end CR68N14
end

section

open Finset
namespace CR68N9
variable {X Y V I:Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype Y]

private def truncatedPotential (f:I→X→Y) (A:Finset X) (C:ℕ):ℕ:=
  ∑ i:I,∑ y:Y,min C (fibre f A i y).card

private def thinDirections (f:I→X→Y) (v:X→V) (A:Finset X) (m:ℕ) (x:X):Finset I:=
  univ.filter fun i=>(repertoire f v A i (f i x)).card ≤ m

lemma truncatedPotential_le (f:I→X→Y) (A:Finset X) (C:ℕ):
    truncatedPotential f A C ≤ C*Fintype.card I*Fintype.card Y:=by
  unfold truncatedPotential
  calc
    _ ≤ ∑ i:I,∑ y:Y,C:=by
      apply sum_le_sum
      intro i _
      exact sum_le_sum (fun y _=>min_le_left _ _)
    _=C*Fintype.card I*Fintype.card Y:=by simp [mul_comm,mul_left_comm,mul_assoc]

end CR68N9
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8 CR68N9
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def slopeDirection (s:K):Fin 4→K:=![0,1,s,0]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma slope_label_formula (d x:Fin 4→K) (s:K):
    baseDirectionLabel d (slopeDirection s) x=
      (x 0,projectionBase d x 2-projectionBase d x 1*s):=by
  simp [baseDirectionLabel,baseDirectionParam,slopeDirection]

private noncomputable def projectedTrace (d:Fin 4→K) (A:Finset (Fin 4→K)) (c:K):Finset (Fin 4→K):=
  (A.filter fun x=>x 0=c).image (projectionBase d)

theorem projected_row_density (F:MvPolynomial (Fin 4) K) (d:Fin 4→K)
    (hd0:d 0=0) (hd3:d 3=1) (A:Finset (Fin 4→K)) (m:ℕ) (x:Fin 4→K) (hx:x∈A)
    (hgood:(thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
        (fun a=>projectionDiscriminant F d (projectionBase d a)) A m x).card < (Fintype.card K+1)/2):
    m*(Fintype.card K-(Fintype.card K+1)/2+1)+1 ≤ (projectedTrace d A (x 0)).card:=by
  classical
  let f:=fun s:K=>baseDirectionLabel d (slopeDirection s)
  let v:=fun a=>projectionDiscriminant F d (projectionBase d a)
  let X:=projectionBase d x
  let P:=projectedTrace d A (x 0)
  let G:Finset K:=univ.filter fun s=>m < (repertoire f v A s (f s x)).card
  let T:=thinDirections f v A m x
  have hGcard:G.card+T.card=Fintype.card K:=by
    simpa [G,T,thinDirections,not_lt] using (card_filter_add_card_filter_not
      (s:=(univ:Finset K)) (fun s=>m < (repertoire f v A s (f s x)).card))
  have hTcard:T.card < (Fintype.card K+1)/2:=hgood
  have hGlarge : Fintype.card K-(Fintype.card K+1)/2+1 ≤ G.card:=by omega
  let U:=fun s:K=>(fibre f A s (f s x)).image (projectionBase d)
  let V:=fun s:K=>(U s).erase X
  have hXU(s:K):X∈U s:=mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)
  have hXP:X∈P:=mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)
  have hVlarge(s:K)(hs:s∈G):m ≤ (V s).card:=by
    have hm:m < (repertoire f v A s (f s x)).card:=(mem_filter.mp hs).2
    have he:repertoire f v A s (f s x)=(U s).image (projectionDiscriminant F d):=by
      unfold repertoire U v
      rw [image_image]
      rfl
    have hcard:(repertoire f v A s (f s x)).card ≤ (U s).card:=by rw [he];exact card_image_le
    rw [show (V s).card=(U s).card-1 from card_erase_of_mem (hXU s)]
    omega
  have hP0(y:Fin 4→K):projectionBase d y 0=y 0:=by simp [projectionBase,Pi.smul_apply,smul_eq_mul,hd0]
  have hP3(y:Fin 4→K):projectionBase d y 3=0:=(projection_base_identity d y hd3).1
  have hUprop(s:K)(z:Fin 4→K)(hz:z∈U s):
      z 0=x 0 ∧ z 3=0 ∧ z 2-z 1*s=X 2-X 1*s:=by
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hz
    have hh:f s y=f s x:=(mem_filter.mp hy).2
    change baseDirectionLabel d (slopeDirection s) y=baseDirectionLabel d (slopeDirection s) x at hh
    rw [slope_label_formula,slope_label_formula] at hh
    exact ⟨(hP0 y).trans (congrArg Prod.fst hh),hP3 y,congrArg Prod.snd hh⟩
  have hdisj:(G:Set K).PairwiseDisjoint V:=by
    intro s hs t ht hst
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨hn,hzU⟩:=mem_erase.mp hz
    obtain ⟨_,hzU'⟩:=mem_erase.mp hz'
    obtain ⟨hz0,hz3,hzS⟩:=hUprop s z hzU
    obtain ⟨_,_,hzT⟩:=hUprop t z hzU'
    have hprod:(z 1-X 1)*(s-t)=0:=by linear_combination hzT-hzS
    have hz1:z 1=X 1:=sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hst))
    have hz2:z 2=X 2:=by rw [hz1] at hzS;linear_combination hzS
    apply hn
    funext i
    fin_cases i
    · exact hz0.trans (hP0 x).symm
    · exact hz1
    · exact hz2
    · exact hz3.trans (hP3 x).symm
  have hsub:G.biUnion V⊆P.erase X:=by
    intro z hz
    obtain ⟨s,hs,hzV⟩:=mem_biUnion.mp hz
    obtain ⟨hne,hzU⟩:=mem_erase.mp hzV
    apply mem_erase.mpr
    refine ⟨hne,?_⟩
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hzU
    obtain ⟨hyA,hyf⟩:=mem_filter.mp hy
    change baseDirectionLabel d (slopeDirection s) y=baseDirectionLabel d (slopeDirection s) x at hyf
    rw [slope_label_formula,slope_label_formula] at hyf
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hyA,congrArg Prod.fst hyf⟩)
  have hsum: G.card*m ≤ (P.erase X).card:=by
    calc
      _=∑ s∈G,m:=by simp
      _ ≤ ∑ s∈G,(V s).card:=sum_le_sum fun s hs=>hVlarge s hs
      _=(G.biUnion V).card:=(card_biUnion hdisj).symm
      _ ≤ (P.erase X).card:=card_le_card hsub
  have hp:(P.erase X).card+1=P.card:=card_erase_add_one hXP
  change m*(Fintype.card K-(Fintype.card K+1)/2+1)+1 ≤ P.card
  have hh:=Nat.mul_le_mul_right m hGlarge
  rw [Nat.mul_comm m]
  omega

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def projectionRepertoire (F:MvPolynomial (Fin 4) K) (d:Fin 4→K)
    (A:Finset (Fin 4→K)) (c b:K):Finset K:=by
  classical
  exact (A.filter fun x=>x 0=c ∧ projectionBase d x 2=b).image
    fun x=>projectionDiscriminant F d (projectionBase d x)

end CR68N14
end

section

namespace CR68N7
open Finset MvPolynomial CR68N12 CR68N14 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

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

end CR68N7
end

section

open Finset MvPolynomial
namespace CR68N7
open CR68N12 CR68N14 CR68N8 CR68N3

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

end CR68N7
end

section

open Finset MvPolynomial
namespace CR68N7
open CR68N12 CR68N14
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

end CR68N7
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N8 CR68N3 CR68N7

private def TraceRowsClosed {K:Type*} [Field K] (A B:Finset (Fin 4→K)):Prop:=
  ∀ x∈B,∀ y∈A,y 0=x 0→y∈B

theorem twist_cover_mono {K:Type*} [Field K] [Fintype K] [DecidableEq K]
    (A B:Finset (Fin 4→K)) (hBA:B⊆A) (c:K):
    TwistCoveredTrace A c→TwistCoveredTrace B c:=by
  rintro ⟨L,er,es,eh,n,k,hL,hs,hn,hk,hcov⟩
  exact ⟨L,er,es,eh,n,k,hL,hs,hn,hk,fun a ha hac=>hcov a (hBA ha) hac⟩

private def ExtensionSmoothTrace (p:ℕ) [Fact p.Prime]
    (F:MvPolynomial (Fin 4) (ZMod p)) (c:ZMod p):Prop:=
  ¬SingularTrace F c ∧
    ∀ (E:Type) [Field E] [Fintype E] (i:ZMod p→+*E),
      (Fintype.card E=p^2 ∨ Fintype.card E=p^3)→¬SingularTrace (map i F) (i c)

theorem uniform_twist_trace_trim_closed :
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime],3 < p→
    ∀ (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
    NoAffineSingular F→NoInfinitySingular F→
    (∀ w:Fin 4→ZMod p,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)→
    ∀ (A:Finset (Fin 4→ZMod p)),(∀ a∈A,eval a F=0)→
    ∃ B:Finset (Fin 4→ZMod p),B⊆A ∧ TraceRowsClosed A B ∧ A.card ≤ B.card+C*p^2 ∧
      ∀ a∈B,¬TwistCoveredTrace B (a 0):=by
  classical
  obtain ⟨C,hC⟩:=uniform_twist_covered_trace_trim
  refine ⟨C,?_⟩
  intro p _ hp F hF hA hI han A hAz
  have hA':¬∃ x:Fin 4→ZMod p,eval x F=0 ∧ ∀ j,eval x (pderiv j F)=0:=by
    rintro ⟨x,hz,hder⟩;exact hA x ⟨hz,hder⟩
  have hI':¬∃ v:Fin 4→ZMod p,v≠0 ∧ eval v (part F 3)=0 ∧
      (∀ j,eval v (pderiv j (part F 3))=0) ∧ eval v (part F 2)=0:=by
    rintro ⟨v,hv,hz,hder,h2⟩;exact hI v hv ⟨hz,hder,h2⟩
  obtain ⟨T,hTA,hcard,ht⟩:=hC p hp F hF hA' hI' han A hAz
  let B:=A.filter fun x=>¬TwistCoveredTrace A (x 0)
  have hBA:B⊆A:=filter_subset _ _
  have hTB:T⊆B:=by
    intro x hx
    refine mem_filter.mpr ⟨hTA hx,?_⟩
    intro h
    exact ht x hx (twist_cover_mono A T hTA (x 0) h)
  have hclosed:TraceRowsClosed A B:=by
    intro x hx y hy hyc
    exact mem_filter.mpr ⟨hy,by rw [hyc];exact (mem_filter.mp hx).2⟩
  refine ⟨B,hBA,hclosed,hcard.trans (Nat.add_le_add_right (card_le_card hTB) _),?_⟩
  intro x hx h
  apply (mem_filter.mp hx).2
  obtain ⟨L,er,es,eh,n,k,hL,hspan,hn,hk,hcov⟩:=h
  exact ⟨L,er,es,eh,n,k,hL,hspan,hn,hk,fun a ha hac=>hcov a (hclosed x hx a ha hac) hac⟩

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12 CR68N3 CR68N7 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem slope_repertoire_preserved_by_row_closed (F:MvPolynomial (Fin 4) K)
    (d:Fin 4→K) (A B:Finset (Fin 4→K)) (hBA:B⊆A)
    (hclosed:TraceRowsClosed A B) (x:Fin 4→K) (hx:x∈B) (s:K):
    repertoire (fun j=>baseDirectionLabel d (slopeDirection j))
      (fun y=>projectionDiscriminant F d (projectionBase d y)) B s
        (baseDirectionLabel d (slopeDirection s) x)=
    repertoire (fun j=>baseDirectionLabel d (slopeDirection j))
      (fun y=>projectionDiscriminant F d (projectionBase d y)) A s
        (baseDirectionLabel d (slopeDirection s) x):=by
  classical
  unfold repertoire fibre
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨hyB,hyf⟩:=mem_filter.mp hy
    exact mem_filter.mpr ⟨hBA hyB,hyf⟩
  · intro hy
    obtain ⟨hyA,hyf⟩:=mem_filter.mp hy
    have hlabel:baseDirectionLabel d (slopeDirection s) y=baseDirectionLabel d (slopeDirection s) x:=hyf
    rw [slope_label_formula,slope_label_formula] at hlabel
    have htrace:y 0=x 0:=congrArg Prod.fst hlabel
    exact mem_filter.mpr ⟨hclosed x hx y hyA htrace,hyf⟩

theorem thin_slopes_preserved_by_row_closed (F:MvPolynomial (Fin 4) K)
    (d:Fin 4→K) (A B:Finset (Fin 4→K)) (hBA:B⊆A)
    (hclosed:TraceRowsClosed A B) (x:Fin 4→K) (hx:x∈B) (m:ℕ):
    thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
      (fun y=>projectionDiscriminant F d (projectionBase d y)) B m x=
    thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
      (fun y=>projectionDiscriminant F d (projectionBase d y)) A m x:=by
  classical
  unfold thinDirections
  ext s
  simp only [mem_filter,mem_univ,true_and]
  rw [slope_repertoire_preserved_by_row_closed F d A B hBA hclosed x hx s]

end CR68N14
end

section

open Finset
namespace CR68N9
variable {X Y V I:Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype Y]

private def protectedPotential (f:I→X→Y) (A:Finset X) (C L:ℕ) (i:I):ℕ:=
  truncatedPotential f A C + L*(∑ y:Y,min C (fibre f A i y).card)

theorem protected_many_direction_prune (f:I→X→Y) (v:X→V) (A:Finset X) (m C L:ℕ) (j:I)
    (hsmall:∀ S⊆A,∀ i y,(repertoire f v S i y).card ≤ m→(fibre f S i y).card ≤ C):
    ∃ B⊆A,L*A.card+protectedPotential f B C L j ≤ L*B.card+protectedPotential f A C L j ∧
      ∀ x∈B,(thinDirections f v B m x).card < L ∧ j∉thinDirections f v B m x:=by
  classical
  suffices hh:∀ S⊆A,∃ B⊆S,L*S.card+protectedPotential f B C L j ≤ L*B.card+protectedPotential f S C L j ∧
      ∀ x∈B,(thinDirections f v B m x).card < L ∧ j∉thinDirections f v B m x by exact hh A Subset.rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hSA
    by_cases hg:∀ x∈S,(thinDirections f v S m x).card < L ∧ j∉thinDirections f v S m x
    · exact ⟨S,Subset.rfl,le_rfl,hg⟩
    · push_neg at hg
      obtain ⟨x,hx,hthin⟩:=hg
      let T:=S.erase x
      have hTS:T⊆S:=erase_subset _ _
      have hstrict:T⊂S:=erase_ssubset hx
      obtain ⟨B,hBT,hTB,hB⟩:=ih T hstrict (hTS.trans hSA)
      have hcard:T.card+1=S.card:=card_erase_add_one hx
      let inner:=fun U:Finset X=>fun i:I=>∑ y:Y,min C (fibre f U i y).card
      let thin:=thinDirections f v S m x
      have hthinOr:L ≤ thin.card ∨ j∈thin:=by
        by_cases hh:thin.card < L
        · exact Or.inr (hthin hh)
        · exact Or.inl (Nat.le_of_not_gt hh)
      have hinnerMono(i:I)(y:Y):min C (fibre f T i y).card ≤ min C (fibre f S i y).card:=by
        apply min_le_min_left
        apply card_le_card
        intro z hz
        obtain ⟨hzT,hzy⟩:=mem_filter.mp hz
        exact mem_filter.mpr ⟨hTS hzT,hzy⟩
      have hinner(i:I):inner T i+(if i∈thin then 1 else 0) ≤ inner S i:=by
        by_cases hi:i∈thin
        · rw [if_pos hi]
          have hthin':(repertoire f v S i (f i x)).card ≤ m:=(mem_filter.mp hi).2
          have hc:(fibre f S i (f i x)).card ≤ C:=hsmall S hSA i (f i x) hthin'
          have hxf:x∈fibre f S i (f i x):=mem_filter.mpr ⟨hx,rfl⟩
          have he:fibre f T i (f i x)=(fibre f S i (f i x)).erase x:=by
            ext z
            simp [fibre,T,and_assoc,and_left_comm,ne_comm]
          have hlt:min C (fibre f T i (f i x)).card < min C (fibre f S i (f i x)).card:=by
            rw [min_eq_right hc,he,card_erase_of_mem hxf]
            exact (min_le_right _ _).trans_lt (Nat.sub_lt (card_pos.mpr ⟨x,hxf⟩) (by decide))
          have hh:inner T i < inner S i:=by
            unfold inner
            apply sum_lt_sum
            · intro y _;exact hinnerMono i y
            · exact ⟨f i x,mem_univ _,hlt⟩
          omega
        · rw [if_neg hi,add_zero]
          exact sum_le_sum (fun y _=>hinnerMono i y)
      have hdrop:truncatedPotential f T C+thin.card ≤ truncatedPotential f S C:=by
        have hsum:(∑ i:I,if i∈thin then (1:ℕ) else 0)=thin.card:=by simp
        change (∑ i:I,inner T i)+thin.card ≤ ∑ i:I,inner S i
        rw [←hsum,←sum_add_distrib]
        exact sum_le_sum fun i _=>hinner i
      have hfixed:inner T j ≤ inner S j:=sum_le_sum (fun y _=>hinnerMono j y)
      have hdropProtected:protectedPotential f T C L j + L ≤ protectedPotential f S C L j:=by
        change truncatedPotential f T C+L*inner T j+L ≤ truncatedPotential f S C+L*inner S j
        rcases hthinOr with hmany|hfixedthin
        · have hm:=Nat.mul_le_mul_left L hfixed
          omega
        · have hh:=hinner j
          rw [if_pos hfixedthin] at hh
          have hh':L*inner T j+L ≤ L*inner S j:=by simpa [Nat.mul_add] using Nat.mul_le_mul_left L hh
          omega
      refine ⟨B,hBT.trans hTS,?_ ,hB⟩
      have hmul:L*S.card=L*T.card+L:=by rw [←hcard,Nat.mul_add,mul_one]
      rw [hmul]
      omega

lemma protectedPotential_le (f:I→X→Y) (A:Finset X) (C L:ℕ) (i:I):
    protectedPotential f A C L i ≤ C*Fintype.card I*Fintype.card Y+L*(C*Fintype.card Y):=by
  unfold protectedPotential
  apply Nat.add_le_add (truncatedPotential_le f A C)
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ y:Y,C:=sum_le_sum (fun y _=>min_le_left _ _)
    _ = C*Fintype.card Y:=by simp [mul_comm]

end CR68N9
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8 CR68N9
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem protected_majority_projection_discriminant_trim (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K) (h4:(4:K)≠0)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (A:Finset (Fin 4→K)) (m:ℕ)
    (hz:∀ x∈A,eval x F=0) (hs:∀ x∈A,¬SingularTrace F (x 0)):
    ∃ B:Finset (Fin 4→K),B⊆A ∧ A.card ≤ B.card+24*m*(Fintype.card K)^2 ∧
      ∀ x∈B,(thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
        (fun x=>projectionDiscriminant F d (projectionBase d x)) B m x).card < (Fintype.card K+1)/2 ∧
        (0:K)∉thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
          (fun x=>projectionDiscriminant F d (projectionBase d x)) B m x:=by
  classical
  let r:=slopeDirection (K:=K)
  have hr:∀ i,r i 0=0 ∧ r i 3=0 ∧ r i≠0:=by
    intro i
    refine ⟨by simp [r,slopeDirection],by simp [r,slopeDirection],?_⟩
    intro h
    have hh:=congrFun h 1
    simp [r,slopeDirection] at hh
  let f:=fun i=>baseDirectionLabel d (r i)
  let v:=fun x=>projectionDiscriminant F d (projectionBase d x)
  have hsmall:∀ S⊆A,∀ i y,(repertoire f v S i y).card ≤ m→(fibre f S i y).card ≤ 8*m:=by
    intro S hSA i y hm
    let T:=fibre f S i y
    let L:=repertoire f v S i y
    have hg:∀ x∈T,v x∈L:=fun x hx=>mem_image_of_mem _ hx
    change T.card ≤ _
    rw [card_eq_sum_card_fiberwise (s:=T) (f:=v) (t:=L) hg]
    have hsmall'(lam:K):(T.filter fun x=>v x=lam).card ≤ 8:=by
      let U:=T.filter fun x=>v x=lam
      have hUT:U⊆T:=filter_subset _ _
      have hTS:T⊆S:=filter_subset _ _
      have hUA:U⊆A:=hUT.trans (hTS.trans hSA)
      apply projection_discriminant_general_line_fixed_card F hF d (baseDirectionAnchor (r i) y) (r i)
        hd (hr i).1 lam hq h4 (han _ (hr i).1 (hr i).2.1 (hr i).2.2) U (baseDirectionParam d (r i))
      · intro x hx
        have hlabel:f i x=y:=(mem_filter.mp (hUT hx)).2
        have hh:=baseDirection_representation d (r i) x hd.1 hd.2.1 (hr i).1 (hr i).2.1 (hr i).2.2
        change baseDirectionLabel d (r i) x=y at hlabel
        simpa [hlabel] using hh
      · intro x hx;exact (mem_filter.mp hx).2
      · intro x hx;exact hz x (hUA hx)
      · intro x hx;exact hs x (hUA hx)
    calc
      _ ≤ ∑ lam∈L,8:=sum_le_sum fun lam _=>hsmall' lam
      _=L.card*8:=by simp
      _ ≤ 8*m:=by change L.card ≤ m at hm;omega

  let L:=(Fintype.card K+1)/2
  have hL:0 < L:=by dsimp [L];omega
  have hqL:Fintype.card K ≤ 2*L:=by dsimp [L];omega
  obtain ⟨B,hBA,hcard,hgood⟩:=protected_many_direction_prune f v A m (8*m) L (0:K) hsmall
  have hpot:protectedPotential f A (8*m) L (0:K) ≤ 8*m*Fintype.card K*(Fintype.card K)^2+L*(8*m*(Fintype.card K)^2):=by
    have h:=protectedPotential_le f A (8*m) L (0:K)
    simpa [Fintype.card_prod,pow_two,mul_comm,mul_left_comm,mul_assoc] using h
  have hdrop:L*A.card ≤ L*B.card+8*m*Fintype.card K*(Fintype.card K)^2+L*(8*m*(Fintype.card K)^2):=by omega
  have hR:8*m*Fintype.card K*(Fintype.card K)^2 ≤ L*(16*m*(Fintype.card K)^2):=by
    calc
      _ ≤ 8*m*(2*L)*(Fintype.card K)^2:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqL)
      _=_:=by ring
  have hfin:L*A.card ≤ L*(B.card+24*m*(Fintype.card K)^2):=by
    rw [Nat.mul_add]
    have hh:L*(24*m*(Fintype.card K)^2)=L*(16*m*(Fintype.card K)^2)+L*(8*m*(Fintype.card K)^2):=by ring
    rw [hh]
    omega
  exact ⟨B,hBA,Nat.le_of_mul_le_mul_left hfin hL,hgood⟩

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12 CR68N3 CR68N7 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma slope_zero_repertoire (F:MvPolynomial (Fin 4) K)
    (d:Fin 4→K) (A:Finset (Fin 4→K)) (x:Fin 4→K):
    repertoire (fun j=>baseDirectionLabel d (slopeDirection j))
      (fun y=>projectionDiscriminant F d (projectionBase d y)) A (0:K)
      (baseDirectionLabel d (slopeDirection (0:K)) x)=
        projectionRepertoire F d A (x 0) (projectionBase d x 2):=by
  classical
  unfold repertoire fibre projectionRepertoire
  congr 1
  ext y
  simp [slope_label_formula]

theorem uniform_protected_majority_twist_trim :
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime],3 < p→
    ∀ (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
    NoAffineSingular F→NoInfinitySingular F→
    (∀ w:Fin 4→ZMod p,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)→
    ∀ (d:Fin 4→ZMod p),BaseSingular F d→
    ∀ (A:Finset (Fin 4→ZMod p)) (m:ℕ),TraceCap p A→
    (∀ a∈A,eval a F=0)→(∀ a∈A,ExtensionSmoothTrace p F (a 0))→
    ∃ B:Finset (Fin 4→ZMod p),B⊆A ∧ TraceCap p B ∧ A.card ≤ B.card+(24*m+C)*p^2 ∧
      (∀ a∈B,ExtensionSmoothTrace p F (a 0) ∧ ¬TwistCoveredTrace B (a 0)) ∧
      (∀ x∈B,(thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
        (fun y=>projectionDiscriminant F d (projectionBase d y)) B m x).card < (p+1)/2 ∧
        m < (projectionRepertoire F d B (x 0) (projectionBase d x 2)).card) ∧
      (∀ x∈B,m*(p-(p+1)/2+1)+1 ≤ (projectedTrace d B (x 0)).card):=by
  classical
  obtain ⟨C,hC⟩:=uniform_twist_trace_trim_closed
  refine ⟨C,?_⟩
  intro p _ hp F hF hA hI han d hd A m hcap hAz hgood
  have hq:4 < Fintype.card (ZMod p):=by
    rw [ZMod.card]
    have hpprime:Nat.Prime p:=Fact.out
    have hp4:p≠4:=by intro he;subst p;norm_num at hpprime
    omega
  have h4:(4:ZMod p)≠0:=by
    intro he
    have hdvd:p∣4:=(ZMod.natCast_eq_zero_iff 4 p).mp he
    exact (not_le_of_gt (by simpa [ZMod.card] using hq:4 < p)) (Nat.le_of_dvd (by decide) hdvd)
  obtain ⟨S,hSA,hScard,hSrich⟩:=protected_majority_projection_discriminant_trim F hF d hd hq h4 han A m hAz
    (fun x hx=>(hgood x hx).1)
  have hSz:∀ x∈S,eval x F=0:=fun x hx=>hAz x (hSA hx)
  obtain ⟨B,hBS,hclosed,hBcard,hBtw⟩:=hC p hp F hF hA hI han S hSz
  have hBA:B⊆A:=hBS.trans hSA
  have hBcap:TraceCap p B:=fun U hU hc=>hcap U (hU.trans hBA) hc
  have hBmajor:∀ x∈B,(thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
        (fun y=>projectionDiscriminant F d (projectionBase d y)) B m x).card < (p+1)/2 ∧
          m < (projectionRepertoire F d B (x 0) (projectionBase d x 2)).card:=by
    intro x hx
    have hh:=thin_slopes_preserved_by_row_closed F d S B hBS hclosed x hx
    obtain ⟨hrich,hfixed⟩:=hSrich x (hBS hx)
    refine ⟨?_,?_⟩
    · rw [hh]
      simpa [ZMod.card] using hrich
    · have hnot:(0:ZMod p)∉thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
        (fun y=>projectionDiscriminant F d (projectionBase d y)) B m x:=by rw [hh];exact hfixed
      have hg:m < (repertoire (fun j=>baseDirectionLabel d (slopeDirection j))
        (fun y=>projectionDiscriminant F d (projectionBase d y)) B (0:ZMod p)
        (baseDirectionLabel d (slopeDirection (0:ZMod p)) x)).card:=by
        simpa [thinDirections,not_le] using hnot
      rwa [slope_zero_repertoire] at hg
  refine ⟨B,hBA,hBcap,?_ ,?_ ,hBmajor,?_⟩
  · rw [ZMod.card] at hScard
    calc
      A.card ≤ S.card+24*m*p^2:=hScard
      _ ≤ B.card+C*p^2+24*m*p^2:=Nat.add_le_add_right hBcard _
      _=B.card+(24*m+C)*p^2:=by ring
  · intro x hx;exact ⟨hgood x (hBA hx),hBtw x hx⟩
  · intro x hx
    simpa [ZMod.card] using projected_row_density F d hd.1 hd.2.1 B m x hx
      (by simpa [ZMod.card] using (hBmajor x hx).1)

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def projectionCoefficientTop (F:MvPolynomial (Fin 4) K) (d r:Fin 4→K):K:=
  eval r (part (directionalDerivative F d) 2)

private def BinaryProjectionLinear (F:MvPolynomial (Fin 4) K) (d:Fin 4→K):Prop:=
  ∀ r:Fin 4→K,r 0=0 → r 3=0 → projectionCoefficientTop F d r=0

theorem projection_coefficient_top_identity (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d b r:Fin 4→K):
    (line (directionalDerivative F d) b r).coeff 2=projectionCoefficientTop F d r:=by
  exact line_coeff_general _ _ _ 2 (directionalDerivative_degree F hF d)

theorem projection_top_zero_discriminant_cubic (F:MvPolynomial (Fin 4) K)
    (hF:F.totalDegree ≤ 3) (d b r:Fin 4→K) (lam:K)
    (hlead:eval r (part F 3)≠0)
    (h4:(4:K)≠0) (hδ:projectionLeading F d (b 0)≠0)
    (hlin:projectionCoefficientTop F d r=0):
    (projectedDiscriminantLine F d b r lam).natDegree=3 ∧
      (projectedDiscriminantLine F d b r lam).coeff 3=
        -(4*projectionLeading F d (b 0))*eval r (part F 3):=by
  classical
  let P:=line F b r
  let Q:=line (directionalDerivative F d) b r
  let a:=4*projectionLeading F d (b 0)
  have ha:a≠0:=mul_ne_zero h4 hδ
  have hPdeg:P.natDegree ≤ 3:=line_degree_general F _ _ 3 hF
  have hP3:P.coeff 3=eval r (part F 3):=line_coeff_general F b r 3 hF
  have hQdeg:Q.natDegree ≤ 2:=line_degree_general _ _ _ 2 (directionalDerivative_degree F hF d)
  have hQ2:Q.coeff 2=0:=(projection_coefficient_top_identity F hF d b r).trans hlin
  have hd1:Q.natDegree ≤ 1:=by
    by_contra! he
    have heq:Q.natDegree=2:=by omega
    have hn:Q≠0:=by intro hz;simp [hz] at he
    exact (Polynomial.leadingCoeff_ne_zero.mpr hn) (by rw [←Polynomial.coeff_natDegree,heq,hQ2])
  have hsq:(Q^2).natDegree ≤ 2:=Polynomial.natDegree_pow_le_of_le 2 hd1
  have hCP:(Polynomial.C a*P).natDegree ≤ 3:=(Polynomial.natDegree_C_mul_le ..).trans hPdeg
  have hClam:(Polynomial.C lam).natDegree ≤ 3:=by simp
  let D:=projectedDiscriminantLine F d b r lam
  have hD:D=Q^2-Polynomial.C a*P-Polynomial.C lam:=rfl
  have hDdeg:D.natDegree ≤ 3:=by
    rw [hD]
    exact Polynomial.natDegree_sub_le_of_le
      (Polynomial.natDegree_sub_le_of_le (hsq.trans (by decide:2 ≤ 3)) hCP) hClam
  have hD3:D.coeff 3= -a*eval r (part F 3):=by
    rw [hD]
    simp only [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C,
      show (3:ℕ)≠0 by decide,if_false,Polynomial.coeff_eq_zero_of_natDegree_lt (hsq.trans_lt (by decide:2 < 3)),hP3,sub_zero,zero_sub,neg_mul]
  have hD3n:D.coeff 3≠0:=by rw [hD3];exact mul_ne_zero (neg_ne_zero.mpr ha) hlead
  exact ⟨le_antisymm hDdeg (Polynomial.le_natDegree_of_ne_zero hD3n),hD3⟩

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N8 CR68N3
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def discriminantPlaneNum (c s:K):Fin 4→MvPolynomial (Fin 4) K:=
  ![C c,X 1,X 0+C s*X 1,0]

private def discriminantPlaneBase (c s:K) (x:Fin 4→K):Fin 4→K:=
  ![c,x 1,x 0+s*x 1,0]

private noncomputable def discriminantPlane (F:MvPolynomial (Fin 4) K) (d:Fin 4→K) (c s:K):
    MvPolynomial (Fin 4) K:=
  (projectiveClear (directionalDerivative F d) (discriminantPlaneNum c s) 1)^2-
    C (4*projectionLeading F d c)*projectiveClear F (discriminantPlaneNum c s) 1

lemma discriminantPlaneNum_degree (c s:K) (i:Fin 4):
    (discriminantPlaneNum c s i).totalDegree ≤ 1:=by
  fin_cases i <;> simp [discriminantPlaneNum]
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · exact (totalDegree_mul _ _).trans (by simp)

lemma discriminantPlane_degree (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (c s:K):(discriminantPlane F d c s).totalDegree ≤ 6:=by
  unfold discriminantPlane
  rw [sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_pow _ _).trans (by
      have h:=projectiveClear_degree (directionalDerivative F d) ((directionalDerivative_degree F hF d).trans (by decide))
        (discriminantPlaneNum c s) 1 (discriminantPlaneNum_degree c s) (by simp)
      omega)
  · rw [totalDegree_neg]
    apply (totalDegree_mul _ _).trans
    have hdeg:=projectiveClear_degree F hF (discriminantPlaneNum c s) 1
      (discriminantPlaneNum_degree c s) (by simp)
    have hc:(C (4*projectionLeading F d c):MvPolynomial (Fin 4) K).totalDegree=0:=totalDegree_C _
    omega

lemma planeClear_eval (G:MvPolynomial (Fin 4) K) (hG:G.totalDegree ≤ 3) (c s:K) (x:Fin 4→K):
    eval x (projectiveClear G (discriminantPlaneNum c s) 1)=eval (discriminantPlaneBase c s x) G:=by
  rw [projectiveClear_eval G hG _ _ _ (by simp)]
  simp only [map_one,one_pow,one_mul]
  congr 2
  funext j
  fin_cases j <;> simp [projectiveInverse,discriminantPlaneNum,discriminantPlaneBase]

lemma discriminantPlane_eval (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (c s:K) (x:Fin 4→K):
    eval x (discriminantPlane F d c s)=projectionDiscriminant F d (discriminantPlaneBase c s x):=by
  unfold discriminantPlane projectionDiscriminant
  simp only [map_sub,map_mul,map_pow,eval_C]
  rw [planeClear_eval _ ((directionalDerivative_degree F hF d).trans (by decide)) c s x,
    planeClear_eval F hF c s x]
  rfl

lemma projection_quadratic_on_trace (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (hd:BaseSingular F d) (b:Fin 4→K) (t:K)
    (hq:4 < Fintype.card K):
    eval (b+t•d) F=projectionLeading F d (b 0)*t^2+
      eval b (directionalDerivative F d)*t+eval b F:=by
  obtain ⟨hdeg,hcoef⟩:=singular_projection_line_degree F hF d hd b hq
  have hc0:(line F b d).coeff 0=eval b F:=by rw [Polynomial.coeff_zero_eq_eval_zero,eval_line,zero_smul,add_zero]
  have hc3:(line F b d).coeff 3=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by decide))
  have hh:=CR68N13.eval_cubic (line F b d) (hdeg.trans (by decide:2 ≤ 3)) t
  rw [eval_line,hcoef,hc0,hc3,←directionalDerivative_eval F d b] at hh
  simpa [add_comm,add_left_comm,add_assoc] using hh

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N8 CR68N3
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma line_taylor_eq (G:MvPolynomial (Fin 4) K) (n:ℕ) (hG:G.totalDegree ≤ n)
    (b r:Fin 4→K) (t:K) (hq:n < Fintype.card K):
    Polynomial.taylor t (line G b r)=line G (b+t•r) r:=by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
  · intro s
    simp only [id_eq,Polynomial.taylor_apply,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,
      Polynomial.eval_C,eval_line]
    congr 2
    rw [add_smul]
    abel
  · rw [Polynomial.natDegree_taylor]
    exact max_lt ((line_degree_general G b r n hG).trans_lt hq)
      ((line_degree_general G (b+t•r) r n hG).trans_lt hq)

lemma line_derivative_at (G:MvPolynomial (Fin 4) K) (n:ℕ) (hG:G.totalDegree ≤ n)
    (b r:Fin 4→K) (t:K) (hq:n < Fintype.card K):
    (line G b r).derivative.eval t=(line G (b+t•r) r).coeff 1:=by
  rw [←Polynomial.taylor_coeff_one,line_taylor_eq G n hG b r t hq]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N8 CR68N3
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def planeDirection (s:K) (j:Fin 4):Fin 4→K:=
  if j=0 then ![0,0,1,0] else if j=1 then ![0,1,s,0] else 0

lemma planeDirection_zero (s:K) (j:Fin 4):(planeDirection s j) 0=0:=by fin_cases j <;> simp [planeDirection]

lemma planeBase_shift (c s:K) (x:Fin 4→K) (j:Fin 4) (t:K):
    discriminantPlaneBase c s (x+t•Pi.single j 1)=discriminantPlaneBase c s x+t•planeDirection s j:=by
  funext k
  fin_cases j <;> fin_cases k <;> simp [discriminantPlaneBase,planeDirection,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply] <;> ring

lemma projectedDiscriminantLine_degree_le_four (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d b r:Fin 4→K) (lam:K):
    (projectedDiscriminantLine F d b r lam).natDegree ≤ 4:=by
  unfold projectedDiscriminantLine
  have hQ:(line (directionalDerivative F d) b r).natDegree ≤ 2:=
    line_degree_general _ _ _ _ (directionalDerivative_degree F hF d)
  have hP:(line F b r).natDegree ≤ 3:=line_degree_general F _ _ _ hF
  have hC:(Polynomial.C lam).natDegree ≤ 4:=by simp
  have hQs:((line (directionalDerivative F d) b r)^2).natDegree ≤ 4:=Polynomial.natDegree_pow_le_of_le 2 hQ
  exact Polynomial.natDegree_sub_le_of_le
    (Polynomial.natDegree_sub_le_of_le hQs
      ((Polynomial.natDegree_C_mul_le ..).trans (hP.trans (by decide:3 ≤ 4)))) hC

lemma plane_line_discriminant_eq (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (c s:K) (x:Fin 4→K) (j:Fin 4) (hq:6 < Fintype.card K):
    line (discriminantPlane F d c s) x (Pi.single j 1)=
      projectedDiscriminantLine F d (discriminantPlaneBase c s x) (planeDirection s j) 0:=by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
  · intro t
    simp only [id_eq,eval_line,discriminantPlane_eval F hF,planeBase_shift,
      projectedDiscriminantLine_eval F d _ _ _ _ (planeDirection_zero s j),sub_zero]
  · exact max_lt ((line_degree_general _ _ _ _ (discriminantPlane_degree F hF d c s)).trans_lt hq)
      ((projectedDiscriminantLine_degree_le_four F hF d _ _ _).trans_lt (by omega))

lemma plane_partial_discriminant_coeff (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (c s:K) (x:Fin 4→K) (j:Fin 4) (hq:6 < Fintype.card K):
    eval x (pderiv j (discriminantPlane F d c s))=
      (projectedDiscriminantLine F d (discriminantPlaneBase c s x) (planeDirection s j) 0).coeff 1:=by
  rw [←plane_line_discriminant_eq F hF d c s x j hq,line_coeff_one_deriv]
  simp [Pi.single_apply]

lemma plane_unused_partials_zero (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (c s:K) (x:Fin 4→K) (j:Fin 4) (hj0:j≠0) (hj1:j≠1) (hq:6 < Fintype.card K):
    eval x (pderiv j (discriminantPlane F d c s))=0:=by
  rw [plane_partial_discriminant_coeff F hF d c s x j hq]
  have he:planeDirection s j=0:=by simp [planeDirection,hj0,hj1]
  rw [he]
  let b:=discriminantPlaneBase c s x
  have hp:projectedDiscriminantLine F d b 0 0=Polynomial.C (projectionDiscriminant F d b):=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
    · intro t
      simp [projectedDiscriminantLine_eval F d b 0 t 0 (by simp)]
    · exact max_lt ((projectedDiscriminantLine_degree_le_four F hF d b 0 0).trans_lt (by omega)) (by simp;omega)
  rw [hp]
  simp

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N8 CR68N3
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12
open CR68N0 (line eval_line)
variable {K E:Type*} [Field K] [Field E] [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]

lemma map_projectionLeading (i:K→+*E) (F:MvPolynomial (Fin 4) K) (d:Fin 4→K) (c:K):
    projectionLeading (map i F) (i∘d) (i c)=i (projectionLeading F d c):=by
  unfold projectionLeading
  rw [part_map,part_map,pderiv_map,map_add,map_mul,MvPolynomial.map_eval,MvPolynomial.map_eval]

lemma map_directionalDerivative (i:K→+*E) (F:MvPolynomial (Fin 4) K) (d:Fin 4→K):
    map i (directionalDerivative F d)=directionalDerivative (map i F) (i∘d):=by
  simp [directionalDerivative,pderiv_map,Function.comp_def]

lemma map_affine_line (i:K→+*E) (F:MvPolynomial (Fin 4) K) (b r:Fin 4→K):
    (line F b r).map i=line (map i F) (i∘b) (i∘r):=by
  unfold line
  simp only [MvPolynomial.eval₂_map]
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f j hf =>
    simp only [eval₂_mul,eval₂_X,hf,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Function.comp_def]

lemma map_projectedDiscriminantLine (i:K→+*E) (F:MvPolynomial (Fin 4) K) (d b r:Fin 4→K) (lam:K):
    (projectedDiscriminantLine F d b r lam).map i=
      projectedDiscriminantLine (map i F) (i∘d) (i∘b) (i∘r) (i lam):=by
  unfold projectedDiscriminantLine
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,map_affine_line,
    map_directionalDerivative,map_mul,map_ofNat,Polynomial.map_ofNat,Function.comp_def]
  rw [←map_projectionLeading i F d (b 0)]
  rfl

end CR68N14
end

section

open Polynomial
namespace CR68N10
variable (p:ℕ) [Fact p.Prime]

private noncomputable def canonicalMap (n:ℕ):ZMod p→+*GaloisField p n:=algebraMap _ _

end CR68N10
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N8 CR68N3 CR68N10
open CR68N0 (line eval_line)
variable {K E:Type*} [Field K] [Field E] [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K E:Type*} [Field K] [Field E] [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N10

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8 CR68N10
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N9
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def CubicProjectionBranch (F:MvPolynomial (Fin 4) K) (d:Fin 4 → K)
    (A:Finset (Fin 4 → K)):Prop:=
  BinaryProjectionLinear F d ∧
  ∀ x∈A,∀ (b r:Fin 4 → K),b 0=x 0 → r 0=0 → r 3=0 → r≠0 → ∀ lam:K,
    (projectedDiscriminantLine F d b r lam).natDegree=3 ∧
      (projectedDiscriminantLine F d b r lam).coeff 3=
        -(4*projectionLeading F d (b 0))*eval r (part F 3)

theorem cubic_projection_branch_of_linear (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4 → K) (hd:BaseSingular F d) (h4:(4:K)≠0)
    (han:∀ w:Fin 4 → K,w 0=0 → w 3=0 → w≠0 → eval w (part F 3)≠0)
    (A:Finset (Fin 4 → K)) (hs:∀ x∈A,¬SingularTrace F (x 0))
    (h:BinaryProjectionLinear F d):CubicProjectionBranch F d A:=by
  refine ⟨h,?_⟩
  intro x hx b r hb hr0 hr3 hrn lam
  have hδ:projectionLeading F d (b 0)≠0:=
    projection_leading_nonzero F d hd (b 0) (by rw [hb];exact hs x hx)
  exact projection_top_zero_discriminant_cubic F hF d b r lam
    (han r hr0 hr3 hrn) h4 hδ (h r hr0 hr3)

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12 CR68N8 CR68N3 CR68N7
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12 CR68N8 CR68N3 CR68N7

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def levelSwap:Fin 4≃Fin 4:=Equiv.swap 0 2

private noncomputable def levelGraph (F:MvPolynomial (Fin 4) K) (d:Fin 4→K) (c:K):
    MvPolynomial (Fin 4) K:=
  rename levelSwap (discriminantPlane F d c 0)-X 0

lemma levelGraph_degree (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (d:Fin 4→K) (c:K):
    (levelGraph F d c).totalDegree ≤ 6:=by
  unfold levelGraph
  rw [sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_rename_le _ _).trans (discriminantPlane_degree F hF d c 0)
  · simp [totalDegree_neg]

private def ProjectionLevelSingular (F:MvPolynomial (Fin 4) K) (d:Fin 4→K) (c lam:K):Prop:=
  ∃ u t:K,
    let x:Fin 4→K:=![u,t,0,0]
    eval x (discriminantPlane F d c 0)=lam ∧
    eval x (pderiv 0 (discriminantPlane F d c 0))=0 ∧
    eval x (pderiv 1 (discriminantPlane F d c 0))=0

theorem projection_level_singular_critical (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (c lam:K) (hq:6 < Fintype.card K)
    (hs:ProjectionLevelSingular F d c lam):
    lam∈criticalTraceSet (levelGraph F d c):=by
  classical
  obtain ⟨u,t,hz,hder0,hder1⟩:=hs
  let x:Fin 4→K:=![u,t,0,0]
  let y:Fin 4→K:=![lam,t,u,0]
  let G:=discriminantPlane F d c 0

  let x':Fin 4→K:=![u,t,lam,0]
  have hxe:y∘levelSwap=x':=by
    funext j;fin_cases j <;> simp [x',y,levelSwap,Function.comp_def,Equiv.swap_apply_def]
  have hbase:discriminantPlaneBase c 0 x'=discriminantPlaneBase c 0 x:=by
    funext j;fin_cases j <;> simp [discriminantPlaneBase,x,x']
  have hZ:eval x' G=lam:=by
    rw [discriminantPlane_eval F hF,hbase,←discriminantPlane_eval F hF]
    exact hz
  have hD(j:Fin 4):eval x' (pderiv j G)=eval x (pderiv j G):=by
    rw [plane_partial_discriminant_coeff F hF d c 0 x' j hq,
      plane_partial_discriminant_coeff F hF d c 0 x j hq,hbase]
  have hD2:eval x' (pderiv 2 G)=0:=plane_unused_partials_zero F hF d c 0 x' 2 (by decide) (by decide) hq
  have hD3:eval x' (pderiv 3 G)=0:=plane_unused_partials_zero F hF d c 0 x' 3 (by decide) (by decide) hq
  refine ⟨y,by simp [y],?_ ,?_ ,?_⟩
  · simp [levelGraph,eval_rename,hxe,hZ,G,y]
  · have he:levelSwap 2=0:=by simp [levelSwap,Equiv.swap_apply_def]
    have hh:=pderiv_rename levelSwap.injective (2:Fin 4) G
    rw [he] at hh
    change eval y (pderiv 0 (rename levelSwap G-X 0))≠0
    rw [map_sub,hh,eval_sub,eval_rename,hxe,hD2,pderiv_X_self]
    simp
  · intro j hj
    have hh(k:Fin 4):pderiv (levelSwap k) (rename levelSwap G)=rename levelSwap (pderiv k G):=
      pderiv_rename levelSwap.injective k G
    change eval y (pderiv j (rename levelSwap G-X 0))=0
    fin_cases j
    · contradiction
    · have he:levelSwap 1=1:=by simp [levelSwap,Equiv.swap_apply_def]
      have h:=hh 1
      rw [he] at h
      change eval y (pderiv (1:Fin 4) (rename levelSwap G-X 0))=0
      rw [map_sub,h,eval_sub,eval_rename,hxe,hD]
      simpa [pderiv_X_of_ne (by decide : (1:Fin 4)≠0)] using hder1
    · have he:levelSwap 0=2:=by simp [levelSwap,Equiv.swap_apply_def]
      have h:=hh 0
      rw [he] at h
      change eval y (pderiv (2:Fin 4) (rename levelSwap G-X 0))=0
      rw [map_sub,h,eval_sub,eval_rename,hxe,hD]
      simpa [pderiv_X_of_ne (by decide : (2:Fin 4)≠0)] using hder0
    · have he:levelSwap 3=3:=by simp [levelSwap,Equiv.swap_apply_def]
      have h:=hh 3
      rw [he] at h
      change eval y (pderiv (3:Fin 4) (rename levelSwap G-X 0))=0
      rw [map_sub,h,eval_sub,eval_rename,hxe,hD3]
      simp [pderiv_X_of_ne (by decide : (3:Fin 4)≠0)]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8 CR68N10
variable {K E:Type*} [Field K] [Field E] [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]

private noncomputable def mappedCriticalLevels (p:ℕ) [Fact p.Prime] (E:Type)
    [Field E] [Fintype E] [DecidableEq E] (i:ZMod p→+*E)
    (F:MvPolynomial (Fin 4) (ZMod p)) (d:Fin 4→ZMod p) (c:ZMod p):Finset (ZMod p):=by
  classical exact univ.filter fun lam=>ProjectionLevelSingular (map i F) (i∘d) (i c) (i lam)

theorem uniform_mapped_critical_levels :
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime] (E:Type) [Field E] [Fintype E] [DecidableEq E] [CharP E p],
      Fintype.card E ≤ p^2→6 < Fintype.card E→
      ∀ (i:ZMod p→+*E) (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
      ∀ d:Fin 4→ZMod p,∀ c:ZMod p,(mappedCriticalLevels p E i F d c).card ≤ C:=by
  classical
  obtain ⟨C,hC⟩:=uniform_extension_critical_value_bound 6 2
  refine ⟨C,?_⟩
  intro p _ E _ _ _ _ hq hq6 i F hF d c
  let B:=mappedCriticalLevels p E i F d c
  have hdeg:(map i F).totalDegree ≤ 3:=by
    simpa [MvPolynomial.totalDegree,MvPolynomial.support_map_of_injective F i.injective] using hF
  have hsub:B.image i⊆criticalTraceFinset (levelGraph (map i F) (i∘d) (i c)):=by
    intro lam hlam
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hlam
    exact (mem_criticalTraceFinset _ _).mpr (projection_level_singular_critical _ hdeg _ _ _ hq6 (mem_filter.mp ha).2)
  change B.card ≤ C
  rw [←card_image_of_injective B i.injective]
  exact (card_le_card hsub).trans (hC p E (Fact.out:Nat.Prime p) hq _
    (levelGraph_degree (map i F) hdeg _ _))

private noncomputable def badLevelLabels (p:ℕ) [Fact p.Prime]
    (F:MvPolynomial (Fin 4) (ZMod p)) (d:Fin 4→ZMod p) (c:ZMod p):Finset (ZMod p):=by
  classical
  letI : Fintype (GaloisField p 1):=Fintype.ofFinite _
  letI : Fintype (GaloisField p 2):=Fintype.ofFinite _
  exact mappedCriticalLevels p (GaloisField p 1) (canonicalMap p 1) F d c∪
    mappedCriticalLevels p (GaloisField p 2) (canonicalMap p 2) F d c

theorem uniform_bad_level_labels :
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime],6 < p→
      ∀ (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
      ∀ d:Fin 4→ZMod p,∀ c:ZMod p,(badLevelLabels p F d c).card ≤ C:=by
  classical
  obtain ⟨C,hC⟩:=uniform_mapped_critical_levels
  refine ⟨2*C,?_⟩
  intro p _ hp F hF d c
  have hBound(n:ℕ)(hn:n=1∨n=2):
      letI : Fintype (GaloisField p n):=Fintype.ofFinite _
      (mappedCriticalLevels p (GaloisField p n) (canonicalMap p n) F d c).card ≤ C:=by
    letI : Fintype (GaloisField p n):=Fintype.ofFinite _
    have hcn:Fintype.card (GaloisField p n)=p^n:=by
      rw [←Nat.card_eq_fintype_card,GaloisField.card p n (by omega)]
    have hcle:Fintype.card (GaloisField p n) ≤ p^2:=by
      rw [hcn];rcases hn with rfl|rfl <;> norm_num <;> nlinarith
    have hcgt:6 < Fintype.card (GaloisField p n):=by
      rw [hcn];rcases hn with rfl|rfl <;> norm_num <;> nlinarith
    exact hC p _ hcle hcgt _ F hF d c
  unfold badLevelLabels
  exact (card_union_le _ _).trans (by
    have h1:=hBound 1 (Or.inl rfl)
    have h2:=hBound 2 (Or.inr rfl)
    omega)

theorem uniform_critical_level_trim :
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime],6 < p→
      ∀ (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
        (∀ w:Fin 4→ZMod p,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)→
      ∀ d:Fin 4→ZMod p,BaseSingular F d→
      ∀ A:Finset (Fin 4→ZMod p),(∀ x∈A,eval x F=0)→(∀ x∈A,¬SingularTrace F (x 0))→
      ∃ B⊆A,A.card ≤ B.card+C*p^2 ∧
        ∀ x∈B,projectionDiscriminant F d (projectionBase d x)∉badLevelLabels p F d (x 0):=by
  classical
  obtain ⟨C,hC⟩:=uniform_bad_level_labels
  refine ⟨8*C,?_⟩
  intro p _ hp F hF han d hd A hz hs
  have hq:4 < Fintype.card (ZMod p):=by rw [ZMod.card];omega
  have h4:(4:ZMod p)≠0:=by
    intro h
    have hdvd:p∣4:=(ZMod.natCast_eq_zero_iff 4 p).mp h
    exact (not_le_of_gt (by omega:4 < p)) (Nat.le_of_dvd (by decide:0 < 4) hdvd)
  let B:=A.filter fun x=>projectionDiscriminant F d (projectionBase d x)∉badLevelLabels p F d (x 0)
  let R:=A.filter fun x=>projectionDiscriminant F d (projectionBase d x)∈badLevelLabels p F d (x 0)
  have hRA:R⊆A:=filter_subset _ _
  have hlead:eval (![0,1,0,0]:Fin 4→ZMod p) (part F 3)≠0:=
    han _ (by simp) (by simp) (by intro h;have hh:=congrFun h 1;simp at hh)
  have hr:=projection_discriminant_repertoire_bound F hF d hd hq h4 hlead R
    (badLevelLabels p F d) C (hC p hp F hF d)
    (fun x hx=>(mem_filter.mp hx).2) (fun x hx=>hz x (hRA hx)) (fun x hx=>hs x (hRA hx))
  have he:A.card=B.card+R.card:=by
    simpa [B,R,add_comm] using (card_filter_add_card_filter_not
      (s:=A) (p:=fun x=>projectionDiscriminant F d (projectionBase d x)∈badLevelLabels p F d (x 0))).symm
  refine ⟨B,filter_subset _ _,?_ ,fun x hx=>(mem_filter.mp hx).2⟩
  rw [he]
  simpa [ZMod.card] using Nat.add_le_add_left hr B.card

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma projected_plane_gradient_coeff (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d b r:Fin 4→K) (hb:b 3=0) (hr0:r 0=0) (hr3:r 3=0) (hq:6 < Fintype.card K):
    let x:Fin 4→K:=![b 2,b 1,0,0]
    let G:=discriminantPlane F d (b 0) 0
    (projectedDiscriminantLine F d b r 0).coeff 1=
      r 2*eval x (pderiv 0 G)+r 1*eval x (pderiv 1 G):=by
  classical
  intro x G
  let v:Fin 4→K:=![r 2,r 1,0,0]
  have he:line G x v=projectedDiscriminantLine F d b r 0:=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
    · intro t
      simp only [id_eq,eval_line,discriminantPlane_eval F hF,projectedDiscriminantLine_eval F d b r t 0 hr0,sub_zero]
      have he:discriminantPlaneBase (b 0) 0 (x+t•v)=b+t•r:=by
        funext j;fin_cases j <;> simp [discriminantPlaneBase,x,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hb,hr0,hr3]
      rw [show G=discriminantPlane F d (b 0) 0 from rfl,discriminantPlane_eval F hF,he]
    · exact max_lt ((line_degree_general _ _ _ _ (discriminantPlane_degree F hF d (b 0) 0)).trans_lt hq)
        ((projectedDiscriminantLine_degree_le_four F hF d b r 0).trans_lt (by omega))
  rw [←he,line_coeff_one_deriv]
  simp [Fin.sum_univ_succ,v]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K E:Type*} [Field K] [Field E] [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8 CR68N10
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12 CR68N3 CR68N8 CR68N7

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12 CR68N8 CR68N3 CR68N7
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma projection_top_directional_homogeneous (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K):
    part (directionalDerivative F d) 2=directionalDerivative (part F 3) d:=by
  classical
  unfold directionalDerivative part
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  rw [homogeneousComponent_C_mul]
  congr 1
  conv_lhs => rw [sum_parts_three F hF]
  simp only [map_add]
  change homogeneousComponent 2 (pderiv j (part F 0))+homogeneousComponent 2 (pderiv j (part F 1))+
    homogeneousComponent 2 (pderiv j (part F 2))+homogeneousComponent 2 (pderiv j (part F 3))=
      pderiv j (part F 3)
  rw [homogeneousComponent_eq_zero 2 _ (((part_homogeneous F 0).pderiv (i:=j)).totalDegree_le.trans_lt (by decide)),
    homogeneousComponent_eq_zero 2 _ (((part_homogeneous F 1).pderiv (i:=j)).totalDegree_le.trans_lt (by decide)),
    homogeneousComponent_eq_zero 2 _ (((part_homogeneous F 2).pderiv (i:=j)).totalDegree_le.trans_lt (by decide))]
  have hh: (pderiv j (part F 3)).IsHomogeneous 2 := (part_homogeneous F 3).pderiv
  rw [homogeneousComponent_eq_self hh]
  simp

theorem singular_infinity_linear_height (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d b:Fin 4→K) (hd:BaseSingular F d) (hb:b 0=0) (hq:4 < Fintype.card K)
    (z:K):eval (b+z•d) (part F 3)=eval b (part F 3)+z*projectionCoefficientTop F d b:=by
  classical
  let G:=part F 3
  let P:=line G b d
  have hG:G.totalDegree ≤ 3:=(part_homogeneous F 3).totalDegree_le
  have hdeg:P.natDegree ≤ 3:=line_degree_general G b d 3 hG
  have h3:P.coeff 3=0:=by
    change (line (part F 3) b d).coeff 3=0
    rw [line_part_top]
    exact hd.2.2.1
  have h2:P.coeff 2=0:=by
    change (line G b d).coeff 2=0
    rw [affine_line_coeff_two G hG b d hq]
    have hG2:part G 2=0:=by
      change homogeneousComponent 2 (part F 3)=0
      rw [homogeneousComponent_of_mem (part_homogeneous F 3)]
      simp
    have hG3:part G 3=G:=homogeneousComponent_eq_self (part_homogeneous F 3)
    rw [hG2,hG3,map_zero]
    rw [hd.2.2.2 b hb]
    simp
  have hp:P=Polynomial.C (P.coeff 0)+Polynomial.C (P.coeff 1)*Polynomial.X:=by
    ext n
    by_cases hn:n ≤ 3
    · interval_cases n <;> simp [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X,h2,h3]
    · have hh:3 < n:=by omega
      have hn0:n≠0:=by omega
      have hn1:n≠1:=by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hh),Polynomial.coeff_C,
        Polynomial.coeff_C_mul,Polynomial.coeff_X,hn0,hn1,Ne.symm hn0,Ne.symm hn1]
  have h0:P.coeff 0=eval b G:=by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [P,eval_line]
  have h1:P.coeff 1=projectionCoefficientTop F d b:=by
    rw [projectionCoefficientTop,projection_top_directional_homogeneous F hF d,directionalDerivative_eval]
  rw [←show P.eval z=eval (b+z•d) G from eval_line _ _ _ _,hp]
  simp [h0,h1]
  ring

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def secantSigned (F:MvPolynomial (Fin 4) K) (d x:Fin 4→K):K:=
  2*projectionLeading F d (x 0)*x 3+eval (projectionBase d x) (directionalDerivative F d)

theorem secant_signed_quadratic (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr0:r 0=0) (hr3:r 3=0)
    (ν t:K):
    let b:=projectionBase d z
    let Q:=line (directionalDerivative F d) b r
    secantSigned F d (z+t•(r+ν•d))=secantSigned F d z+
      (2*projectionLeading F d (z 0)*ν+Q.coeff 1)*t+Q.coeff 2*t^2:=by
  classical
  intro b Q
  let x:=z+t•(r+ν•d)
  have hx0:x 0=z 0:=by simp [x,hr0,hd.1,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hx3:x 3=z 3+t*ν:=by simp [x,hr3,hd.2.1,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hxbase:projectionBase d x=b+t•r:=by
    funext j
    simp [projectionBase,b,x,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hr3,hd.2.1]
    ring
  have hdeg:Q.natDegree ≤ 2:=line_degree_general _ _ _ 2 (directionalDerivative_degree F hF d)
  have h3:Q.coeff 3=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by decide))
  have hh:=CR68N13.eval_cubic Q (hdeg.trans (by decide:2 ≤ 3)) t
  have h0:Q.coeff 0=eval b (directionalDerivative F d):=by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [Q,eval_line]
  rw [h3,zero_mul,zero_add,h0,show Q.eval t=eval (b+t•r) (directionalDerivative F d) from eval_line _ _ _ _] at hh
  change secantSigned F d x=_
  unfold secantSigned
  rw [hx0,hx3,hxbase,hh]
  ring

theorem secant_carrier_cubic (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr0:r 0=0) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (ν t:K):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    eval (z+t•(r+ν•d)) F=
      (P.coeff 3+ν*Q.coeff 2)*t^3+
      (P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2)*t^2+
      (P.coeff 1+2*δ*z 3*ν+z 3*Q.coeff 1+ν*Q.coeff 0)*t+
      eval z F:=by
  classical
  intro b δ Q P
  have hb0:b 0=z 0:=by simp [b,projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hd.1]
  have ht0:(b+t•r) 0=z 0:=by simp [hb0,hr0,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hrep:z+t•(r+ν•d)=(b+t•r)+(z 3+t*ν)•d:=by
    funext j
    simp [b,projectionBase,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hdegQ:Q.natDegree ≤ 2:=line_degree_general _ _ _ 2 (directionalDerivative_degree F hF d)
  have hQ3:Q.coeff 3=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (hdegQ.trans_lt (by decide))
  have hQ:=CR68N13.eval_cubic Q (hdegQ.trans (by decide:2 ≤ 3)) t
  have hP:=CR68N13.eval_cubic P (line_degree_general F b r 3 hF) t
  rw [hQ3,zero_mul,zero_add,show Q.eval t=eval (b+t•r) (directionalDerivative F d) from eval_line _ _ _ _] at hQ
  rw [show P.eval t=eval (b+t•r) F from eval_line _ _ _ _] at hP
  have hQ0:Q.coeff 0=eval b (directionalDerivative F d):=by rw [Polynomial.coeff_zero_eq_eval_zero];simp [Q,eval_line]
  have hP0:P.coeff 0=eval b F:=by rw [Polynomial.coeff_zero_eq_eval_zero];simp [P,eval_line]
  have hz:eval z F=δ*(z 3)^2+Q.coeff 0*z 3+P.coeff 0:=by
    conv_lhs => rw [(projection_base_identity d z hd.2.1).2,projection_quadratic_on_trace F hF d hd b (z 3) hq]
    rw [hb0,hQ0,hP0]
  rw [hrep,projection_quadratic_on_trace F hF d hd (b+t•r) (z 3+t*ν) hq,ht0,hQ,hP,hz]
  ring

theorem equal_signed_secant_quadratic_relation (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr0:r 0=0) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (ν t u:K) (ht:t≠0) (hu:u≠0) (htu:t≠u)
    (hz:eval z F=0) (hFt:eval (z+t•(r+ν•d)) F=0) (hFu:eval (z+u•(r+ν•d)) F=0)
    (hW:secantSigned F d (z+t•(r+ν•d))=secantSigned F d (z+u•(r+ν•d))):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    δ*Q.coeff 2*ν^2+2*δ*P.coeff 3*ν+
      Q.coeff 1*P.coeff 3-Q.coeff 2*(P.coeff 2+z 3*Q.coeff 2)=0:=by
  classical
  intro b δ Q P
  let A:=P.coeff 3+ν*Q.coeff 2
  let B:=P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2
  let C:=P.coeff 1+2*δ*z 3*ν+z 3*Q.coeff 1+ν*Q.coeff 0
  let W:=2*δ*ν+Q.coeff 1
  rw [secant_carrier_cubic F hF d z r hd hr0 hr3 hq ν t,hz] at hFt
  rw [secant_carrier_cubic F hF d z r hd hr0 hr3 hq ν u,hz] at hFu
  have ht':t*(A*t^2+B*t+C)=0:=by
    change t*((P.coeff 3+ν*Q.coeff 2)*t^2+(P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2)*t+
      (P.coeff 1+2*δ*z 3*ν+z 3*Q.coeff 1+ν*Q.coeff 0))=0
    linear_combination hFt
  have hu':u*(A*u^2+B*u+C)=0:=by
    change u*((P.coeff 3+ν*Q.coeff 2)*u^2+(P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2)*u+
      (P.coeff 1+2*δ*z 3*ν+z 3*Q.coeff 1+ν*Q.coeff 0))=0
    linear_combination hFu
  have ht'':A*t^2+B*t+C=0:=(mul_eq_zero.mp ht').resolve_left ht
  have hu'':A*u^2+B*u+C=0:=(mul_eq_zero.mp hu').resolve_left hu
  have hAB:(t-u)*(A*(t+u)+B)=0:=by linear_combination ht''-hu''
  have hAB':A*(t+u)+B=0:=(mul_eq_zero.mp hAB).resolve_left (sub_ne_zero.mpr htu)
  rw [secant_signed_quadratic F hF d z r hd hr0 hr3 ν t,
    secant_signed_quadratic F hF d z r hd hr0 hr3 ν u] at hW
  have hWQ:(t-u)*(W+Q.coeff 2*(t+u))=0:=by
    change (t-u)*((2*δ*ν+Q.coeff 1)+Q.coeff 2*(t+u))=0
    linear_combination hW
  have hWQ':W+Q.coeff 2*(t+u)=0:=(mul_eq_zero.mp hWQ).resolve_left (sub_ne_zero.mpr htu)
  have hfin:W*A-Q.coeff 2*B=0:=by linear_combination A*hWQ'-Q.coeff 2*hAB'
  dsimp [W,A,B] at hfin
  linear_combination hfin

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_secant_vieta (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr0:r 0=0) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (ν t u:K) (ht:t≠0) (hu:u≠0) (htu:t≠u)
    (hz:eval z F=0) (hFt:eval (z+t•(r+ν•d)) F=0) (hFu:eval (z+u•(r+ν•d)) F=0):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let A:=P.coeff 3+ν*Q.coeff 2
    let B:=P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2
    let C:=P.coeff 1+2*δ*z 3*ν+z 3*Q.coeff 1+ν*Q.coeff 0
    B= -A*(t+u) ∧ C=A*t*u:=by
  classical
  intro b δ Q P A B C
  rw [secant_carrier_cubic F hF d z r hd hr0 hr3 hq ν t,hz] at hFt
  rw [secant_carrier_cubic F hF d z r hd hr0 hr3 hq ν u,hz] at hFu
  have ht':t*(A*t^2+B*t+C)=0:=by
    dsimp [A,B,C]
    linear_combination hFt
  have hu':u*(A*u^2+B*u+C)=0:=by
    dsimp [A,B,C]
    linear_combination hFu
  have ht'':A*t^2+B*t+C=0:=(mul_eq_zero.mp ht').resolve_left ht
  have hu'':A*u^2+B*u+C=0:=(mul_eq_zero.mp hu').resolve_left hu
  have hAB:(t-u)*(A*(t+u)+B)=0:=by linear_combination ht''-hu''
  have hAB':A*(t+u)+B=0:=(mul_eq_zero.mp hAB).resolve_left (sub_ne_zero.mpr htu)
  refine ⟨?_ ,?_⟩
  · linear_combination hAB'
  · linear_combination ht''-t*hAB'

theorem signed_secant_sum_relation (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr0:r 0=0) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (ν t u κ:K) (ht:t≠0) (hu:u≠0) (htu:t≠u)
    (hz:eval z F=0) (hFt:eval (z+t•(r+ν•d)) F=0) (hFu:eval (z+u•(r+ν•d)) F=0)
    (hW:secantSigned F d (z+t•(r+ν•d))+secantSigned F d (z+u•(r+ν•d))=κ):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let A:=P.coeff 3+ν*Q.coeff 2
    let B:=P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2
    let C:=P.coeff 1+2*δ*z 3*ν+z 3*Q.coeff 1+ν*Q.coeff 0
    let W:=2*δ*ν+Q.coeff 1
    (2*secantSigned F d z-κ)*A^2-W*B*A+Q.coeff 2*(B^2-2*C*A)=0:=by
  classical
  intro b δ Q P A B C W
  have ⟨hB,hC⟩:=cubic_secant_vieta F hF d z r hd hr0 hr3 hq ν t u ht hu htu hz hFt hFu
  change B= -A*(t+u) at hB
  change C=A*t*u at hC
  rw [secant_signed_quadratic F hF d z r hd hr0 hr3 ν t,
    secant_signed_quadratic F hF d z r hd hr0 hr3 ν u] at hW
  rw [hB,hC]
  change (2*secantSigned F d z-κ)*A^2-(2*δ*ν+Q.coeff 1)*(-A*(t+u))*A+
    Q.coeff 2*((-A*(t+u))^2-2*(A*t*u)*A)=0
  linear_combination A^2*hW

theorem signed_secant_difference_relation (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr0:r 0=0) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (ν t u κ:K) (ht:t≠0) (hu:u≠0) (htu:t≠u)
    (hz:eval z F=0) (hFt:eval (z+t•(r+ν•d)) F=0) (hFu:eval (z+u•(r+ν•d)) F=0)
    (hW:secantSigned F d (z+t•(r+ν•d))-secantSigned F d (z+u•(r+ν•d))=κ):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let A:=P.coeff 3+ν*Q.coeff 2
    let B:=P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2
    let C:=P.coeff 1+2*δ*z 3*ν+z 3*Q.coeff 1+ν*Q.coeff 0
    (δ*Q.coeff 2*ν^2+2*δ*P.coeff 3*ν+Q.coeff 1*P.coeff 3-Q.coeff 2*(P.coeff 2+z 3*Q.coeff 2))^2*
      (B^2-4*A*C)-κ^2*A^4=0:=by
  classical
  intro b δ Q P A B C
  have ⟨hB,hC⟩:=cubic_secant_vieta F hF d z r hd hr0 hr3 hq ν t u ht hu htu hz hFt hFu
  change B= -A*(t+u) at hB
  change C=A*t*u at hC
  rw [secant_signed_quadratic F hF d z r hd hr0 hr3 ν t,
    secant_signed_quadratic F hF d z r hd hr0 hr3 ν u] at hW
  let W:=2*δ*ν+Q.coeff 1
  have hk:κ=(t-u)*(W+Q.coeff 2*(t+u)):=by
    dsimp [W]
    linear_combination -hW
  have hR:δ*Q.coeff 2*ν^2+2*δ*P.coeff 3*ν+Q.coeff 1*P.coeff 3-Q.coeff 2*(P.coeff 2+z 3*Q.coeff 2)
      =W*A-Q.coeff 2*B:=by dsimp [W,A,B];ring
  rw [hR,hB,hC,hk]
  ring

end CR68N14
end

section

open Finset
namespace CR68N11
open Polynomial
variable {K:Type*} [Field K]

private noncomputable def affine (b a:K):Polynomial K:=C b*X+C a
private noncomputable def quadratic (c b a:K):Polynomial K:=C c*X^2+C b*X+C a

lemma affine_degree (b a:K):(affine b a).natDegree ≤ 1:=by
  unfold affine
  exact natDegree_add_le_of_le ((natDegree_C_mul_le b X).trans natDegree_X_le) (by rw [natDegree_C];omega)

lemma quadratic_degree (c b a:K):(quadratic c b a).natDegree ≤ 2:=by
  unfold quadratic
  exact natDegree_add_le_of_le
    (natDegree_add_le_of_le ((natDegree_C_mul_le c (X^2)).trans (natDegree_X_pow_le 2))
      ((natDegree_C_mul_le b X).trans (natDegree_X_le.trans (by decide:1 ≤ 2))))
    (by rw [natDegree_C];omega)

@[simp] lemma affine_coeff1 (b a:K):(affine b a).coeff 1=b:=by simp [affine]
@[simp] lemma quadratic_coeff2 (c b a:K):(quadratic c b a).coeff 2=c:=by
  simp [quadratic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
@[simp] lemma quadratic_coeff1 (c b a:K):(quadratic c b a).coeff 1=b:=by
  simp [quadratic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
@[simp] lemma quadratic_zero (b a:K):quadratic 0 b a=affine b a:=by simp [quadratic,affine]
@[simp] lemma affine_zero (a:K):affine 0 a=C a:=by simp [affine]

private noncomputable def A (p3 q2:K):Polynomial K:=affine q2 p3
private noncomputable def B (δ q1 p2 h q2:K):Polynomial K:=quadratic δ q1 (p2+h*q2)
private noncomputable def V (δ h q0 p1 q1:K):Polynomial K:=affine (2*δ*h+q0) (p1+h*q1)
private noncomputable def W (δ q1:K):Polynomial K:=affine (2*δ) q1

private noncomputable def equalDir (δ p3 q2 q1 p2 h:K):Polynomial K:=
  quadratic (δ*q2) (2*δ*p3) (q1*p3-q2*(p2+h*q2))

private noncomputable def sumDir (δ p3 q2 q1 p2 h q0 p1 w0 κ:K):Polynomial K:=
  C (2*w0-κ)*(A p3 q2)^2-W δ q1*B δ q1 p2 h q2*A p3 q2+
    C q2*((B δ q1 p2 h q2)^2-C 2*V δ h q0 p1 q1*A p3 q2)

private noncomputable def discDir (δ p3 q2 q1 p2 h q0 p1:K):Polynomial K:=
  (B δ q1 p2 h q2)^2-C 4*A p3 q2*V δ h q0 p1 q1

private noncomputable def differenceDir (δ p3 q2 q1 p2 h q0 p1 κ:K):Polynomial K:=
  (equalDir δ p3 q2 q1 p2 h)^2*discDir δ p3 q2 q1 p2 h q0 p1-C (κ^2)*(A p3 q2)^4

lemma equalDir_nonzero_degree (δ p3 q2 q1 p2 h:K) (hδ:δ≠0) (hp3:p3≠0) (h2:(2:K)≠0):
    equalDir δ p3 q2 q1 p2 h≠0 ∧ (equalDir δ p3 q2 q1 p2 h).natDegree ≤ 2:=by
  refine ⟨?_ ,quadratic_degree ..⟩
  by_cases hq2:q2=0
  · intro he
    have hh:=congrArg (fun P:Polynomial K=>P.coeff 1) he
    simp [equalDir,h2,hδ,hp3] at hh
  · intro he
    have hh:=congrArg (fun P:Polynomial K=>P.coeff 2) he
    simp [equalDir,hδ,hq2] at hh

lemma sumDir_degree (δ p3 q2 q1 p2 h q0 p1 w0 κ:K):
    (sumDir δ p3 q2 q1 p2 h q0 p1 w0 κ).natDegree ≤ 4:=by
  have hA:(A p3 q2).natDegree ≤ 1:=affine_degree ..
  have hB:(B δ q1 p2 h q2).natDegree ≤ 2:=quadratic_degree ..
  have hV:(V δ h q0 p1 q1).natDegree ≤ 1:=affine_degree ..
  have hW:(W δ q1).natDegree ≤ 1:=affine_degree ..
  have hAA:((A p3 q2)^2).natDegree ≤ 2:=natDegree_pow_le_of_le 2 hA
  have hBB:((B δ q1 p2 h q2)^2).natDegree ≤ 4:=natDegree_pow_le_of_le 2 hB
  have hWA:(W δ q1*B δ q1 p2 h q2*A p3 q2).natDegree ≤ 4:=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le hW hB) hA
  have hVA:(C 2*V δ h q0 p1 q1*A p3 q2).natDegree ≤ 2:=
    natDegree_mul_le_of_le ((natDegree_C_mul_le ..).trans hV) hA
  unfold sumDir
  exact natDegree_add_le_of_le
    (natDegree_sub_le_of_le ((natDegree_C_mul_le ..).trans (hAA.trans (by decide:2 ≤ 4))) hWA)
    ((natDegree_C_mul_le ..).trans (natDegree_sub_le_of_le hBB (hVA.trans (by decide:2 ≤ 4))))

lemma sumDir_coeff4 (δ p3 q2 q1 p2 h q0 p1 w0 κ:K):
    (sumDir δ p3 q2 q1 p2 h q0 p1 w0 κ).coeff 4= -δ^2*q2:=by
  have hA:(A p3 q2).natDegree ≤ 1:=affine_degree ..
  have hB:(B δ q1 p2 h q2).natDegree ≤ 2:=quadratic_degree ..
  have hV:(V δ h q0 p1 q1).natDegree ≤ 1:=affine_degree ..
  have hW:(W δ q1).natDegree ≤ 1:=affine_degree ..
  have hAA:((A p3 q2)^2).natDegree ≤ 2:=natDegree_pow_le_of_le 2 hA
  have hWB:(W δ q1*B δ q1 p2 h q2).natDegree ≤ 3:=natDegree_mul_le_of_le hW hB
  have hVA:(C 2*V δ h q0 p1 q1*A p3 q2).natDegree ≤ 2:=
    natDegree_mul_le_of_le ((natDegree_C_mul_le ..).trans hV) hA
  have hWA:(W δ q1*B δ q1 p2 h q2*A p3 q2).coeff 4=(2*δ)*δ*q2:=by
    rw [show (4:ℕ)=3+1 by decide,coeff_mul_add_eq_of_natDegree_le hWB hA,
      show (3:ℕ)=1+2 by decide,coeff_mul_add_eq_of_natDegree_le hW hB]
    simp [W,B,A]
  have hBB:((B δ q1 p2 h q2)^2).coeff 4=δ*δ:=by
    rw [pow_two,show (4:ℕ)=2+2 by decide,coeff_mul_add_eq_of_natDegree_le hB hB]
    simp [B]
  have hAA4:((A p3 q2)^2).coeff 4=0:=coeff_eq_zero_of_natDegree_lt (hAA.trans_lt (by decide:2 < 4))
  have hVA4:(C 2*V δ h q0 p1 q1*A p3 q2).coeff 4=0:=coeff_eq_zero_of_natDegree_lt (hVA.trans_lt (by decide:2 < 4))
  unfold sumDir
  rw [coeff_add,coeff_sub,coeff_C_mul,hAA4,hWA,coeff_C_mul,coeff_sub,hBB,hVA4]
  ring

lemma sumDir_coeff3_zero (δ p3 q1 p2 h q0 p1 w0 κ:K):
    (sumDir δ p3 0 q1 p2 h q0 p1 w0 κ).coeff 3= -(2*δ^2*p3):=by
  have hB:(B δ q1 p2 h 0).natDegree ≤ 2:=quadratic_degree ..
  have hW:(W δ q1).natDegree ≤ 1:=affine_degree ..
  have hWB:(W δ q1*B δ q1 p2 h 0).coeff 3=(2*δ)*δ:=by
    rw [show (3:ℕ)=1+2 by decide,coeff_mul_add_eq_of_natDegree_le hW hB]
    simp [W,B]
  have hAA:((A p3 0)^2).natDegree ≤ 2:=natDegree_pow_le_of_le 2 (affine_degree ..)
  have hconst:(C (2*w0-κ)*(A p3 0)^2).coeff 3=0:=
    coeff_eq_zero_of_natDegree_lt (((natDegree_C_mul_le ..).trans hAA).trans_lt (by decide:2 < 3))
  unfold sumDir
  rw [map_zero,zero_mul,add_zero,coeff_sub,hconst,show A p3 0=C p3 from affine_zero p3,coeff_mul_C,hWB]
  ring

theorem sumDir_nonzero_degree (δ p3 q2 q1 p2 h q0 p1 w0 κ:K)
    (hδ:δ≠0) (hp3:p3≠0) (h2:(2:K)≠0):
    sumDir δ p3 q2 q1 p2 h q0 p1 w0 κ≠0 ∧ (sumDir δ p3 q2 q1 p2 h q0 p1 w0 κ).natDegree ≤ 4:=by
  refine ⟨?_ ,sumDir_degree ..⟩
  by_cases hq2:q2=0
  · subst q2
    intro he
    have hh:=sumDir_coeff3_zero δ p3 q1 p2 h q0 p1 w0 κ
    rw [he,coeff_zero] at hh
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hδ)) hp3)) hh.symm
  · intro he
    have hh:=sumDir_coeff4 δ p3 q2 q1 p2 h q0 p1 w0 κ
    rw [he,coeff_zero] at hh
    exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hδ)) hq2) hh.symm

lemma discDir_degree_coeff (δ p3 q2 q1 p2 h q0 p1:K):
    (discDir δ p3 q2 q1 p2 h q0 p1).natDegree ≤ 4 ∧ (discDir δ p3 q2 q1 p2 h q0 p1).coeff 4=δ^2:=by
  have hA:(A p3 q2).natDegree ≤ 1:=affine_degree ..
  have hB:(B δ q1 p2 h q2).natDegree ≤ 2:=quadratic_degree ..
  have hV:(V δ h q0 p1 q1).natDegree ≤ 1:=affine_degree ..
  have hBB:((B δ q1 p2 h q2)^2).natDegree ≤ 4:=natDegree_pow_le_of_le 2 hB
  have hAV:(C 4*A p3 q2*V δ h q0 p1 q1).natDegree ≤ 2:=
    natDegree_mul_le_of_le ((natDegree_C_mul_le ..).trans hA) hV
  refine ⟨natDegree_sub_le_of_le hBB (hAV.trans (by decide:2 ≤ 4)),?_⟩
  unfold discDir
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hAV.trans_lt (by decide:2 < 4)),sub_zero,pow_two,
    show (4:ℕ)=2+2 by decide,coeff_mul_add_eq_of_natDegree_le hB hB]
  simp [B,pow_two]

theorem differenceDir_nonzero_degree (δ p3 q2 q1 p2 h q0 p1 κ:K)
    (hδ:δ≠0) (hp3:p3≠0) (h2:(2:K)≠0):
    differenceDir δ p3 q2 q1 p2 h q0 p1 κ≠0 ∧ (differenceDir δ p3 q2 q1 p2 h q0 p1 κ).natDegree ≤ 8:=by
  have hR:(equalDir δ p3 q2 q1 p2 h).natDegree ≤ 2:=quadratic_degree ..
  have hD:=discDir_degree_coeff δ p3 q2 q1 p2 h q0 p1
  have hA:(A p3 q2).natDegree ≤ 1:=affine_degree ..
  have hA4:(C (κ^2)*(A p3 q2)^4).natDegree ≤ 4:=
    (natDegree_C_mul_le ..).trans (natDegree_pow_le_of_le 4 hA)
  have hRR:((equalDir δ p3 q2 q1 p2 h)^2).natDegree ≤ 4:=natDegree_pow_le_of_le 2 hR
  refine ⟨?_ ,natDegree_sub_le_of_le (natDegree_mul_le_of_le hRR hD.1) (hA4.trans (by decide:4 ≤ 8))⟩
  by_cases hq2:q2=0
  · subst q2
    have hR1:(equalDir δ p3 0 q1 p2 h).natDegree ≤ 1:=by simp [equalDir,affine_degree]
    have hRR1:((equalDir δ p3 0 q1 p2 h)^2).natDegree ≤ 2:=natDegree_pow_le_of_le 2 hR1
    have he:(differenceDir δ p3 0 q1 p2 h q0 p1 κ).coeff 6=(2*δ*p3)^2*δ^2:=by
      unfold differenceDir
      rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hA4.trans_lt (by decide:4 < 6)),sub_zero,
        show (6:ℕ)=2+4 by decide,coeff_mul_add_eq_of_natDegree_le hRR1 hD.1,hD.2,pow_two,
        show (2:ℕ)=1+1 by decide,coeff_mul_add_eq_of_natDegree_le hR1 hR1]
      simp [equalDir,pow_two]
    intro hz
    rw [hz,coeff_zero] at he
    exact (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero h2 hδ) hp3)) (pow_ne_zero 2 hδ)) he.symm
  · have he:(differenceDir δ p3 q2 q1 p2 h q0 p1 κ).coeff 8=(δ*q2)^2*δ^2:=by
      unfold differenceDir
      rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hA4.trans_lt (by decide:4 < 8)),sub_zero,
        show (8:ℕ)=4+4 by decide,coeff_mul_add_eq_of_natDegree_le hRR hD.1,hD.2,pow_two,
        show (4:ℕ)=2+2 by decide,coeff_mul_add_eq_of_natDegree_le hR hR]
      simp [equalDir,pow_two]
    intro hz
    rw [hz,coeff_zero] at he
    exact (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hδ hq2)) (pow_ne_zero 2 hδ)) he.symm

end CR68N11
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

set_option maxHeartbeats 1000000 in
private noncomputable def eligibleHeightDirections (F:MvPolynomial (Fin 4) K) (d z r:Fin 4→K) (R:K→K→Prop):Finset K:=by
  classical
  exact univ.filter (fun ν=>∃ t u:K,t≠0 ∧ u≠0 ∧ t≠u ∧
    eval (z+t•(r+ν•d)) F=0 ∧ eval (z+u•(r+ν•d)) F=0 ∧
    R (secantSigned F d (z+t•(r+ν•d))) (secantSigned F d (z+u•(r+ν•d))))

set_option maxHeartbeats 1000000 in
lemma mem_eligibleHeightDirections (F:MvPolynomial (Fin 4) K) (d z r:Fin 4→K)
    (R:K→K→Prop) (ν:K):
    ν∈eligibleHeightDirections F d z r R ↔ ∃ t u:K,t≠0 ∧ u≠0 ∧ t≠u ∧
      eval (z+t•(r+ν•d)) F=0 ∧ eval (z+u•(r+ν•d)) F=0 ∧
      R (secantSigned F d (z+t•(r+ν•d))) (secantSigned F d (z+u•(r+ν•d))):=by
  classical
  simp [eligibleHeightDirections]

set_option maxHeartbeats 1000000 in
theorem eligible_equal_directions_le_two (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr0:r 0=0) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (h2:(2:K)≠0) (hs:¬SingularTrace F (z 0)) (hz:eval z F=0)
    (hP3:eval r (part F 3)≠0):
    (eligibleHeightDirections F d z r Eq).card ≤ 2:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let Q:=line (directionalDerivative F d) b r
  let P:=line F b r
  have hδ:δ≠0:=projection_leading_nonzero F d hd (z 0) hs
  have hp3:P.coeff 3≠0:=by rw [show P.coeff 3=(line F b r).coeff 3 from rfl,line_coeff_general F b r 3 hF];exact hP3
  let D:=equalDir δ (P.coeff 3) (Q.coeff 2) (Q.coeff 1) (P.coeff 2) (z 3)
  obtain ⟨hDn,hDdeg⟩:=equalDir_nonzero_degree δ (P.coeff 3) (Q.coeff 2) (Q.coeff 1) (P.coeff 2) (z 3) hδ hp3 h2
  have hsub:eligibleHeightDirections F d z r Eq⊆D.roots.toFinset:=by
    intro ν hν
    obtain ⟨t,u,ht,hu,htu,hFt,hFu,hW⟩:=(mem_eligibleHeightDirections F d z r _ ν).mp hν
    have hrel:=equal_signed_secant_quadratic_relation F hF d z r hd hr0 hr3 hq ν t u ht hu htu hz hFt hFu hW
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hDn,Polynomial.IsRoot.def]
    simp [D,equalDir,quadratic,b,δ,Q,P]
    dsimp at hrel
    linear_combination hrel
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' D).trans hDdeg))

set_option maxHeartbeats 1000000 in
theorem eligible_sum_directions_le_four (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr0:r 0=0) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (h2:(2:K)≠0) (hs:¬SingularTrace F (z 0)) (hz:eval z F=0)
    (hP3:eval r (part F 3)≠0) (κ:K):
    (eligibleHeightDirections F d z r (fun a b=>a+b=κ)).card ≤ 4:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let Q:=line (directionalDerivative F d) b r
  let P:=line F b r
  have hδ:δ≠0:=projection_leading_nonzero F d hd (z 0) hs
  have hp3:P.coeff 3≠0:=by rw [show P.coeff 3=(line F b r).coeff 3 from rfl,line_coeff_general F b r 3 hF];exact hP3
  let D:=sumDir δ (P.coeff 3) (Q.coeff 2) (Q.coeff 1) (P.coeff 2) (z 3) (Q.coeff 0) (P.coeff 1) (secantSigned F d z) κ
  obtain ⟨hDn,hDdeg⟩:=sumDir_nonzero_degree δ (P.coeff 3) (Q.coeff 2) (Q.coeff 1) (P.coeff 2) (z 3) (Q.coeff 0) (P.coeff 1) (secantSigned F d z) κ hδ hp3 h2
  have hsub:eligibleHeightDirections F d z r (fun a b=>a+b=κ)⊆D.roots.toFinset:=by
    intro ν hν
    obtain ⟨t,u,ht,hu,htu,hFt,hFu,hW⟩:=(mem_eligibleHeightDirections F d z r _ ν).mp hν
    have hrel:=signed_secant_sum_relation F hF d z r hd hr0 hr3 hq ν t u κ ht hu htu hz hFt hFu hW
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hDn,Polynomial.IsRoot.def]
    simp [D,sumDir,A,B,V,W,affine,quadratic,b,δ,Q,P]
    dsimp at hrel
    linear_combination hrel
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' D).trans hDdeg))

set_option maxHeartbeats 1000000 in
theorem eligible_difference_directions_le_eight (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr0:r 0=0) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (h2:(2:K)≠0) (hs:¬SingularTrace F (z 0)) (hz:eval z F=0)
    (hP3:eval r (part F 3)≠0) (κ:K):
    (eligibleHeightDirections F d z r (fun a b=>a-b=κ)).card ≤ 8:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let Q:=line (directionalDerivative F d) b r
  let P:=line F b r
  have hδ:δ≠0:=projection_leading_nonzero F d hd (z 0) hs
  have hp3:P.coeff 3≠0:=by rw [show P.coeff 3=(line F b r).coeff 3 from rfl,line_coeff_general F b r 3 hF];exact hP3
  let D:=differenceDir δ (P.coeff 3) (Q.coeff 2) (Q.coeff 1) (P.coeff 2) (z 3) (Q.coeff 0) (P.coeff 1) κ
  obtain ⟨hDn,hDdeg⟩:=differenceDir_nonzero_degree δ (P.coeff 3) (Q.coeff 2) (Q.coeff 1) (P.coeff 2) (z 3) (Q.coeff 0) (P.coeff 1) κ hδ hp3 h2
  have hsub:eligibleHeightDirections F d z r (fun a b=>a-b=κ)⊆D.roots.toFinset:=by
    intro ν hν
    obtain ⟨t,u,ht,hu,htu,hFt,hFu,hW⟩:=(mem_eligibleHeightDirections F d z r _ ν).mp hν
    have hrel:=signed_secant_difference_relation F hF d z r hd hr0 hr3 hq ν t u κ ht hu htu hz hFt hFu hW
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hDn,Polynomial.IsRoot.def]
    simp [D,differenceDir,equalDir,discDir,A,B,V,affine,quadratic,b,δ,Q,P]
    dsimp at hrel
    linear_combination hrel
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' D).trans hDdeg))

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def binarySecantRay (j:Option K):Fin 4→K:=
  match j with
  | none=>![0,0,1,0]
  | some s=>slopeDirection s

lemma binarySecantRay_properties (j:Option K):
    binarySecantRay j 0=0 ∧ binarySecantRay j 3=0 ∧ binarySecantRay j≠0:=by
  cases j with
  | none =>
    refine ⟨by simp [binarySecantRay],by simp [binarySecantRay],?_⟩
    intro h;have hh:=congrFun h 2;simp [binarySecantRay] at hh
  | some s =>
    refine ⟨by simp [binarySecantRay,slopeDirection],by simp [binarySecantRay,slopeDirection],?_⟩
    intro h;have hh:=congrFun h 1;simp [binarySecantRay,slopeDirection] at hh

theorem carrier_secant_nonvertical (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z e:Fin 4→K) (hd:BaseSingular F d) (hs:¬SingularTrace F (z 0)) (hq:4 < Fintype.card K)
    (he:e≠0) (t u:K) (ht:t≠0) (hu:u≠0) (htu:t≠u)
    (hz:eval z F=0) (hFt:eval (z+t•e) F=0) (hFu:eval (z+u•e) F=0):
    projectionBase d e≠0:=by
  intro h
  have heq:e=e 3•d:=(projection_base_identity d e hd.2.1).2.trans (by rw [h,zero_add])
  have he3:e 3≠0:=by
    intro hz3;apply he;simpa [hz3] using heq
  have hδ:projectionLeading F d (z 0)≠0:=projection_leading_nonzero F d hd (z 0) hs
  have ht3:t*e 3≠0:=mul_ne_zero ht he3
  have hu3:u*e 3≠0:=mul_ne_zero hu he3
  rw [heq,smul_smul,projection_quadratic_on_trace F hF d hd z (t*e 3) hq,hz,add_zero] at hFt
  rw [heq,smul_smul,projection_quadratic_on_trace F hF d hd z (u*e 3) hq,hz,add_zero] at hFu
  have ht':(t*e 3)*(projectionLeading F d (z 0)*(t*e 3)+eval z (directionalDerivative F d))=0:=by
    linear_combination hFt
  have hu':(u*e 3)*(projectionLeading F d (z 0)*(u*e 3)+eval z (directionalDerivative F d))=0:=by
    linear_combination hFu
  have ht'':projectionLeading F d (z 0)*(t*e 3)+eval z (directionalDerivative F d)=0:=
    (mul_eq_zero.mp ht').resolve_left ht3
  have hu'':projectionLeading F d (z 0)*(u*e 3)+eval z (directionalDerivative F d)=0:=
    (mul_eq_zero.mp hu').resolve_left hu3
  have hh:projectionLeading F d (z 0)*(t-u)*e 3=0:=by linear_combination ht''-hu''
  exact mul_ne_zero (mul_ne_zero hδ (sub_ne_zero.mpr htu)) he3 hh

theorem nonvertical_direction_normalize (d e:Fin 4→K)
    (hd0:d 0=0) (hd3:d 3=1) (he0:e 0=0) (hbase:projectionBase d e≠0):
    ∃ (j:Option K) (k ν:K),k≠0 ∧ e=k•(binarySecantRay j+ν•d):=by
  let b:=projectionBase d e
  have hb0:b 0=0:=by simp [b,projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he0,hd0]
  have hb3:b 3=0:=(projection_base_identity d e hd3).1
  have hbexpr:e=b+e 3•d:=(projection_base_identity d e hd3).2
  by_cases hb1:b 1=0
  · have hb2:b 2≠0:=by
      intro he
      apply hbase
      funext j
      fin_cases j <;> simp [←show b=projectionBase d e from rfl,hb0,hb1,he,hb3]
    have hrep:b=b 2•binarySecantRay none:=by
      funext j;fin_cases j <;> simp [binarySecantRay,Pi.smul_apply,smul_eq_mul,hb0,hb1,hb3]
    refine ⟨none,b 2,e 3/b 2,hb2,?_⟩
    rw [smul_add,smul_smul,←hrep]
    have hh:b 2*(e 3/b 2)=e 3:=by field_simp
    rw [hh,←hbexpr]
  · have hrep:b=b 1•binarySecantRay (some (b 2/b 1)):=by
      funext j;fin_cases j <;> simp [binarySecantRay,slopeDirection,Pi.smul_apply,smul_eq_mul,hb0,hb3]
      field_simp
    refine ⟨some (b 2/b 1),b 1,e 3/b 1,hb1,?_⟩
    rw [smul_add,smul_smul,←hrep]
    have hh:b 1*(e 3/b 1)=e 3:=by field_simp
    rw [hh,←hbexpr]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def actualLinePairs (S:Finset (Fin 4→K)) (z e:Fin 4→K) (R:(Fin 4→K)→(Fin 4→K)→Prop):
    Finset ((Fin 4→K)×(Fin 4→K)):=by
  classical
  exact (S.product S).filter (fun xy=>xy.1≠xy.2 ∧ xy.1≠z ∧ xy.2≠z ∧
    (∃ t:K,xy.1=z+t•e) ∧ (∃ u:K,xy.2=z+u•e) ∧ R xy.1 xy.2)

theorem line_pairs_cap_card_le_two (S:Finset (Fin 4→K))
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (z e:Fin 4→K) (R:(Fin 4→K)→(Fin 4→K)→Prop):
    (actualLinePairs S z e R).card ≤ 2:=by
  classical
  let L:=S.filter fun x=>∃ t:K,x=z+t•e
  have hLS:L⊆S:=filter_subset _ _
  have hL:L.card ≤ 2:=by
    by_contra! h
    obtain ⟨T,hTL,hTc⟩:=exists_subset_card_eq (show 3 ≤ L.card by omega)
    apply hcap T (hTL.trans hLS) hTc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨z,e,?_⟩
    intro x hx
    obtain ⟨t,ht⟩:=(mem_filter.mp (hTL hx)).2
    refine ⟨t,?_⟩
    simp [ht,vadd_eq_add,add_comm]
  let E:=(L.product L).filter fun xy=>xy.1≠xy.2
  have hsub:actualLinePairs S z e R⊆E:=by
    intro xy hxy
    have ⟨hp,hne,_,_,ht,hu,_⟩:=mem_filter.mp hxy
    obtain ⟨hx,hy⟩:=mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx,ht⟩,mem_filter.mpr ⟨hy,hu⟩⟩,hne⟩
  have hE:E.card ≤ 2:=by
    rw [card_eq_sum_card_fiberwise (s:=E) (f:=Prod.fst) (t:=L)
      (by intro xy hxy;exact (mem_product.mp (mem_filter.mp hxy).1).1)]
    have hf(x:Fin 4→K)(hx:x∈L):(E.filter fun xy=>xy.1=x).card ≤ 1:=by
      let T:=E.filter fun xy=>xy.1=x
      have hi:Set.InjOn (fun xy:(Fin 4→K)×(Fin 4→K)=>xy.2) (T:Set ((Fin 4→K)×(Fin 4→K))):=by
        intro a ha b hb he
        exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
      have ht:T.image Prod.snd⊆L.erase x:=by
        intro y hy
        obtain ⟨a,ha,rfl⟩:=mem_image.mp hy
        obtain ⟨haE,hax⟩:=mem_filter.mp ha
        obtain ⟨haL,hne⟩:=mem_filter.mp haE
        exact mem_erase.mpr ⟨fun h=>hne (hax.trans h.symm), (mem_product.mp haL).2⟩
      change T.card ≤ 1
      rw [←card_image_of_injOn hi]
      exact (card_le_card ht).trans (by rw [card_erase_of_mem hx];omega)
    calc
      _ ≤ ∑ x∈L,1:=sum_le_sum fun x hx=>hf x hx
      _=L.card:=by simp
      _ ≤ 2:=hL
  exact (card_le_card hsub).trans hE

private noncomputable def throughThirdPairs (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)) (R:K→K→Prop):Finset ((Fin 4→K)×(Fin 4→K)):=by
  classical
  exact (S.product S).filter (fun xy=>R (secantSigned F d xy.1) (secantSigned F d xy.2) ∧
    ∃ (e:Fin 4→K) (t u:K),e 0=0 ∧ e≠0 ∧ t≠0 ∧ u≠0 ∧ t≠u ∧
      xy.1=z+t•e ∧ xy.2=z+u•e)

theorem through_third_pair_packing (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hs:¬SingularTrace F (z 0)) (hz:eval z F=0)
    (S:Finset (Fin 4→K)) (hSz:∀ x∈S,eval x F=0)
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (R:K→K→Prop) (N:ℕ) (hN:∀ j:Option K,(eligibleHeightDirections F d z (binarySecantRay j) R).card ≤ N):
    (throughThirdPairs F d z S R).card ≤ 2*N*(Fintype.card K+1):=by
  classical
  let E:=fun j:Option K=>eligibleHeightDirections F d z (binarySecantRay j) R
  let L:=fun j:Option K=>fun ν:K=>actualLinePairs S z (binarySecantRay j+ν•d)
    (fun x y=>R (secantSigned F d x) (secantSigned F d y))
  let U:=univ.biUnion fun j=> (E j).biUnion (L j)
  have hsub:throughThirdPairs F d z S R⊆U:=by
    intro xy hxy
    obtain ⟨hxyS,hR,e,t,u,he0,he,ht,hu,htu,hx,hy⟩:=mem_filter.mp hxy
    obtain ⟨hxS,hyS⟩:=mem_product.mp hxyS
    have hFt:eval (z+t•e) F=0:=by rw [←hx];exact hSz _ hxS
    have hFu:eval (z+u•e) F=0:=by rw [←hy];exact hSz _ hyS
    have hn:=carrier_secant_nonvertical F hF d z e hd hs hq he t u ht hu htu hz hFt hFu
    obtain ⟨j,k,ν,hk,heq⟩:=nonvertical_direction_normalize d e hd.1 hd.2.1 he0 hn
    have hx':xy.1=z+(t*k)•(binarySecantRay j+ν•d):=by rw [hx,heq,smul_smul]
    have hy':xy.2=z+(u*k)•(binarySecantRay j+ν•d):=by rw [hy,heq,smul_smul]
    have hν:ν∈E j:=by
      refine mem_filter.mpr ⟨mem_univ _,t*k,u*k,mul_ne_zero ht hk,mul_ne_zero hu hk,?_ ,?_ ,?_ ,?_⟩
      · exact fun h=>htu (mul_right_cancel₀ hk h)
      · rw [←hx'];exact hSz _ hxS
      · rw [←hy'];exact hSz _ hyS
      · rwa [←hx',←hy']
    apply mem_biUnion.mpr
    refine ⟨j,mem_univ _,mem_biUnion.mpr ⟨ν,hν,?_⟩⟩
    have hxyne:xy.1≠xy.2:=by
      intro h
      have hh:t•e=u•e:=add_left_cancel (hx.symm.trans (h.trans hy))
      have hzero:(t-u)•e=0:=by rw [sub_smul,hh,sub_self]
      exact he ((smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr htu))
    have hxne:xy.1≠z:=by
      intro h
      have hh:z+t•e=z+0:=by simpa [hx,add_zero] using h
      exact he ((smul_eq_zero.mp (add_left_cancel hh)).resolve_left ht)
    have hyne:xy.2≠z:=by
      intro h
      have hh:z+u•e=z+0:=by simpa [hy,add_zero] using h
      exact he ((smul_eq_zero.mp (add_left_cancel hh)).resolve_left hu)
    exact mem_filter.mpr ⟨hxyS,hxyne,hxne,hyne,⟨t*k,hx'⟩,⟨u*k,hy'⟩,hR⟩
  have hL(j:Option K)(ν:K):(L j ν).card ≤ 2:=line_pairs_cap_card_le_two S hcap z _ _
  have hU:U.card ≤ 2*N*(Fintype.card K+1):=by
    calc
      U.card ≤ ∑ j:Option K,((E j).biUnion (L j)).card:=card_biUnion_le
      _ ≤ ∑ j:Option K,2*N:=by
        apply sum_le_sum
        intro j hj
        calc
          _ ≤ ∑ ν∈E j,(L j ν).card:=card_biUnion_le
          _ ≤ ∑ ν∈E j,2:=sum_le_sum fun ν _=>hL j ν
          _=2*(E j).card:=by simp [mul_comm]
          _ ≤ 2*N:=Nat.mul_le_mul_left _ (hN j)
      _=2*N*(Fintype.card K+1):=by simp [Fintype.card_option,mul_comm]
  exact (card_le_card hsub).trans hU

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma mem_throughThirdPairs (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)) (R:K→K→Prop) (xy:(Fin 4→K)×(Fin 4→K)):
    xy∈throughThirdPairs F d z S R ↔ xy∈S.product S ∧
      R (secantSigned F d xy.1) (secantSigned F d xy.2) ∧
      ∃ (e:Fin 4→K) (t u:K),e 0=0 ∧ e≠0 ∧ t≠0 ∧ u≠0 ∧ t≠u ∧
        xy.1=z+t•e ∧ xy.2=z+u•e:=by
  classical
  simp [throughThirdPairs]

theorem signed_height_square_discriminant (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d x:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hx:eval x F=0):
    (secantSigned F d x)^2=projectionDiscriminant F d (projectionBase d x):=by
  let b:=projectionBase d x
  let δ:=projectionLeading F d (x 0)
  have hb0:b 0=x 0:=by simp [b,projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hd.1]
  have h:=projection_quadratic_on_trace F hF d hd b (x 3) hq
  rw [←(projection_base_identity d x hd.2.1).2,hx,hb0] at h
  unfold secantSigned projectionDiscriminant
  change (2*δ*x 3+eval b (directionalDerivative F d))^2=
    (eval b (directionalDerivative F d))^2-4*projectionLeading F d (b 0)*eval b F
  rw [hb0]
  linear_combination -4*δ*h

theorem actual_third_point_signed_incidence (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K) (h2:(2:K)≠0)
    (hs:¬SingularTrace F (z 0)) (hz:eval z F=0)
    (han:∀ r:Fin 4→K,r 0=0→ r 3=0→ r≠0→ eval r (part F 3)≠0)
    (S:Finset (Fin 4→K)) (hSz:∀ x∈S,eval x F=0)
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))) (κ:K):
    (throughThirdPairs F d z S Eq).card ≤ 4*(Fintype.card K+1) ∧
    (throughThirdPairs F d z S (fun a b=>a+b=κ)).card ≤ 8*(Fintype.card K+1) ∧
    (throughThirdPairs F d z S (fun a b=>a-b=κ)).card ≤ 16*(Fintype.card K+1) ∧
    (throughThirdPairs F d z S (fun a b=>a^2=b^2)).card ≤ 12*(Fintype.card K+1):=by
  classical
  have hE:∀ j:Option K,(eligibleHeightDirections F d z (binarySecantRay j) Eq).card ≤ 2:=by
    intro j
    obtain ⟨h0,h3,hn⟩:=binarySecantRay_properties j
    exact eligible_equal_directions_le_two F hF d z _ hd h0 h3 hq h2 hs hz (han _ h0 h3 hn)
  have hS(k:K):∀ j:Option K,(eligibleHeightDirections F d z (binarySecantRay j) (fun a b=>a+b=k)).card ≤ 4:=by
    intro j
    obtain ⟨h0,h3,hn⟩:=binarySecantRay_properties j
    exact eligible_sum_directions_le_four F hF d z _ hd h0 h3 hq h2 hs hz (han _ h0 h3 hn) k
  have hD:∀ j:Option K,(eligibleHeightDirections F d z (binarySecantRay j) (fun a b=>a-b=κ)).card ≤ 8:=by
    intro j
    obtain ⟨h0,h3,hn⟩:=binarySecantRay_properties j
    exact eligible_difference_directions_le_eight F hF d z _ hd h0 h3 hq h2 hs hz (han _ h0 h3 hn) κ
  have hEb:=through_third_pair_packing F hF d z hd hq hs hz S hSz hcap Eq 2 hE
  have hSb(k:K):=(through_third_pair_packing F hF d z hd hq hs hz S hSz hcap (fun a b=>a+b=k) 4 (hS k))
  have hDb:=through_third_pair_packing F hF d z hd hq hs hz S hSz hcap (fun a b=>a-b=κ) 8 hD
  refine ⟨hEb,hSb κ,hDb,?_⟩
  have hsub:throughThirdPairs F d z S (fun a b=>a^2=b^2)⊆
      throughThirdPairs F d z S Eq∪throughThirdPairs F d z S (fun a b=>a+b=0):=by
    intro xy hxy
    obtain ⟨hS,heq,hline⟩:=(mem_throughThirdPairs F d z S _ xy).mp hxy
    have hmul:(secantSigned F d xy.1-secantSigned F d xy.2)*
        (secantSigned F d xy.1+secantSigned F d xy.2)=0:=by linear_combination heq
    rcases mul_eq_zero.mp hmul with he|he
    · exact mem_union.mpr (Or.inl ((mem_throughThirdPairs F d z S Eq xy).mpr ⟨hS,sub_eq_zero.mp he,hline⟩))
    · exact mem_union.mpr (Or.inr ((mem_throughThirdPairs F d z S (fun a b=>a+b=0) xy).mpr ⟨hS,he,hline⟩))
  apply (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have hh:=hSb 0
  omega

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def projectionLeadingSlope (F:MvPolynomial (Fin 4) K) (d r:Fin 4→K):K:=
  r 0*eval d (pderiv 0 (part F 3))

lemma projectionLeading_shift (F:MvPolynomial (Fin 4) K) (d r:Fin 4→K) (c t:K):
    projectionLeading F d (c+t*r 0)=projectionLeading F d c+t*projectionLeadingSlope F d r:=by
  simp [projectionLeading,projectionLeadingSlope]
  ring

theorem cross_secant_signed_quadratic (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0)
    (ν t:K):
    let b:=projectionBase d z
    let Q:=line (directionalDerivative F d) b r
    let δ:=projectionLeading F d (z 0)
    let η:=projectionLeadingSlope F d r
    secantSigned F d (z+t•(r+ν•d))=secantSigned F d z+
      (2*δ*ν+2*η*z 3+Q.coeff 1)*t+(2*η*ν+Q.coeff 2)*t^2:=by
  classical
  intro b Q δ η
  let x:=z+t•(r+ν•d)
  have hx0:x 0=z 0+t*r 0:=by simp [x,hd.1,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hx3:x 3=z 3+t*ν:=by simp [x,hr3,hd.2.1,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hxbase:projectionBase d x=b+t•r:=by
    funext j
    simp [projectionBase,b,x,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hr3,hd.2.1]
    ring
  have hdeg:Q.natDegree ≤ 2:=line_degree_general _ _ _ 2 (directionalDerivative_degree F hF d)
  have h3:Q.coeff 3=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by decide))
  have hh:=CR68N13.eval_cubic Q (hdeg.trans (by decide:2 ≤ 3)) t
  have h0:Q.coeff 0=eval b (directionalDerivative F d):=by
    rw [Polynomial.coeff_zero_eq_eval_zero];simp [Q,eval_line]
  rw [h3,zero_mul,zero_add,h0,show Q.eval t=eval (b+t•r) (directionalDerivative F d) from eval_line _ _ _ _] at hh
  change secantSigned F d x=_
  unfold secantSigned
  rw [hx0,hx3,hxbase,hh,projectionLeading_shift]
  ring

theorem cross_secant_carrier_cubic (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (ν t:K):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let η:=projectionLeadingSlope F d r
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    eval (z+t•(r+ν•d)) F=
      (P.coeff 3+ν*Q.coeff 2+η*ν^2)*t^3+
      (P.coeff 2+δ*ν^2+ν*(Q.coeff 1+2*η*z 3)+z 3*Q.coeff 2)*t^2+
      (P.coeff 1+2*δ*z 3*ν+η*(z 3)^2+z 3*Q.coeff 1+ν*Q.coeff 0)*t+
      eval z F:=by
  classical
  intro b δ η Q P
  have hb0:b 0=z 0:=by simp [b,projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hd.1]
  have ht0:(b+t•r) 0=z 0+t*r 0:=by simp [hb0,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hrep:z+t•(r+ν•d)=(b+t•r)+(z 3+t*ν)•d:=by
    funext j
    simp [b,projectionBase,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hdegQ:Q.natDegree ≤ 2:=line_degree_general _ _ _ 2 (directionalDerivative_degree F hF d)
  have hQ3:Q.coeff 3=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (hdegQ.trans_lt (by decide))
  have hQ:=CR68N13.eval_cubic Q (hdegQ.trans (by decide:2 ≤ 3)) t
  have hP:=CR68N13.eval_cubic P (line_degree_general F b r 3 hF) t
  rw [hQ3,zero_mul,zero_add,show Q.eval t=eval (b+t•r) (directionalDerivative F d) from eval_line _ _ _ _] at hQ
  rw [show P.eval t=eval (b+t•r) F from eval_line _ _ _ _] at hP
  have hQ0:Q.coeff 0=eval b (directionalDerivative F d):=by rw [Polynomial.coeff_zero_eq_eval_zero];simp [Q,eval_line]
  have hP0:P.coeff 0=eval b F:=by rw [Polynomial.coeff_zero_eq_eval_zero];simp [P,eval_line]
  have hz:eval z F=δ*(z 3)^2+Q.coeff 0*z 3+P.coeff 0:=by
    conv_lhs=>rw [(projection_base_identity d z hd.2.1).2,projection_quadratic_on_trace F hF d hd b (z 3) hq]
    rw [hb0,hQ0,hP0]
  rw [hrep,projection_quadratic_on_trace F hF d hd (b+t•r) (z 3+t*ν) hq,ht0,projectionLeading_shift,hQ,hP,hz]
  ring

end CR68N14
end

section

open Polynomial Finset
namespace CR68N5
variable {K:Type*} [Field K]

private noncomputable def tangentPoly (δ h:K) (q p q1 p2 n:Polynomial K):Polynomial K:=
  (C (2*δ)*n+q1)*p+q*(C δ*n^2-p2-C h*q)

private noncomputable def infinityPoly (δ h w0:K) (q p q1 p2 c0:Polynomial K):Polynomial K:=
  ((p2+C h*q)*q^2-q1*p*q+C δ*p^2)*(q1*q-C (2*δ)*p)-(c0*q-C w0*p)*q^3

end CR68N5
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def slopeCoeffOnePoly (G:MvPolynomial (Fin 4) K) (b u v:Fin 4→K):Polynomial K:=
  Polynomial.C ((line G b v).coeff 1)*Polynomial.X+Polynomial.C ((line G b u).coeff 1)

lemma slopeCoeffOnePoly_degree (G:MvPolynomial (Fin 4) K) (b u v:Fin 4→K):
    (slopeCoeffOnePoly G b u v).natDegree ≤ 1:=CR68N11.affine_degree ..

lemma slopeCoeffOnePoly_eval (G:MvPolynomial (Fin 4) K) (b u v:Fin 4→K) (s:K):
    (slopeCoeffOnePoly G b u v).eval s=(line G b (u+s•v)).coeff 1:=by
  unfold slopeCoeffOnePoly
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,line_coeff_one_deriv]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  ring

private noncomputable def slopeF2Poly (F:MvPolynomial (Fin 4) K) (b u v:Fin 4→K):Polynomial K:=
  line (part F 2+directionalDerivative (part F 3) b) u v

lemma slopeF2Poly_degree (F:MvPolynomial (Fin 4) K) (b u v:Fin 4→K):
    (slopeF2Poly F b u v).natDegree ≤ 2:=by
  apply line_degree_general
  apply (totalDegree_add _ _).trans
  exact max_le ((part_homogeneous F 2).totalDegree_le)
    (directionalDerivative_degree _ (part_homogeneous F 3).totalDegree_le b)

lemma slopeF2Poly_eval (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (b u v:Fin 4→K)
    (hq:4 < Fintype.card K) (s:K):
    (slopeF2Poly F b u v).eval s=(line F b (u+s•v)).coeff 2:=by
  unfold slopeF2Poly
  rw [eval_line,affine_line_coeff_two F hF b (u+s•v) hq]
  simp [directionalDerivative]

private noncomputable def slopeTopQPoly (F:MvPolynomial (Fin 4) K) (d u v:Fin 4→K):Polynomial K:=
  line (part (directionalDerivative F d) 2) u v

lemma slopeTopQPoly_eval (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d b u v:Fin 4→K) (s:K):
    (slopeTopQPoly F d u v).eval s=(line (directionalDerivative F d) b (u+s•v)).coeff 2:=by
  unfold slopeTopQPoly
  rw [eval_line,projection_coefficient_top_identity F hF d b (u+s•v)]
  rfl

private noncomputable def slopeTopPPoly (F:MvPolynomial (Fin 4) K) (u v:Fin 4→K):Polynomial K:=
  line (part F 3) u v

lemma slopeTopPPoly_eval (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (b u v:Fin 4→K) (s:K):
    (slopeTopPPoly F u v).eval s=(line F b (u+s•v)).coeff 3:=by
  unfold slopeTopPPoly
  rw [eval_line,line_coeff_general F b (u+s•v) 3 hF]
  rfl

lemma slope_basis_nonzero (u v:Fin 4→K) (hdet:u 1*v 2-u 2*v 1≠0) (s:K):u+s•v≠0:=by
  intro h
  have h1:u 1+s*v 1=0:=by simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using congrFun h 1
  have h2:u 2+s*v 2=0:=by simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul] using congrFun h 2
  apply hdet
  linear_combination v 2*h1-v 1*h2

theorem slopeTopPPoly_irred (F:MvPolynomial (Fin 4) K) (u v:Fin 4→K)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hdet:u 1*v 2-u 2*v 1≠0)
    (han:∀ w:Fin 4→K,w 0=0→ w 3=0→ w≠0→ eval w (part F 3)≠0):
    (slopeTopPPoly F u v).natDegree=3 ∧ Irreducible (slopeTopPPoly F u v):=by
  have hvn:v≠0:=by intro h;apply hdet;simp [h]
  have hdeg:(slopeTopPPoly F u v).natDegree ≤ 3:=line_part_degree F u v 3
  have htop:(slopeTopPPoly F u v).coeff 3=eval v (part F 3):=line_part_top F u v 3
  have h3:3 ≤ (slopeTopPPoly F u v).natDegree:=Polynomial.le_natDegree_of_ne_zero (htop ▸ han v hv0 hv3 hvn)
  refine ⟨le_antisymm hdeg h3,?_⟩
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · exact mem_Icc.mpr ⟨by omega,hdeg⟩
  · intro s hs
    apply han (u+s•v) (by simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu0,hv0])
      (by simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu3,hv3]) (slope_basis_nonzero u v hdet s)
    simpa [Polynomial.IsRoot.def,slopeTopPPoly,eval_line] using hs

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def crossSecantB2 (F:MvPolynomial (Fin 4) K) (d z r:Fin 4→K):K:=
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let η:=projectionLeadingSlope F d r
  let Q:=line (directionalDerivative F d) b r
  δ*Q.coeff 2-η*(Q.coeff 1+2*η*z 3)

private def crossTraceRay (u v:Fin 4→K) (xy:K×K):Fin 4→K:=
  ![1,0,0,0]+xy.1•u+xy.2•v

lemma crossTraceRay_coords (u v:Fin 4→K) (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0) (xy:K×K):
    crossTraceRay u v xy 0=1 ∧ crossTraceRay u v xy 3=0:=by
  change 1+xy.1*u 0+xy.2*v 0=1 ∧ 0+xy.1*u 3+xy.2*v 3=0
  simp [hu0,hu3,hv0,hv3]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N5
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma projection_discriminant_coeff_one (F:MvPolynomial (Fin 4) K) (d b r:Fin 4→K):
    (projectedDiscriminantLine F d b r 0).coeff 1=
      2*(line (directionalDerivative F d) b r).coeff 0*(line (directionalDerivative F d) b r).coeff 1-
      4*projectionLeading F d (b 0)*(line F b r).coeff 1:=by
  let Q:=line (directionalDerivative F d) b r
  have h:(Q^2).coeff 1=2*Q.coeff 0*Q.coeff 1:=by
    have hh:((Q^2).derivative).eval 0=(Q^2).coeff 1:=by
      rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative];simp
    rw [←hh]
    simp [Polynomial.derivative_pow,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative]
  unfold projectedDiscriminantLine
  simp only [Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.C_0,sub_zero]
  rw [show (line (directionalDerivative F d) b r)^2=Q^2 from rfl,h]

lemma tangent_cubic_coeff_one (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr0:r 0=0) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (ν:K):
    let b:=projectionBase d z
    (line F z (r+ν•d)).coeff 1=(line F b r).coeff 1+z 3*(line (directionalDerivative F d) b r).coeff 1+
      secantSigned F d z*ν:=by
  intro b
  let e:=r+ν•d
  let P:=line F b r
  let Q:=line (directionalDerivative F d) b r
  let δ:=projectionLeading F d (z 0)
  have hQ0:Q.coeff 0=eval b (directionalDerivative F d):=by rw [Polynomial.coeff_zero_eq_eval_zero];simp [Q,eval_line]
  have hW:secantSigned F d z=2*δ*z 3+Q.coeff 0:=by rw [hQ0];rfl
  have he:line F z e=Polynomial.C (P.coeff 3+ν*Q.coeff 2)*Polynomial.X^3+
      Polynomial.C (P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2)*Polynomial.X^2+
      Polynomial.C (P.coeff 1+2*δ*z 3*ν+z 3*Q.coeff 1+ν*Q.coeff 0)*Polynomial.X+
      Polynomial.C (eval z F):=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
    · intro t
      simp only [id_eq,eval_line,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
      exact secant_carrier_cubic F hF d z r hd hr0 hr3 hq ν t
    · have hD:(Polynomial.C (P.coeff 3+ν*Q.coeff 2)*Polynomial.X^3+
          Polynomial.C (P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2)*Polynomial.X^2+
          Polynomial.C (P.coeff 1+2*δ*z 3*ν+z 3*Q.coeff 1+ν*Q.coeff 0)*Polynomial.X+
          Polynomial.C (eval z F)).natDegree ≤ 3:=by
        apply Polynomial.natDegree_add_le_of_degree_le
        · apply Polynomial.natDegree_add_le_of_degree_le
          · apply Polynomial.natDegree_add_le_of_degree_le
            · exact (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_pow_le 3)
            · exact (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_X_pow_le 2).trans (by decide))
          · exact (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_le.trans (by decide))
        · simp
      exact max_lt ((line_degree_general F z e 3 hF).trans_lt (by omega)) (hD.trans_lt (by omega))
  change (line F z e).coeff 1=P.coeff 1+z 3*Q.coeff 1+secantSigned F d z*ν
  rw [he,hW]
  simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]
  norm_num
  ring

lemma tangent_signed_derivative_discriminant (F:MvPolynomial (Fin 4) K)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (ν:K):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let P:=line F b r
    let Q:=line (directionalDerivative F d) b r
    (projectedDiscriminantLine F d b r 0).coeff 1=
      2*secantSigned F d z*(2*δ*ν+Q.coeff 1)-
        4*δ*(P.coeff 1+z 3*Q.coeff 1+secantSigned F d z*ν):=by
  intro b δ P Q
  have hb0:b 0=z 0:=by simp [b,projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hd.1]
  have hQ0:Q.coeff 0=eval b (directionalDerivative F d):=by rw [Polynomial.coeff_zero_eq_eval_zero];simp [Q,eval_line]
  have hW:secantSigned F d z=2*δ*z 3+Q.coeff 0:=by rw [hQ0];rfl
  rw [projection_discriminant_coeff_one,←show Q=line (directionalDerivative F d) b r from rfl,
    ←show P=line F b r from rfl,hb0,hW]
  change 2*Q.coeff 0*Q.coeff 1-4*δ*P.coeff 1=_
  ring

theorem own_level_tangent_derivative_nonzero (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:6 < Fintype.card K)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hdet:u 1*v 2-u 2*v 1≠0) (hw:secantSigned F d z≠0)
    (hs:¬ProjectionLevelSingular F d (z 0) (projectionDiscriminant F d (projectionBase d z))):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let q1:=slopeCoeffOnePoly (directionalDerivative F d) b u v
    let p1:=slopeCoeffOnePoly F b u v
    let n:=Polynomial.C (-(secantSigned F d z)⁻¹)*(p1+Polynomial.C (z 3)*q1)
    Polynomial.C (2*δ)*n+q1≠0:=by
  classical
  intro b δ q1 p1 n
  intro hzero
  have hb0:b 0=z 0:=by simp [b,projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hd.1]
  have hb3:b 3=0:=(projection_base_identity d z hd.2.1).1
  let G:=discriminantPlane F d (z 0) 0
  let x:Fin 4→K:=![b 2,b 1,0,0]
  have hgrad(s:K):
      (u+s•v) 2*eval x (pderiv 0 G)+(u+s•v) 1*eval x (pderiv 1 G)=0:=by
    let r:=u+s•v
    have hr0:r 0=0:=by simp [r,hu0,hv0,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hr3:r 3=0:=by simp [r,hu3,hv3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    let ν:=n.eval s
    have hn:ν= -(secantSigned F d z)⁻¹*((line F b r).coeff 1+z 3*(line (directionalDerivative F d) b r).coeff 1):=by
      simp only [ν,n,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C]
      rw [show p1.eval s=(line F b r).coeff 1 from slopeCoeffOnePoly_eval _ _ _ _ _,
        show q1.eval s=(line (directionalDerivative F d) b r).coeff 1 from slopeCoeffOnePoly_eval _ _ _ _ _]
    have hC:(line F b r).coeff 1+z 3*(line (directionalDerivative F d) b r).coeff 1+secantSigned F d z*ν=0:=by
      rw [hn]
      field_simp
      ring
    have hW:2*δ*ν+(line (directionalDerivative F d) b r).coeff 1=0:=by
      have h:=congrArg (fun P:Polynomial K=>P.eval s) hzero
      simpa [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,ν,q1,r,slopeCoeffOnePoly_eval] using h
    have hD:=tangent_signed_derivative_discriminant F d z r hd ν
    change (projectedDiscriminantLine F d b r 0).coeff 1=
      2*secantSigned F d z*(2*δ*ν+(line (directionalDerivative F d) b r).coeff 1)-
        4*δ*((line F b r).coeff 1+z 3*(line (directionalDerivative F d) b r).coeff 1+secantSigned F d z*ν) at hD
    rw [hW,hC] at hD
    have hD':(projectedDiscriminantLine F d b r 0).coeff 1=0:=by simpa using hD
    rw [projected_plane_gradient_coeff F hF d b r hb3 hr0 hr3 hq,hb0] at hD'
    exact hD'
  have hgu:u 2*eval x (pderiv 0 G)+u 1*eval x (pderiv 1 G)=0:=by simpa using hgrad 0
  have hgv:v 2*eval x (pderiv 0 G)+v 1*eval x (pderiv 1 G)=0:=by
    have h:=hgrad 1
    simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
    linear_combination h-hgu
  have hdet0:(u 1*v 2-u 2*v 1)*eval x (pderiv 0 G)=0:=by
    linear_combination u 1*hgv-v 1*hgu
  have hg0:eval x (pderiv 0 G)=0:=(mul_eq_zero.mp hdet0).resolve_left hdet
  have hdet1:(u 1*v 2-u 2*v 1)*eval x (pderiv 1 G)=0:=by
    linear_combination v 2*hgu-u 2*hgv
  have hg1:eval x (pderiv 1 G)=0:=(mul_eq_zero.mp hdet1).resolve_left hdet
  apply hs
  refine ⟨b 2,b 1,?_ ,hg0,hg1⟩
  have hbase:discriminantPlaneBase (z 0) 0 x=b:=by
    funext j;fin_cases j <;> simp [x,discriminantPlaneBase,hb0,hb3]
  rw [show eval (![b 2,b 1,0,0]:Fin 4→K) G=eval x G from rfl]
  rw [show G=discriminantPlane F d (z 0) 0 from rfl,discriminantPlane_eval F hF,hbase]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N5
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def equalLevelTangentSlopes (F:MvPolynomial (Fin 4) K) (d z u v:Fin 4→K):Finset K:=by
  classical
  exact univ.filter (fun s=>∃ ν t:K,t≠0 ∧
    (line F z (u+s•v+ν•d)).coeff 1=0 ∧
    eval (z+t•(u+s•v+ν•d)) F=0 ∧
    secantSigned F d (z+t•(u+s•v+ν•d))=secantSigned F d z)

lemma mem_equalLevelTangentSlopes (F:MvPolynomial (Fin 4) K) (d z u v:Fin 4→K) (s:K):
    s∈equalLevelTangentSlopes F d z u v ↔ ∃ ν t:K,t≠0 ∧
      (line F z (u+s•v+ν•d)).coeff 1=0 ∧
      eval (z+t•(u+s•v+ν•d)) F=0 ∧
      secantSigned F d (z+t•(u+s•v+ν•d))=secantSigned F d z:=by
  classical
  simp [equalLevelTangentSlopes]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def adaptedSecantRay (u v:Fin 4→K) (j:Option K):Fin 4→K:=
  match j with
  | none=>v
  | some s=>u+s•v

theorem adapted_direction_normalize (d e u v:Fin 4→K)
    (hd0:d 0=0) (hd3:d 3=1) (he0:e 0=0) (hbase:projectionBase d e≠0)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hdet:u 1*v 2-u 2*v 1≠0):
    ∃ (j:Option K) (k ν:K),k≠0 ∧ e=k•(adaptedSecantRay u v j+ν•d):=by
  let b:=projectionBase d e
  let Δ:=u 1*v 2-u 2*v 1
  let a:K:=(b 1*v 2-b 2*v 1)/Δ
  let k:K:=(u 1*b 2-u 2*b 1)/Δ
  have hb0:b 0=0:=by simp [b,projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he0,hd0]
  have hb3:b 3=0:=(projection_base_identity d e hd3).1
  have hbexpr:e=b+e 3•d:=(projection_base_identity d e hd3).2
  have hrep:b=a•u+k•v:=by
    funext j
    fin_cases j <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hb0,hb3,hu0,hu3,hv0,hv3]
    · dsimp [a,k,Δ]
      field_simp [hdet,show v 2*u 1-v 1*u 2≠0 by simpa [mul_comm] using hdet]
      ring
    · dsimp [a,k,Δ]
      field_simp [hdet,show v 2*u 1-v 1*u 2≠0 by simpa [mul_comm] using hdet]
      ring
  by_cases ha:a=0
  · have hk:k≠0:=by
      intro hk
      apply hbase
      change b=0
      rw [hrep,ha,hk,zero_smul,zero_smul,zero_add]
    refine ⟨none,k,e 3/k,hk,?_⟩
    rw [smul_add,smul_smul]
    change e=k•v+(k*(e 3/k))•d
    have hh:k*(e 3/k)=e 3:=by field_simp
    rw [hh]
    exact hbexpr.trans (by rw [hrep,ha,zero_smul,zero_add])
  · refine ⟨some (k/a),a,e 3/a,ha,?_⟩
    rw [smul_add,smul_smul]
    change e=a•(u+(k/a)•v)+(a*(e 3/a))•d
    have hh:a*(e 3/a)=e 3:=by field_simp
    have hk:a*(k/a)=k:=by field_simp
    rw [smul_add,smul_smul,hh,hk,←hrep,←hbexpr]

theorem same_signed_neighbor_nonvertical (F:MvPolynomial (Fin 4) K) (d z x:Fin 4→K)
    (hd:BaseSingular F d) (h2:(2:K)≠0) (hs:¬SingularTrace F (z 0))
    (hx0:x 0=z 0) (hne:x≠z) (hw:secantSigned F d x=secantSigned F d z):
    projectionBase d (x-z)≠0:=by
  intro h
  have heq:x-z=(x 3-z 3)•d:=by
    have h' := (projection_base_identity d (x-z) hd.2.1).2
    rw [h,zero_add,Pi.sub_apply] at h'
    exact h'
  have hb:projectionBase d x=projectionBase d z:=by
    unfold projectionBase
    calc
      x-x 3•d=(x-z)+z-x 3•d:=by abel
      _=z-z 3•d:=by rw [heq,sub_smul];abel
  have hδ:projectionLeading F d (z 0)≠0:=projection_leading_nonzero F d hd (z 0) hs
  unfold secantSigned at hw
  rw [hx0,hb] at hw
  have hh:2*projectionLeading F d (z 0)*(x 3-z 3)=0:=by linear_combination hw
  have h3:x 3=z 3:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 hδ))
  apply hne
  apply sub_eq_zero.mp
  rw [heq,h3,sub_self,zero_smul]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma binary_basis_representation (b u v:Fin 4→K)
    (hb0:b 0=0) (hb3:b 3=0) (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hdet:u 1*v 2-u 2*v 1≠0):
    ∃ a k:K,b=a•u+k•v:=by
  let Δ:=u 1*v 2-u 2*v 1
  let a:K:=(b 1*v 2-b 2*v 1)/Δ
  let k:K:=(u 1*b 2-u 2*b 1)/Δ
  refine ⟨a,k,?_⟩
  funext j
  fin_cases j <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hb0,hb3,hu0,hu3,hv0,hv3]
  · dsimp [a,k,Δ]
    field_simp [hdet,show v 2*u 1-v 1*u 2≠0 by simpa [mul_comm] using hdet]
    ring
  · dsimp [a,k,Δ]
    field_simp [hdet,show v 2*u 1-v 1*u 2≠0 by simpa [mul_comm] using hdet]
    ring

theorem cross_direction_normalize (d e u v:Fin 4→K)
    (hd0:d 0=0) (hd3:d 3=1) (he0:e 0≠0)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hdet:u 1*v 2-u 2*v 1≠0):
    ∃ (xy:K×K) (ν:K),e=e 0•(crossTraceRay u v xy+ν•d):=by
  let f:Fin 4→K:=(e 0)⁻¹•e
  let b:=projectionBase d f-(![1,0,0,0]:Fin 4→K)
  have hf0:f 0=1:=by simp [f,Pi.smul_apply,smul_eq_mul,he0]
  have hb0:b 0=0:=by
    change f 0-f 3*d 0-1=0
    simp [hf0,hd0]
  have hb3:b 3=0:=by
    change projectionBase d f 3-0=0
    rw [(projection_base_identity d f hd3).1,sub_zero]
  obtain ⟨a,k,hb⟩:=binary_basis_representation b u v hb0 hb3 hu0 hu3 hv0 hv3 hdet
  have hrep:projectionBase d f=crossTraceRay u v (a,k):=by
    calc
      _=(![1,0,0,0]:Fin 4→K)+b:=by dsimp [b];abel
      _=crossTraceRay u v (a,k):=by rw [hb];unfold crossTraceRay;abel
  refine ⟨(a,k),f 3,?_⟩
  rw [←hrep,←(projection_base_identity d f hd3).2]
  funext j
  simp [f,Pi.smul_apply,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ he0]

private noncomputable def crossThroughThirdPairs (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)):Finset ((Fin 4→K)×(Fin 4→K)):=by
  classical
  exact (S.product S).filter (fun xy=>secantSigned F d xy.1=secantSigned F d xy.2 ∧
    ∃ (e:Fin 4→K) (t u:K),e 0≠0 ∧ t≠0 ∧ u≠0 ∧ t≠u ∧ xy.1=z+t•e ∧ xy.2=z+u•e)

lemma mem_crossThroughThirdPairs (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)) (xy:(Fin 4→K)×(Fin 4→K)):
    xy∈crossThroughThirdPairs F d z S ↔ xy.1∈S ∧ xy.2∈S ∧ secantSigned F d xy.1=secantSigned F d xy.2 ∧
      ∃ (e:Fin 4→K) (t u:K),e 0≠0 ∧ t≠0 ∧ u≠0 ∧ t≠u ∧ xy.1=z+t•e ∧ xy.2=z+u•e:=by
  classical simp [crossThroughThirdPairs,and_assoc]

lemma mem_actualLinePairs (S:Finset (Fin 4→K)) (z e:Fin 4→K) (R:(Fin 4→K)→(Fin 4→K)→Prop)
    (xy:(Fin 4→K)×(Fin 4→K)):
    xy∈actualLinePairs S z e R ↔ xy.1∈S ∧ xy.2∈S ∧ xy.1≠xy.2 ∧ xy.1≠z ∧ xy.2≠z ∧
      (∃ t:K,xy.1=z+t•e) ∧ (∃ u:K,xy.2=z+u•e) ∧ R xy.1 xy.2:=by
  classical simp [actualLinePairs,and_assoc]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def globalEqualThroughThirdPairs (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)):Finset ((Fin 4→K)×(Fin 4→K)):=by
  classical
  exact (S.product S).filter (fun xy=>secantSigned F d xy.1=secantSigned F d xy.2 ∧
    ∃ (e:Fin 4→K) (t u:K),e≠0 ∧ t≠0 ∧ u≠0 ∧ t≠u ∧ xy.1=z+t•e ∧ xy.2=z+u•e)

lemma mem_globalEqualThroughThirdPairs (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)) (xy:(Fin 4→K)×(Fin 4→K)):
    xy∈globalEqualThroughThirdPairs F d z S ↔ xy.1∈S ∧ xy.2∈S ∧ secantSigned F d xy.1=secantSigned F d xy.2 ∧
      ∃ (e:Fin 4→K) (t u:K),e≠0 ∧ t≠0 ∧ u≠0 ∧ t≠u ∧ xy.1=z+t•e ∧ xy.2=z+u•e:=by
  classical simp [globalEqualThroughThirdPairs,and_assoc]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K I:Type*} [Field K] [Fintype K] [DecidableEq K] [DecidableEq I]

theorem one_direction_neighbor_packing (S T:Finset (Fin 4→K)) (z d:Fin 4→K) (hz:z∈S)
    (hTS:T⊆S) (hzT:z∉T) (hcap:∀ U⊆S,U.card=3→¬Collinear K (U:Set (Fin 4→K)))
    (J:Finset I) (r:I→Fin 4→K) (H:I→K→Prop)
    (hun:∀ j∈J,∀ ν ν':K,H j ν→ H j ν'→ ν=ν')
    (hcover:∀ x∈T,∃ j∈J,∃ ν t:K,H j ν ∧ x=z+t•(r j+ν•d)):
    T.card ≤ J.card:=by
  classical
  let L:=fun j:I=>T.filter fun x=>∃ ν t:K,H j ν ∧ x=z+t•(r j+ν•d)
  have hsub:T⊆J.biUnion L:=by
    intro x hx
    obtain ⟨j,hj,ν,t,hn,hx'⟩:=hcover x hx
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,ν,t,hn,hx'⟩⟩
  have hL(j:I)(hj:j∈J):(L j).card ≤ 1:=by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxT,ν,t,hν,hx'⟩:=mem_filter.mp hx
    obtain ⟨hyT,ν',t',hν',hy'⟩:=mem_filter.mp hy
    have he:=hun j hj ν ν' hν hν'
    rw [←he] at hy'
    by_contra hxy
    have hxz:x≠z:=fun h=>hzT (h ▸ hxT)
    have hyz:y≠z:=fun h=>hzT (h ▸ hyT)
    let U:Finset (Fin 4→K):={z,x,y}
    have hUS:U⊆S:=by
      intro a ha
      simp only [U,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact hz
      · exact hTS hxT
      · exact hTS hyT
    have hUc:U.card=3:=by simp [U,Ne.symm hxz,Ne.symm hyz,hxy]
    apply hcap U hUS hUc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨z,r j+ν•d,?_⟩
    intro a ha
    change a∈U at ha
    simp only [U,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨t,by rw [hx'];simp [vadd_eq_add,add_comm]⟩
    · exact ⟨t',by rw [hy'];simp [vadd_eq_add,add_comm]⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (by
    calc
      _ ≤ ∑ j∈J,1:=sum_le_sum fun j hj=>hL j hj
      _=J.card:=by simp))

private noncomputable def sameSignedInfinityNeighbors (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)):Finset (Fin 4→K):=by
  classical exact S.filter (fun x=>x≠z ∧ x 0=z 0 ∧ secantSigned F d x=secantSigned F d z ∧ eval (x-z) (part F 3)=0)

private noncomputable def sameSignedTangentNeighbors (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)):Finset (Fin 4→K):=by
  classical exact S.filter (fun x=>x≠z ∧ x 0=z 0 ∧ secantSigned F d x=secantSigned F d z ∧
    (line F z (x-z)).coeff 1=0)

lemma mem_sameSignedInfinityNeighbors (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)) (x:Fin 4→K):
    x∈sameSignedInfinityNeighbors F d z S ↔ x∈S ∧ x≠z ∧ x 0=z 0 ∧
      secantSigned F d x=secantSigned F d z ∧ eval (x-z) (part F 3)=0:=by
  classical simp [sameSignedInfinityNeighbors]

lemma mem_sameSignedTangentNeighbors (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)) (x:Fin 4→K):
    x∈sameSignedTangentNeighbors F d z S ↔ x∈S ∧ x≠z ∧ x 0=z 0 ∧
      secantSigned F d x=secantSigned F d z ∧ (line F z (x-z)).coeff 1=0:=by
  classical simp [sameSignedTangentNeighbors]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def equalHeightPairs (F:MvPolynomial (Fin 4) K) (d:Fin 4→K) (S:Finset (Fin 4→K)):
    Finset ((Fin 4→K)×(Fin 4→K)):=by
  classical exact (S.product S).filter fun xy=>secantSigned F d xy.1=secantSigned F d xy.2

private noncomputable def regularEqualHeightPairs (F:MvPolynomial (Fin 4) K) (d:Fin 4→K) (S:Finset (Fin 4→K)):
    Finset ((Fin 4→K)×(Fin 4→K)):=by
  classical
  exact (equalHeightPairs F d S).filter (fun xy=>xy.1≠xy.2 ∧
    eval (xy.2-xy.1) (part F 3)≠0 ∧
    (line F xy.1 (xy.2-xy.1)).coeff 1≠0 ∧
    (line F xy.2 (xy.1-xy.2)).coeff 1≠0)

lemma mem_equalHeightPairs (F:MvPolynomial (Fin 4) K) (d:Fin 4→K) (S:Finset (Fin 4→K))
    (xy:(Fin 4→K)×(Fin 4→K)):
    xy∈equalHeightPairs F d S ↔ xy.1∈S ∧ xy.2∈S ∧ secantSigned F d xy.1=secantSigned F d xy.2:=by
  classical simp [equalHeightPairs,and_assoc]

lemma mem_regularEqualHeightPairs (F:MvPolynomial (Fin 4) K) (d:Fin 4→K) (S:Finset (Fin 4→K))
    (xy:(Fin 4→K)×(Fin 4→K)):
    xy∈regularEqualHeightPairs F d S ↔ xy.1∈S ∧ xy.2∈S ∧
      secantSigned F d xy.1=secantSigned F d xy.2 ∧ xy.1≠xy.2 ∧
      eval (xy.2-xy.1) (part F 3)≠0 ∧
      (line F xy.1 (xy.2-xy.1)).coeff 1≠0 ∧
      (line F xy.2 (xy.1-xy.2)).coeff 1≠0:=by
  classical simp [regularEqualHeightPairs,mem_equalHeightPairs,and_assoc]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8 CR68N10
variable {K E:Type*} [Field K] [Field E] [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]

lemma map_projectionDiscriminant (i:K→+*E) (F:MvPolynomial (Fin 4) K) (d b:Fin 4→K):
    projectionDiscriminant (map i F) (i∘d) (i∘b)=i (projectionDiscriminant F d b):=by
  unfold projectionDiscriminant
  rw [←map_directionalDerivative]
  change eval (i∘b) (map i (directionalDerivative F d))^2-4*projectionLeading (map i F) (i∘d) (i (b 0))*eval (i∘b) (map i F)=_
  rw [map_projectionLeading i F d (b 0)]
  rw [←MvPolynomial.map_eval i b (directionalDerivative F d),←MvPolynomial.map_eval i b F]
  simp only [map_sub,map_mul,map_pow,map_ofNat]

theorem map_level_singular_forward (i:K→+*E) (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (c lam:K) (hq:6 < Fintype.card K) (hE:6 < Fintype.card E)
    (hs:ProjectionLevelSingular F d c lam):
    ProjectionLevelSingular (map i F) (i∘d) (i c) (i lam):=by
  classical
  obtain ⟨u,t,hz,hd0,hd1⟩:=hs
  let x:Fin 4→K:=![u,t,0,0]
  let b:=discriminantPlaneBase c 0 x
  let y:Fin 4→E:=![i u,i t,0,0]
  let b':=discriminantPlaneBase (i c) 0 y
  have hdeg:(map i F).totalDegree ≤ 3:=by
    simpa [MvPolynomial.totalDegree,MvPolynomial.support_map_of_injective F i.injective] using hF
  have hb:i∘b=b':=by
    funext j;fin_cases j <;> simp [b,b',x,y,Function.comp_def,discriminantPlaneBase]
  have hdj(j:Fin 4):i∘planeDirection (0:K) j=planeDirection (0:E) j:=by
    fin_cases j <;> funext k <;> fin_cases k <;> simp [planeDirection,Function.comp_def]
  refine ⟨i u,i t,?_ ,?_ ,?_⟩
  · change eval y (discriminantPlane (map i F) (i∘d) (i c) 0)=i lam
    rw [discriminantPlane_eval _ hdeg,←show b'=discriminantPlaneBase (i c) 0 y from rfl,←hb,map_projectionDiscriminant,
      ←show eval x (discriminantPlane F d c 0)=projectionDiscriminant F d b from discriminantPlane_eval F hF d c 0 x]
    exact congrArg i hz
  · change eval y (pderiv 0 (discriminantPlane (map i F) (i∘d) (i c) 0))=0
    rw [plane_partial_discriminant_coeff _ hdeg _ _ _ y 0 hE,←show b'=discriminantPlaneBase (i c) 0 y from rfl,
      ←hb,←hdj 0,←map_zero i,←map_projectedDiscriminantLine,Polynomial.coeff_map,
      ←show eval x (pderiv 0 (discriminantPlane F d c 0))=
        (projectedDiscriminantLine F d b (planeDirection 0 0) 0).coeff 1 from plane_partial_discriminant_coeff F hF d c 0 x 0 hq]
    rw [hd0,map_zero]
  · change eval y (pderiv 1 (discriminantPlane (map i F) (i∘d) (i c) 0))=0
    rw [plane_partial_discriminant_coeff _ hdeg _ _ _ y 1 hE,←show b'=discriminantPlaneBase (i c) 0 y from rfl,
      ←hb,←hdj 1,←map_zero i,←map_projectedDiscriminantLine,Polynomial.coeff_map,
      ←show eval x (pderiv 1 (discriminantPlane F d c 0))=
        (projectedDiscriminantLine F d b (planeDirection 0 1) 0).coeff 1 from plane_partial_discriminant_coeff F hF d c 0 x 1 hq]
    rw [hd1,map_zero]

theorem good_level_native_smooth (p:ℕ) [Fact p.Prime] (hp:6 < p)
    (F:MvPolynomial (Fin 4) (ZMod p)) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→ZMod p) (c lam:ZMod p) (hs:lam∉badLevelLabels p F d c):
    ¬ProjectionLevelSingular F d c lam:=by
  classical
  intro h
  apply hs
  unfold badLevelLabels
  apply mem_union.mpr;left
  letI : Fintype (GaloisField p 1):=Fintype.ofFinite _
  have hq:6 < Fintype.card (ZMod p):=by rw [ZMod.card];omega
  have hcn:Fintype.card (GaloisField p 1)=p:=by rw [←Nat.card_eq_fintype_card,GaloisField.card p 1 (by decide),pow_one]
  exact mem_filter.mpr ⟨mem_univ _,map_level_singular_forward (canonicalMap p 1) F hF d c lam hq (by rw [hcn];omega) h⟩

theorem critical_and_zero_level_trim :
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime],6 < p→
      ∀ (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
        (∀ w:Fin 4→ZMod p,w 0=0→ w 3=0→ w≠0→ eval w (part F 3)≠0)→
      ∀ d:Fin 4→ZMod p,BaseSingular F d→
      ∀ A:Finset (Fin 4→ZMod p),(∀ x∈A,eval x F=0)→(∀ x∈A,¬SingularTrace F (x 0))→
      ∃ B⊆A,A.card ≤ B.card+C*p^2 ∧
        ∀ x∈B,secantSigned F d x≠0 ∧
          ¬ProjectionLevelSingular F d (x 0) (projectionDiscriminant F d (projectionBase d x)):=by
  classical
  obtain ⟨C,hC⟩:=uniform_critical_level_trim
  refine ⟨C+8,?_⟩
  intro p _ hp F hF han d hd A hz hs
  obtain ⟨S,hSA,hScard,hSgood⟩:=hC p hp F hF han d hd A hz hs
  let B:=S.filter fun x=>secantSigned F d x≠0
  let R:=S.filter fun x=>secantSigned F d x=0
  have hRA:R⊆A:=(filter_subset _ _).trans hSA
  have hq:4 < Fintype.card (ZMod p):=by rw [ZMod.card];omega
  have h4:(4:ZMod p)≠0:=by
    intro h
    have hdvd:p∣4:=(ZMod.natCast_eq_zero_iff 4 p).mp h
    exact (not_le_of_gt (by omega:4 < p)) (Nat.le_of_dvd (by decide:0 < 4) hdvd)
  have hlead:eval (![0,1,0,0]:Fin 4→ZMod p) (part F 3)≠0:=
    han _ (by simp) (by simp) (by intro h;have hh:=congrFun h 1;simp at hh)
  have hr:=projection_discriminant_repertoire_bound F hF d hd hq h4 hlead R
    (fun _=>{0}) 1 (by intro;simp)
    (by intro x hx;have hh:=signed_height_square_discriminant F hF d x hd hq (hz x (hRA hx))
        rw [(mem_filter.mp hx).2,zero_pow (by decide)] at hh
        simpa using hh.symm)
    (fun x hx=>hz x (hRA hx)) (fun x hx=>hs x (hRA hx))
  have he:S.card=B.card+R.card:=by
    simpa [B,R,add_comm] using (card_filter_add_card_filter_not (s:=S) (fun x=>secantSigned F d x=0)).symm
  refine ⟨B,(filter_subset _ _).trans hSA,?_ ,?_⟩
  · rw [ZMod.card] at hr
    calc
      A.card ≤ S.card+C*p^2:=hScard
      _ ≤ B.card+8*p^2+C*p^2:=by rw [he];omega
      _=B.card+(C+8)*p^2:=by ring
  · intro x hx
    exact ⟨(mem_filter.mp hx).2,good_level_native_smooth p hp F hF d _ _ (hSgood x (mem_filter.mp hx).1)⟩

end CR68N14
end

section

namespace CR68N4
variable {K:Type*} [Field K]

private def res23 {R:Type*} [CommRing R] (eta q p s3 s2 s1 s0:R):R:=
  eta^3*s0^2-2*eta^2*p*s0*s2+eta^2*p*s1^2-eta^2*q*s0*s1-
  2*eta*p^2*s1*s3+eta*p^2*s2^2+3*eta*p*q*s0*s3-eta*p*q*s1*s2+
  eta*q^2*s0*s2+p^3*s3^2-p^2*q*s2*s3+p*q^2*s1*s3-q^3*s0*s3

theorem res23_common_root (eta q p s3 s2 s1 s0 ν:K)
    (hA:eta*ν^2+q*ν+p=0)
    (hS:s3*ν^3+s2*ν^2+s1*ν+s0=0):
    res23 eta q p s3 s2 s1 s0=0:=by
  by_cases heta:eta=0
  · subst eta
    have hp:p= -q*ν:=by linear_combination hA
    rw [hp]
    unfold res23
    linear_combination -(q^3*s3)*hS
  · let L:=s3*(q^2-eta*p)-s2*eta*q+s1*eta^2
    let M:=s3*q*p-s2*eta*p+s0*eta^2
    have hLM:L*ν+M=0:=by
      dsimp [L,M]
      linear_combination eta^2*hS-(eta*ν*s3+eta*s2-q*s3)*hA
    have hM:M= -L*ν:=by linear_combination hLM
    have he:eta*(M^2)-q*M*L+p*L^2=0:=by
      rw [hM]
      linear_combination L^2*hA
    have hr:eta^2*res23 eta q p s3 s2 s1 s0=0:=by
      unfold res23
      dsimp [L,M] at he
      linear_combination he
    exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero 2 heta)

private def s3 (δ:K):K:=2*δ^2
private def s2 (δ eta a w0:K):K:=3*δ*a-2*eta*w0
private def s1 (δ eta a B0 C0 w0 q:K):K:=2*δ*B0+a^2-w0*q-2*eta*C0
private def s0 (a B0 C0 q:K):K:=a*B0-C0*q

theorem cross_infinity_scalar (δ η q p a B0 C0 w0 ν t:K)
    (hA:p+q*ν+η*ν^2=0)
    (hW:2*δ*ν+a+(2*η*ν+q)*t=0)
    (hF:(δ*ν^2+a*ν+B0)*t+(C0+w0*ν)=0):
    res23 η q p (s3 δ) (s2 δ η a w0) (s1 δ η a B0 C0 w0 q) (s0 a B0 C0 q)=0:=by
  apply res23_common_root _ _ _ _ _ _ _ ν
  · linear_combination hA
  · unfold s3 s2 s1 s0
    linear_combination (δ*ν^2+a*ν+B0)*hW-(2*η*ν+q)*hF

theorem cross_tangent_scalar (δ η q p a B0 ν t:K)
    (hW:2*δ*ν+a+(2*η*ν+q)*t=0)
    (hF:(p+ν*q+η*ν^2)*t+(δ*ν^2+a*ν+B0)=0):
    (δ*q-η*a)*ν^2+2*(δ*p-η*B0)*ν+a*p-q*B0=0:=by
  linear_combination (p+ν*q+η*ν^2)*hW-(2*η*ν+q)*hF

end CR68N4
end

section

open Polynomial
namespace CR68N4
variable {K:Type*} [Field K]

private structure TopBound (n:ℕ) (f:Polynomial K) (a:K):Prop where
  deg:f.natDegree ≤ n
  coeff:f.coeff n=a

namespace TopBound

theorem of_degree {n:ℕ} {f:Polynomial K} (h:f.natDegree ≤ n):TopBound n f (f.coeff n):=⟨h,rfl⟩
theorem const (a:K):TopBound 0 (C a) a:=⟨by simp,by simp⟩
theorem ofNat (n:ℕ):TopBound 0 (n:Polynomial K) (n:K):=by simpa using (const (n:K))
theorem add {n:ℕ} {f g:Polynomial K} {a b:K} (hf:TopBound n f a) (hg:TopBound n g b):
    TopBound n (f+g) (a+b):=⟨by simpa only [max_self] using natDegree_add_le_of_le hf.deg hg.deg,by rw [coeff_add,hf.coeff,hg.coeff]⟩
theorem sub {n:ℕ} {f g:Polynomial K} {a b:K} (hf:TopBound n f a) (hg:TopBound n g b):
    TopBound n (f-g) (a-b):=⟨by simpa only [max_self] using natDegree_sub_le_of_le hf.deg hg.deg,by rw [coeff_sub,hf.coeff,hg.coeff]⟩
theorem mul {n m:ℕ} {f g:Polynomial K} {a b:K} (hf:TopBound n f a) (hg:TopBound m g b):
    TopBound (n+m) (f*g) (a*b):=⟨natDegree_mul_le_of_le hf.deg hg.deg,
      by rw [coeff_mul_add_eq_of_natDegree_le hf.deg hg.deg,hf.coeff,hg.coeff]⟩
theorem sq {n:ℕ} {f:Polynomial K} {a:K} (hf:TopBound n f a):
    TopBound (2*n) (f^2) (a^2):=by simpa [pow_two,two_mul] using hf.mul hf
theorem cube {n:ℕ} {f:Polynomial K} {a:K} (hf:TopBound n f a):
    TopBound (3*n) (f^3) (a^3):=by rw [show 3*n=n+n+n by omega]; simpa [pow_succ] using (hf.mul hf).mul hf
theorem scale {n:ℕ} {f:Polynomial K} {a:K} (hf:TopBound n f a) (c:K):
    TopBound n (C c*f) (c*a):=by simpa using (const c).mul hf
theorem pad {n m:ℕ} {f:Polynomial K} {a:K} (hf:TopBound n f a) (h:n < m):
    TopBound m f 0:=⟨hf.deg.trans h.le,coeff_eq_zero_of_natDegree_lt (hf.deg.trans_lt h)⟩

end TopBound

theorem resultant_top_bound (eta s3:K)
    (q p s2 s1 s0:Polynomial K) (qT pT s2T s1T s0T:K)
    (hq:TopBound 2 q qT) (hp:TopBound 3 p pT) (h2:TopBound 1 s2 s2T)
    (h1:TopBound 2 s1 s1T) (h0:TopBound 3 s0 s0T):
    TopBound 9 (res23 (C eta) q p (C s3) s2 s1 s0)
      (pT^3*s3^2-pT^2*qT*s2T*s3+pT*qT^2*s1T*s3-qT^3*s0T*s3):=by
  let e:=TopBound.const eta
  let c:=TopBound.const s3
  let two:=TopBound.ofNat (K:=K) 2
  let three:=TopBound.ofNat (K:=K) 3
  have hA:=((e.cube).mul h0.sq).pad (show 6 < 9 by decide)
  have hB:=((((two.mul e.sq).mul hp).mul h0).mul h2).pad (show 7 < 9 by decide)
  have hC:=((e.sq.mul hp).mul h1.sq).pad (show 7 < 9 by decide)
  have hD:=(((e.sq.mul hq).mul h0).mul h1).pad (show 7 < 9 by decide)
  have hE:=((((two.mul e).mul hp.sq).mul h1).mul c).pad (show 8 < 9 by decide)
  have hF:=((e.mul hp.sq).mul h2.sq).pad (show 8 < 9 by decide)
  have hG:=(((((three.mul e).mul hp).mul hq).mul h0).mul c).pad (show 8 < 9 by decide)
  have hH:=((((e.mul hp).mul hq).mul h1).mul h2).pad (show 8 < 9 by decide)
  have hI:=(((e.mul hq.sq).mul h0).mul h2).pad (show 8 < 9 by decide)
  have hJ:=hp.cube.mul c.sq
  have hK:=(((hp.sq.mul hq).mul h2).mul c)
  have hL:=(((hp.mul hq.sq).mul h1).mul c)
  have hM:=((hq.cube.mul h0).mul c)
  have hh:=(((((((((((hA.sub hB).add hC).sub hD).sub hE).add hF).add hG).sub hH).add hI).add hJ).sub hK).add hL).sub hM
  simpa [res23,e,c,two,three] using hh

end CR68N4
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma slopeCoeffOne_top (G:MvPolynomial (Fin 4) K) (b u v:Fin 4→K):
    TopBound 1 (slopeCoeffOnePoly G b u v) ((line G b v).coeff 1):=
  ⟨slopeCoeffOnePoly_degree G b u v,by simp [slopeCoeffOnePoly]⟩

lemma slopeTopQ_top (F:MvPolynomial (Fin 4) K) (d u v:Fin 4→K):
    TopBound 2 (slopeTopQPoly F d u v) (projectionCoefficientTop F d v):=
  ⟨line_part_degree _ _ _ 2,line_part_top _ _ _ 2⟩

lemma slopeTopP_top (F:MvPolynomial (Fin 4) K) (u v:Fin 4→K):
    TopBound 3 (slopeTopPPoly F u v) (eval v (part F 3)):=
  ⟨line_part_degree _ _ _ 3,line_part_top _ _ _ 3⟩

lemma slopeF2_top (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (b u v:Fin 4→K) (hq:4 < Fintype.card K):
    TopBound 2 (slopeF2Poly F b u v) ((line F b v).coeff 2):=by
  let G:=part F 2+directionalDerivative (part F 3) b
  have hdir:(directionalDerivative (part F 3) b).IsHomogeneous 2:=by
    unfold directionalDerivative
    apply IsHomogeneous.sum
    intro j hj
    exact ((part_homogeneous F 3).pderiv (i:=j)).C_mul _
  have hG:G.IsHomogeneous 2:=(part_homogeneous F 2).add hdir
  refine ⟨slopeF2Poly_degree F b u v,?_⟩
  change (line G u v).coeff 2=_
  rw [line_coeff_general G u v 2 hG.totalDegree_le,show homogeneousComponent 2 G=G from homogeneousComponent_eq_self hG,
    affine_line_coeff_two F hF b v hq]
  simp [G,directionalDerivative]

 end CR68N14
end

section

open Polynomial
namespace CR68N4
variable {K:Type*} [Field K]

private def tangentTop (δ h w q p q1 p2 p1:K):K:=
  let n:= -w⁻¹*(p1+h*q1)
  δ*q*n^2+2*δ*p*n+q1*p-q*(p2+h*q)

private def infinityTop (δ h w q p q1 p2 p1:K):K:=
  ((p2+h*q)*q^2-q1*p*q+δ*p^2)*(q1*q-2*δ*p)-((p1+h*q1)*q-w*p)*q^3

private noncomputable def crossTangentPoly (δ eta h w:K) (q p q1 p2 p1:Polynomial K):Polynomial K:=
  let a:=q1+C (2*eta*h)
  let B0:=p2+C h*q
  let C0:=p1+C h*q1+C (eta*h^2)
  let n:=C (-w⁻¹)*C0
  (C δ*q-C eta*a)*n^2+C (2:K)*((C δ*p-C eta*B0)*n)+a*p-q*B0

private noncomputable def crossInfinityPoly (δ eta h w:K) (q p q1 p2 p1:Polynomial K):Polynomial K:=
  let a:=q1+C (2*eta*h)
  let B0:=p2+C h*q
  let C0:=p1+C h*q1+C (eta*h^2)
  let s3:=C (2*δ^2)
  let s2:=C (3*δ)*a-C (2*eta*w)
  let s1:=C (2*δ)*B0+a^2-C w*q-C (2*eta)*C0
  let s0:=a*B0-C0*q
  res23 (C eta) q p s3 s2 s1 s0

theorem crossTangent_top (δ eta h w qT pT q1T p2T p1T:K) (q p q1 p2 p1:Polynomial K)
    (hq:TopBound 2 q qT) (hp:TopBound 3 p pT) (hq1:TopBound 1 q1 q1T)
    (hp2:TopBound 2 p2 p2T) (hp1:TopBound 1 p1 p1T):
    TopBound 4 (crossTangentPoly δ eta h w q p q1 p2 p1)
      (tangentTop δ h w qT pT q1T p2T p1T):=by
  let a:=q1+C (2*eta*h)
  let B0:=p2+C h*q
  let C0:=p1+C h*q1+C (eta*h^2)
  let n:=C (-w⁻¹)*C0
  have ha:TopBound 1 a q1T:=by
    simpa [a] using hq1.add ((TopBound.const (2*eta*h)).pad (show 0 < 1 by decide))
  have hB:TopBound 2 B0 (p2T+h*qT):=hp2.add (hq.scale h)
  have hC:TopBound 1 C0 (p1T+h*q1T):=by
    simpa only [C0,add_zero] using (hp1.add (hq1.scale h)).add ((TopBound.const (eta*h^2)).pad (show 0 < 1 by decide))
  have hn:TopBound 1 n (-w⁻¹*(p1T+h*q1T)):=hC.scale _
  have hA:=((hq.scale δ).sub ((ha.scale eta).pad (show 1 < 2 by decide))).mul hn.sq
  have hD:=(((hp.scale δ).sub ((hB.scale eta).pad (show 2 < 3 by decide))).mul hn).scale 2
  have hh:=((hA.add hD).add (ha.mul hp)).sub (hq.mul hB)
  convert hh using 1 <;> simp [crossTangentPoly,tangentTop,a,B0,C0,n] <;> ring

theorem crossInfinity_top (δ eta h w qT pT q1T p2T p1T:K) (q p q1 p2 p1:Polynomial K)
    (hq:TopBound 2 q qT) (hp:TopBound 3 p pT) (hq1:TopBound 1 q1 q1T)
    (hp2:TopBound 2 p2 p2T) (hp1:TopBound 1 p1 p1T):
    TopBound 9 (crossInfinityPoly δ eta h w q p q1 p2 p1)
      (-(2*δ^2)*infinityTop δ h w qT pT q1T p2T p1T):=by
  let a:=q1+C (2*eta*h)
  let B0:=p2+C h*q
  let C0:=p1+C h*q1+C (eta*h^2)
  have ha:TopBound 1 a q1T:=by
    simpa [a] using hq1.add ((TopBound.const (2*eta*h)).pad (show 0 < 1 by decide))
  have hB:TopBound 2 B0 (p2T+h*qT):=hp2.add (hq.scale h)
  have hC:TopBound 1 C0 (p1T+h*q1T):=by
    simpa only [C0,add_zero] using (hp1.add (hq1.scale h)).add ((TopBound.const (eta*h^2)).pad (show 0 < 1 by decide))
  let S2:=C (3*δ)*a-C (2*eta*w)
  let S1:=C (2*δ)*B0+a^2-C w*q-C (2*eta)*C0
  let S0:=a*B0-C0*q
  have h2:TopBound 1 S2 (3*δ*q1T):=by
    simpa [S2] using (ha.scale (3*δ)).sub ((TopBound.const (2*eta*w)).pad (show 0 < 1 by decide))
  have h1:TopBound 2 S1 (2*δ*(p2T+h*qT)+q1T^2-w*qT):=by
    simpa [S1] using (((hB.scale (2*δ)).add ha.sq).sub (hq.scale w)).sub ((hC.scale (2*eta)).pad (show 1 < 2 by decide))
  have h0:TopBound 3 S0 (q1T*(p2T+h*qT)-(p1T+h*q1T)*qT):=(ha.mul hB).sub (hC.mul hq)
  have hh:=resultant_top_bound eta (2*δ^2) q p S2 S1 S0 _ _ _ _ _ hq hp h2 h1 h0
  refine ⟨hh.deg,?_⟩
  change (res23 (C eta) q p (C (2*δ^2)) S2 S1 S0).coeff 9=_
  rw [hh.coeff]
  unfold infinityTop
  ring

end CR68N4
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N5 CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def tangentTopAt (F:MvPolynomial (Fin 4) K) (d z r:Fin 4→K):K:=
  let b:=projectionBase d z
  let Q:=line (directionalDerivative F d) b r
  let P:=line F b r
  tangentTop (projectionLeading F d (z 0)) (z 3) (secantSigned F d z)
    (Q.coeff 2) (P.coeff 3) (Q.coeff 1) (P.coeff 2) (P.coeff 1)

private noncomputable def infinityTopAt (F:MvPolynomial (Fin 4) K) (d z r:Fin 4→K):K:=
  let b:=projectionBase d z
  let Q:=line (directionalDerivative F d) b r
  let P:=line F b r
  infinityTop (projectionLeading F d (z 0)) (z 3) (secantSigned F d z)
    (Q.coeff 2) (P.coeff 3) (Q.coeff 1) (P.coeff 2) (P.coeff 1)

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cross_secant_line_coefficients (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (ν:K):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let η:=projectionLeadingSlope F d r
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let A:=P.coeff 3+ν*Q.coeff 2+η*ν^2
    let B:=P.coeff 2+δ*ν^2+ν*(Q.coeff 1+2*η*z 3)+z 3*Q.coeff 2
    let C:=P.coeff 1+2*δ*z 3*ν+η*(z 3)^2+z 3*Q.coeff 1+ν*Q.coeff 0
    line F z (r+ν•d)=Polynomial.C A*Polynomial.X^3+Polynomial.C B*Polynomial.X^2+
      Polynomial.C C*Polynomial.X+Polynomial.C (eval z F):=by
  intro b δ η Q P A B C
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
  · intro t
    simp only [id_eq,eval_line,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    exact cross_secant_carrier_cubic F hF d z r hd hr3 hq ν t
  · have hD:(Polynomial.C A*Polynomial.X^3+Polynomial.C B*Polynomial.X^2+
          Polynomial.C C*Polynomial.X+Polynomial.C (eval z F)).natDegree ≤ 3:=by
      apply Polynomial.natDegree_add_le_of_degree_le
      · apply Polynomial.natDegree_add_le_of_degree_le
        · apply Polynomial.natDegree_add_le_of_degree_le
          · exact (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_pow_le 3)
          · exact (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_X_pow_le 2).trans (by decide))
        · exact (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_le.trans (by decide))
      · simp
    exact max_lt ((line_degree_general F z (r+ν•d) 3 hF).trans_lt (by omega)) (hD.trans_lt (by omega))

theorem cross_secant_leading_coeff (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (ν:K):
    let b:=projectionBase d z
    let η:=projectionLeadingSlope F d r
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    eval (r+ν•d) (part F 3)=P.coeff 3+ν*Q.coeff 2+η*ν^2:=by
  intro b η Q P
  rw [←show (line F z (r+ν•d)).coeff 3=eval (r+ν•d) (part F 3) from line_coeff_general F z _ 3 hF,
    cross_secant_line_coefficients F hF d z r hd hr3 hq ν]
  simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]
  norm_num
  rfl

theorem cross_secant_tangent_coeff (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (ν:K):
    let b:=projectionBase d z
    let η:=projectionLeadingSlope F d r
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    (line F z (r+ν•d)).coeff 1=P.coeff 1+η*(z 3)^2+z 3*Q.coeff 1+ν*secantSigned F d z:=by
  intro b η Q P
  have hQ0:Q.coeff 0=eval b (directionalDerivative F d):=by rw [Polynomial.coeff_zero_eq_eval_zero];simp [Q,eval_line]
  rw [cross_secant_line_coefficients F hF d z r hd hr3 hq ν]
  simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]
  norm_num
  rw [show (line (directionalDerivative F d) (projectionBase d z) r).coeff 0=Q.coeff 0 from rfl,hQ0]
  unfold secantSigned
  ring

theorem cross_tangent_equal_scalar (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (hz:eval z F=0) (ν t:K) (ht:t≠0)
    (hL:(line F z (r+ν•d)).coeff 1=0)
    (hFt:eval (z+t•(r+ν•d)) F=0)
    (hW:secantSigned F d (z+t•(r+ν•d))=secantSigned F d z):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let η:=projectionLeadingSlope F d r
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let a:=Q.coeff 1+2*η*z 3
    let B0:=P.coeff 2+z 3*Q.coeff 2
    (δ*Q.coeff 2-η*a)*ν^2+2*(δ*P.coeff 3-η*B0)*ν+a*P.coeff 3-Q.coeff 2*B0=0:=by
  intro b δ η Q P a B0
  have hQ0:Q.coeff 0=eval b (directionalDerivative F d):=by rw [Polynomial.coeff_zero_eq_eval_zero];simp [Q,eval_line]
  have hW0:secantSigned F d z=2*δ*z 3+Q.coeff 0:=by rw [hQ0];rfl
  rw [cross_secant_tangent_coeff F hF d z r hd hr3 hq ν,hW0] at hL
  change P.coeff 1+η*(z 3)^2+z 3*Q.coeff 1+ν*(2*δ*z 3+Q.coeff 0)=0 at hL
  have hC:P.coeff 1+2*δ*z 3*ν+η*(z 3)^2+z 3*Q.coeff 1+ν*Q.coeff 0=0:=by linear_combination hL
  rw [cross_secant_carrier_cubic F hF d z r hd hr3 hq ν t,hz] at hFt
  change (P.coeff 3+ν*Q.coeff 2+η*ν^2)*t^3+
      (P.coeff 2+δ*ν^2+ν*(Q.coeff 1+2*η*z 3)+z 3*Q.coeff 2)*t^2+
      (P.coeff 1+2*δ*z 3*ν+η*(z 3)^2+z 3*Q.coeff 1+ν*Q.coeff 0)*t+0=0 at hFt
  rw [hC,zero_mul,add_zero,add_zero] at hFt
  have hF':(P.coeff 3+ν*Q.coeff 2+η*ν^2)*t+(δ*ν^2+a*ν+B0)=0:=by
    have hh:t^2*((P.coeff 3+ν*Q.coeff 2+η*ν^2)*t+(δ*ν^2+a*ν+B0))=0:=by dsimp [a,B0];linear_combination hFt
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 ht)
  rw [cross_secant_signed_quadratic F hF d z r hd hr3 ν t] at hW
  have hW':2*δ*ν+a+(2*η*ν+Q.coeff 2)*t=0:=by
    have hh:t*(2*δ*ν+a+(2*η*ν+Q.coeff 2)*t)=0:=by dsimp [a];linear_combination hW
    exact (mul_eq_zero.mp hh).resolve_left ht
  exact cross_tangent_scalar δ η (Q.coeff 2) (P.coeff 3) a B0 ν t hW' hF'

theorem cross_infinity_equal_scalar (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (hz:eval z F=0) (ν t:K) (ht:t≠0)
    (hA:eval (r+ν•d) (part F 3)=0)
    (hFt:eval (z+t•(r+ν•d)) F=0)
    (hW:secantSigned F d (z+t•(r+ν•d))=secantSigned F d z):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let η:=projectionLeadingSlope F d r
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let a:=Q.coeff 1+2*η*z 3
    let B0:=P.coeff 2+z 3*Q.coeff 2
    let C0:=P.coeff 1+z 3*Q.coeff 1+η*(z 3)^2
    let w0:=secantSigned F d z
    res23 η (Q.coeff 2) (P.coeff 3) (s3 δ) (s2 δ η a w0) (s1 δ η a B0 C0 w0 (Q.coeff 2)) (s0 a B0 C0 (Q.coeff 2))=0 ∧
    s3 δ*ν^3+s2 δ η a w0*ν^2+s1 δ η a B0 C0 w0 (Q.coeff 2)*ν+s0 a B0 C0 (Q.coeff 2)=0:=by
  intro b δ η Q P a B0 C0 w0
  have hQ0:Q.coeff 0=eval b (directionalDerivative F d):=by rw [Polynomial.coeff_zero_eq_eval_zero];simp [Q,eval_line]
  have hW0:w0=2*δ*z 3+Q.coeff 0:=by rw [hQ0];rfl
  rw [cross_secant_leading_coeff F hF d z r hd hr3 hq ν] at hA
  change P.coeff 3+ν*Q.coeff 2+η*ν^2=0 at hA
  rw [cross_secant_carrier_cubic F hF d z r hd hr3 hq ν t,hz] at hFt
  change (P.coeff 3+ν*Q.coeff 2+η*ν^2)*t^3+
      (P.coeff 2+δ*ν^2+ν*(Q.coeff 1+2*η*z 3)+z 3*Q.coeff 2)*t^2+
      (P.coeff 1+2*δ*z 3*ν+η*(z 3)^2+z 3*Q.coeff 1+ν*Q.coeff 0)*t+0=0 at hFt
  rw [hA,zero_mul,zero_add,add_zero] at hFt
  have hF':(δ*ν^2+a*ν+B0)*t+(C0+w0*ν)=0:=by
    have hh:t*((δ*ν^2+a*ν+B0)*t+(C0+w0*ν))=0:=by rw [hW0];dsimp [a,B0,C0];linear_combination hFt
    exact (mul_eq_zero.mp hh).resolve_left ht
  rw [cross_secant_signed_quadratic F hF d z r hd hr3 ν t] at hW
  have hW':2*δ*ν+a+(2*η*ν+Q.coeff 2)*t=0:=by
    have hh:t*(2*δ*ν+a+(2*η*ν+Q.coeff 2)*t)=0:=by dsimp [a];linear_combination hW
    exact (mul_eq_zero.mp hh).resolve_left ht
  refine ⟨cross_infinity_scalar δ η (Q.coeff 2) (P.coeff 3) a B0 C0 w0 ν t (by simpa [mul_comm] using hA) hW' hF',?_⟩
  unfold s3 s2 s1 s0
  linear_combination (δ*ν^2+a*ν+B0)*hW'-(2*η*ν+Q.coeff 2)*hF'

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def crossBadTangentY (F:MvPolynomial (Fin 4) K) (d z u v:Fin 4→K) (x:K):Finset K:=by
  classical
  exact univ.filter (fun y=>∃ ν t:K,t≠0 ∧
    (line F z (crossTraceRay u v (x,y)+ν•d)).coeff 1=0 ∧
    eval (z+t•(crossTraceRay u v (x,y)+ν•d)) F=0 ∧
    secantSigned F d (z+t•(crossTraceRay u v (x,y)+ν•d))=secantSigned F d z)

private noncomputable def crossBadInfinityY (F:MvPolynomial (Fin 4) K) (d z u v:Fin 4→K) (x:K):Finset K:=by
  classical
  exact univ.filter (fun y=>∃ ν t:K,t≠0 ∧
    eval (crossTraceRay u v (x,y)+ν•d) (part F 3)=0 ∧
    eval (z+t•(crossTraceRay u v (x,y)+ν•d)) F=0 ∧
    secantSigned F d (z+t•(crossTraceRay u v (x,y)+ν•d))=secantSigned F d z)

lemma mem_crossBadTangentY (F:MvPolynomial (Fin 4) K) (d z u v:Fin 4→K) (x y:K):
    y∈crossBadTangentY F d z u v x ↔ ∃ ν t:K,t≠0 ∧
    (line F z (crossTraceRay u v (x,y)+ν•d)).coeff 1=0 ∧
    eval (z+t•(crossTraceRay u v (x,y)+ν•d)) F=0 ∧
    secantSigned F d (z+t•(crossTraceRay u v (x,y)+ν•d))=secantSigned F d z:=by
  classical simp [crossBadTangentY]

lemma mem_crossBadInfinityY (F:MvPolynomial (Fin 4) K) (d z u v:Fin 4→K) (x y:K):
    y∈crossBadInfinityY F d z u v x ↔ ∃ ν t:K,t≠0 ∧
    eval (crossTraceRay u v (x,y)+ν•d) (part F 3)=0 ∧
    eval (z+t•(crossTraceRay u v (x,y)+ν•d)) F=0 ∧
    secantSigned F d (z+t•(crossTraceRay u v (x,y)+ν•d))=secantSigned F d z:=by
  classical simp [crossBadInfinityY]

theorem cross_tangent_y_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0) (hw:secantSigned F d z≠0)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hv:tangentTopAt F d z v≠0) (x:K):
    (crossBadTangentY F d z u v x).card ≤ 4:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let η:=eval d (pderiv 0 (part F 3))
  let w:=secantSigned F d z
  let r0:Fin 4→K:=![1,0,0,0]+x•u
  let q:=slopeTopQPoly F d r0 v
  let p:=slopeTopPPoly F r0 v
  let q1:=slopeCoeffOnePoly (directionalDerivative F d) b r0 v
  let p2:=slopeF2Poly F b r0 v
  let p1:=slopeCoeffOnePoly F b r0 v
  let R:=crossTangentPoly δ η (z 3) w q p q1 p2 p1
  have hR:TopBound 4 R (tangentTopAt F d z v):=by
    have hh:=crossTangent_top δ η (z 3) w _ _ _ _ _ q p q1 p2 p1
      (slopeTopQ_top F d r0 v) (slopeTopP_top F r0 v) (slopeCoeffOne_top _ b r0 v)
        (slopeF2_top F hF b r0 v hq) (slopeCoeffOne_top F b r0 v)
    unfold tangentTopAt
    have hp3:(line F b v).coeff 3=eval v (part F 3):=line_coeff_general F b v 3 hF
    rw [←projection_coefficient_top_identity F hF d b v,←hp3] at hh
    exact hh
  have hRn:R≠0:=by intro h;apply hv;have hh:=hR.coeff;rw [h,Polynomial.coeff_zero] at hh;exact hh.symm
  have hsub:crossBadTangentY F d z u v x⊆R.roots.toFinset:=by
    intro y hy
    obtain ⟨ν,t,ht,hL,hFt,hW⟩:=(mem_crossBadTangentY F d z u v x y).mp hy
    let r:=crossTraceRay u v (x,y)
    have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)
    have hη:projectionLeadingSlope F d r=η:=by unfold projectionLeadingSlope;change crossTraceRay u v (x,y) 0*eval d (pderiv 0 (part F 3))=η;rw [hr.1];simp [η]
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    have he:r0+y•v=r:=rfl
    have hL':P.coeff 1+η*(z 3)^2+z 3*Q.coeff 1+ν*w=0:=by
      rw [cross_secant_tangent_coeff F hF d z r hd hr.2 hq ν,hη] at hL
      exact hL
    have hν:ν= -w⁻¹*(P.coeff 1+z 3*Q.coeff 1+η*(z 3)^2):=by
      have hw':w≠0:=hw
      field_simp [hw']
      linear_combination hL'
    have hrel:=cross_tangent_equal_scalar F hF d z r hd hr.2 hq hz ν t ht hL hFt hW
    change (δ*Q.coeff 2-projectionLeadingSlope F d r*(Q.coeff 1+2*projectionLeadingSlope F d r*z 3))*ν^2+
      2*(δ*P.coeff 3-projectionLeadingSlope F d r*(P.coeff 2+z 3*Q.coeff 2))*ν+
      (Q.coeff 1+2*projectionLeadingSlope F d r*z 3)*P.coeff 3-Q.coeff 2*(P.coeff 2+z 3*Q.coeff 2)=0 at hrel
    rw [hη,hν] at hrel
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hRn,Polynomial.IsRoot.def]
    change R.eval y=0
    simp only [R,crossTangentPoly,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_ofNat]
    rw [show q.eval y=Q.coeff 2 from (slopeTopQPoly_eval F hF d b r0 v y).trans (by rw [he]),
      show p.eval y=P.coeff 3 from (slopeTopPPoly_eval F hF b r0 v y).trans (by rw [he]),
      show q1.eval y=Q.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he]),
      show p2.eval y=P.coeff 2 from (slopeF2Poly_eval F hF b r0 v hq y).trans (by rw [he]),
      show p1.eval y=P.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he])]
    simpa [mul_assoc] using hrel
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hR.deg))

lemma map_res23 {R S:Type*} [CommRing R] [CommRing S] (i:R→+*S)
    (eta q p s3 s2 s1 s0:R):
    i (res23 eta q p s3 s2 s1 s0)=res23 (i eta) (i q) (i p) (i s3) (i s2) (i s1) (i s0):=by
  simp only [res23,map_add,map_sub,map_mul,map_pow,map_ofNat]

theorem cross_infinity_y_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K) (h2:(2:K)≠0)
    (hz:eval z F=0) (hs:¬SingularTrace F (z 0))
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hv:infinityTopAt F d z v≠0) (x:K):
    (crossBadInfinityY F d z u v x).card ≤ 9:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let η:=eval d (pderiv 0 (part F 3))
  let w:=secantSigned F d z
  let r0:Fin 4→K:=![1,0,0,0]+x•u
  let q:=slopeTopQPoly F d r0 v
  let p:=slopeTopPPoly F r0 v
  let q1:=slopeCoeffOnePoly (directionalDerivative F d) b r0 v
  let p2:=slopeF2Poly F b r0 v
  let p1:=slopeCoeffOnePoly F b r0 v
  let R:=crossInfinityPoly δ η (z 3) w q p q1 p2 p1
  have hδ:δ≠0:=projection_leading_nonzero F d hd (z 0) hs
  have hR:TopBound 9 R (-(2*δ^2)*infinityTopAt F d z v):=by
    have hh:=crossInfinity_top δ η (z 3) w _ _ _ _ _ q p q1 p2 p1
      (slopeTopQ_top F d r0 v) (slopeTopP_top F r0 v) (slopeCoeffOne_top _ b r0 v)
        (slopeF2_top F hF b r0 v hq) (slopeCoeffOne_top F b r0 v)
    unfold infinityTopAt
    have hp3:(line F b v).coeff 3=eval v (part F 3):=line_coeff_general F b v 3 hF
    rw [←projection_coefficient_top_identity F hF d b v,←hp3] at hh
    exact hh
  have hRn:R≠0:=by
    intro h
    have hh:=hR.coeff
    rw [h,Polynomial.coeff_zero] at hh
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2 (pow_ne_zero _ hδ))) hv hh.symm
  have hsub:crossBadInfinityY F d z u v x⊆R.roots.toFinset:=by
    intro y hy
    obtain ⟨ν,t,ht,hA,hFt,hW⟩:=(mem_crossBadInfinityY F d z u v x y).mp hy
    let r:=crossTraceRay u v (x,y)
    have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)
    have hη:projectionLeadingSlope F d r=η:=by unfold projectionLeadingSlope;change crossTraceRay u v (x,y) 0*eval d (pderiv 0 (part F 3))=η;rw [hr.1];simp [η]
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    have he:r0+y•v=r:=rfl
    have hrel:=(cross_infinity_equal_scalar F hF d z r hd hr.2 hq hz ν t ht hA hFt hW).1
    change res23 (projectionLeadingSlope F d r) (Q.coeff 2) (P.coeff 3) (s3 δ)
      (s2 δ (projectionLeadingSlope F d r) (Q.coeff 1+2*projectionLeadingSlope F d r*z 3) w)
      (s1 δ (projectionLeadingSlope F d r) (Q.coeff 1+2*projectionLeadingSlope F d r*z 3)
        (P.coeff 2+z 3*Q.coeff 2) (P.coeff 1+z 3*Q.coeff 1+projectionLeadingSlope F d r*(z 3)^2) w (Q.coeff 2))
      (s0 (Q.coeff 1+2*projectionLeadingSlope F d r*z 3) (P.coeff 2+z 3*Q.coeff 2)
        (P.coeff 1+z 3*Q.coeff 1+projectionLeadingSlope F d r*(z 3)^2) (Q.coeff 2))=0 at hrel
    rw [hη] at hrel
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hRn,Polynomial.IsRoot.def]
    change R.eval y=0
    unfold R crossInfinityPoly
    change (Polynomial.evalRingHom y) (res23 _ _ _ _ _ _ _)=0
    rw [map_res23]
    simp only [Polynomial.coe_evalRingHom,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow]
    rw [show q.eval y=Q.coeff 2 from (slopeTopQPoly_eval F hF d b r0 v y).trans (by rw [he]),
      show p.eval y=P.coeff 3 from (slopeTopPPoly_eval F hF b r0 v y).trans (by rw [he]),
      show q1.eval y=Q.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he]),
      show p2.eval y=P.coeff 2 from (slopeF2Poly_eval F hF b r0 v hq y).trans (by rw [he]),
      show p1.eval y=P.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he])]
    exact hrel
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hR.deg))

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def crossBadInfinityHeights (F:MvPolynomial (Fin 4) K) (d z r:Fin 4→K):Finset K:=by
  classical
  exact univ.filter (fun ν=>∃ t:K,t≠0 ∧ eval (r+ν•d) (part F 3)=0 ∧
    eval (z+t•(r+ν•d)) F=0 ∧ secantSigned F d (z+t•(r+ν•d))=secantSigned F d z)

lemma mem_crossBadInfinityHeights (F:MvPolynomial (Fin 4) K) (d z r:Fin 4→K) (ν:K):
    ν∈crossBadInfinityHeights F d z r ↔ ∃ t:K,t≠0 ∧ eval (r+ν•d) (part F 3)=0 ∧
    eval (z+t•(r+ν•d)) F=0 ∧ secantSigned F d (z+t•(r+ν•d))=secantSigned F d z:=by
  classical simp [crossBadInfinityHeights]

theorem cross_bad_infinity_height_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0)
    (hq:4 < Fintype.card K) (h2:(2:K)≠0) (hs:¬SingularTrace F (z 0)) (hz:eval z F=0):
    (crossBadInfinityHeights F d z r).card ≤ 3:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let η:=projectionLeadingSlope F d r
  let Q:=line (directionalDerivative F d) b r
  let P:=line F b r
  let a:=Q.coeff 1+2*η*z 3
  let B0:=P.coeff 2+z 3*Q.coeff 2
  let C0:=P.coeff 1+z 3*Q.coeff 1+η*(z 3)^2
  let w0:=secantSigned F d z
  let D:=Polynomial.C (s3 δ)*Polynomial.X^3+Polynomial.C (s2 δ η a w0)*Polynomial.X^2+
    Polynomial.C (s1 δ η a B0 C0 w0 (Q.coeff 2))*Polynomial.X+Polynomial.C (s0 a B0 C0 (Q.coeff 2))
  have hδ:δ≠0:=projection_leading_nonzero F d hd (z 0) hs
  have hD3:D.coeff 3=2*δ^2:=by
    simp only [D,s3,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C]
    norm_num
  have hDn:D≠0:=by
    intro hz
    rw [hz,Polynomial.coeff_zero] at hD3
    exact mul_ne_zero h2 (pow_ne_zero _ hδ) hD3.symm
  have hDdeg:D.natDegree ≤ 3:=by
    unfold D
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · apply Polynomial.natDegree_add_le_of_degree_le
        · exact (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_pow_le 3)
        · exact (Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_X_pow_le 2).trans (by decide))
      · exact (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_le.trans (by decide))
    · simp
  have hsub:crossBadInfinityHeights F d z r⊆D.roots.toFinset:=by
    intro ν hν
    obtain ⟨t,ht,hA,hFt,hW⟩:=(mem_crossBadInfinityHeights F d z r ν).mp hν
    have hrel:=(cross_infinity_equal_scalar F hF d z r hd hr3 hq hz ν t ht hA hFt hW).2
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hDn,Polynomial.IsRoot.def]
    change D.eval ν=0
    simpa only [D,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X] using hrel
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' D).trans hDdeg))

private noncomputable def crossBadTangentProj (F:MvPolynomial (Fin 4) K) (d z u v:Fin 4→K):Finset (K×K):=by
  classical exact (univ:Finset K).biUnion fun x=>(crossBadTangentY F d z u v x).image fun y=>(x,y)
private noncomputable def crossBadInfinityProj (F:MvPolynomial (Fin 4) K) (d z u v:Fin 4→K):Finset (K×K):=by
  classical exact (univ:Finset K).biUnion fun x=>(crossBadInfinityY F d z u v x).image fun y=>(x,y)

private noncomputable def crossBadInfinityDir (F:MvPolynomial (Fin 4) K) (d z u v:Fin 4→K):Finset ((K×K)×K):=by
  classical
  exact (crossBadInfinityProj F d z u v).biUnion fun xy=>
    (crossBadInfinityHeights F d z (crossTraceRay u v xy)).image (fun ν=>(xy,ν))

theorem cross_bad_direction_packing (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K) (h2:(2:K)≠0)
    (hz:eval z F=0) (hs:¬SingularTrace F (z 0)) (hw:secantSigned F d z≠0)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hT:tangentTopAt F d z v≠0) (hI:infinityTopAt F d z v≠0):
    (crossBadTangentProj F d z u v).card ≤ 4*Fintype.card K ∧
      (crossBadInfinityDir F d z u v).card ≤ 27*Fintype.card K:=by
  classical
  constructor
  · unfold crossBadTangentProj
    calc
      _ ≤ ∑ x:K,((crossBadTangentY F d z u v x).image fun y=>(x,y)).card:=card_biUnion_le
      _ ≤ ∑ x:K,4:=sum_le_sum fun x _=>card_image_le.trans (cross_tangent_y_count F hF d z u v hd hq hz hw hu0 hu3 hv0 hv3 hT x)
      _=4*Fintype.card K:=by simp [mul_comm]
  · have hP:(crossBadInfinityProj F d z u v).card ≤ 9*Fintype.card K:=by
      unfold crossBadInfinityProj
      calc
        _ ≤ ∑ x:K,((crossBadInfinityY F d z u v x).image fun y=>(x,y)).card:=card_biUnion_le
        _ ≤ ∑ x:K,9:=sum_le_sum fun x _=>card_image_le.trans (cross_infinity_y_count F hF d z u v hd hq h2 hz hs hu0 hu3 hv0 hv3 hI x)
        _=9*Fintype.card K:=by simp [mul_comm]
    unfold crossBadInfinityDir
    calc
      _ ≤ ∑ xy∈crossBadInfinityProj F d z u v,((crossBadInfinityHeights F d z (crossTraceRay u v xy)).image fun ν=>(xy,ν)).card:=card_biUnion_le
      _ ≤ ∑ xy∈crossBadInfinityProj F d z u v,3:=sum_le_sum fun xy _=>card_image_le.trans
        (cross_bad_infinity_height_count F hF d z _ hd (crossTraceRay_coords u v hu0 hu3 hv0 hv3 xy).2 hq h2 hs hz)
      _=3*(crossBadInfinityProj F d z u v).card:=by simp [mul_comm]
      _ ≤ 3*(9*Fintype.card K):=Nat.mul_le_mul_left _ hP
      _=27*Fintype.card K:=by ring

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def allSignedInfinityNeighbors (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)):Finset (Fin 4→K):=by
  classical exact S.filter (fun x=>x≠z ∧ secantSigned F d x=secantSigned F d z ∧ eval (x-z) (part F 3)=0)

private noncomputable def allSignedTangentNeighbors (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)):Finset (Fin 4→K):=by
  classical exact S.filter (fun x=>x≠z ∧ secantSigned F d x=secantSigned F d z ∧ (line F z (x-z)).coeff 1=0)

lemma mem_allSignedInfinityNeighbors (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)) (x:Fin 4→K):
    x∈allSignedInfinityNeighbors F d z S ↔ x∈S ∧ x≠z ∧
      secantSigned F d x=secantSigned F d z ∧ eval (x-z) (part F 3)=0:=by
  classical simp [allSignedInfinityNeighbors]

lemma mem_allSignedTangentNeighbors (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)) (x:Fin 4→K):
    x∈allSignedTangentNeighbors F d z S ↔ x∈S ∧ x≠z ∧
      secantSigned F d x=secantSigned F d z ∧ (line F z (x-z)).coeff 1=0:=by
  classical simp [allSignedTangentNeighbors]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem regular_pair_distinct_third_global (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3) (hq:3 < Fintype.card K)
    (d:Fin 4→K) (S:Finset (Fin 4→K))
    (hSz:∀ x∈S,eval x F=0) (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (xy:(Fin 4→K)×(Fin 4→K)) (hxy:xy∈regularEqualHeightPairs F d S):
    ∃ z:Fin 4→K,eval z F=0 ∧ z∉S ∧ xy∈globalEqualThroughThirdPairs F d z S:=by
  classical
  obtain ⟨hxS,hyS,hW,hne,hL,hT1,hT2⟩:=(mem_regularEqualHeightPairs F d S xy).mp hxy
  let x:=xy.1
  let y:=xy.2
  let e:=y-x
  let P:=line F x e
  have he:e≠0:=sub_ne_zero.mpr hne.symm
  have hxy':x+e=y:=by dsimp [e];abel
  have hdeg:P.natDegree ≤ 3:=line_degree_general F x e 3 hF
  have hP0:P.eval 0=0:=by rw [show P.eval 0=(line F x e).eval 0 from rfl,eval_line,zero_smul,add_zero];exact hSz _ hxS
  have hP1:P.eval 1=0:=by rw [show P.eval 1=(line F x e).eval 1 from rfl,eval_line,one_smul,hxy'];exact hSz _ hyS
  have hP3:P.coeff 3≠0:=by
    rw [show P.coeff 3=(line F x e).coeff 3 from rfl,line_coeff_general F x e 3 hF]
    simpa [part,e,x,y] using hL
  have hP01:P.coeff 1≠0:=hT1
  have hP11:P.derivative.eval 1≠0:=by
    rw [show P.derivative.eval 1=(line F x e).derivative.eval 1 from rfl,
      line_derivative_at F 3 hF x e 1 hq,one_smul,hxy']
    intro h
    apply hT2
    have he':x-y= -e:=by dsimp [e];abel
    rw [show xy.1-xy.2=x-y from rfl,he',line_coeff_one_deriv]
    rw [line_coeff_one_deriv] at h
    simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,neg_eq_zero]
    exact h
  obtain ⟨t,ht,ht1,hPt⟩:=CR68N13.cubic_third_parameter P hdeg hP0 hP1 hP3 hP01 hP11
  let z:=x+t•e
  have hzF:eval z F=0:=by simpa [z,P,eval_line] using hPt
  have hzx:z≠x:=by
    intro hh
    have hh':t•e=0:=by exact add_left_cancel (hh.trans (add_zero x).symm)
    exact he ((smul_eq_zero.mp hh').resolve_left ht)
  have hzy:z≠y:=by
    intro hh
    have hte:t•e=e:=add_left_cancel (hh.trans hxy'.symm)
    have ht':(t-1)•e=0:=by rw [sub_smul,one_smul,hte,sub_self]
    exact he ((smul_eq_zero.mp ht').resolve_left (sub_ne_zero.mpr ht1))
  have hzS:z∉S:=by
    intro hzS
    let T:Finset (Fin 4→K):={x,y,z}
    have hTS:T⊆S:=by
      intro w hw
      simp only [T,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl <;> assumption
    have hxyne:x≠y:=hne
    have hTc:T.card=3:=by simp only [T,card_insert_of_notMem,mem_insert,mem_singleton,hxyne,Ne.symm hzx,Ne.symm hzy,not_false_eq_true,false_or,card_singleton]
    apply hcap T hTS hTc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨x,e,?_⟩
    intro w hw
    change w∈T at hw
    simp only [T,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simpa [vadd_eq_add,add_comm] using hxy'.symm⟩
    · exact ⟨t,by simp [z,vadd_eq_add,add_comm]⟩
  refine ⟨z,hzF,hzS,(mem_globalEqualThroughThirdPairs F d z S xy).mpr ⟨hxS,hyS,
    hW,e,-t,1-t,he,neg_ne_zero.mpr ht,sub_ne_zero.mpr ht1.symm,?_ ,?_ ,?_⟩⟩
  · intro hh
    have : (0:K)=1:=by linear_combination hh
    exact zero_ne_one this
  · change x=z+(-t)•e
    change x=(x+t•e)+(-t)•e
    rw [neg_smul]
    abel
  · change y=z+(1-t)•e
    change y=(x+t•e)+(1-t)•e
    rw [sub_smul,one_smul,←hxy']
    abel

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma global_equal_third_trivial_cap_bound (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)) (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (globalEqualThroughThirdPairs F d z S).card ≤ S.card:=by
  classical
  let T:=globalEqualThroughThirdPairs F d z S
  have hi:Set.InjOn (fun xy:(Fin 4→K)×(Fin 4→K)=>xy.1) (T:Set ((Fin 4→K)×(Fin 4→K))):=by
    intro a ha b hb hab
    obtain ⟨haS,hayS,haW,e,t,u,he,ht,hu,htu,hx,hy⟩:=(mem_globalEqualThroughThirdPairs F d z S a).mp ha
    obtain ⟨hbS,hbyS,hbW,e',t',u',he',ht',hu',htu',hx',hy'⟩:=(mem_globalEqualThroughThirdPairs F d z S b).mp hb
    have hte:t•e=t'•e':=add_left_cancel (hx.symm.trans (hab.trans hx'))
    have hE:e'=((t')⁻¹*t)•e:=by
      calc
        e'=(t')⁻¹•(t'•e'):=by rw [smul_smul,inv_mul_cancel₀ ht',one_smul]
        _=(t')⁻¹•(t•e):=by rw [←hte]
        _=_:=by rw [smul_smul]
    have hby:b.2=z+(u'*((t')⁻¹*t))•e:=by rw [hy',hE,smul_smul]
    by_cases heq:a.2=b.2
    · exact Prod.ext hab heq
    · have hane:a.1≠a.2:=by
        intro h
        have hh:t•e=u•e:=add_left_cancel (hx.symm.trans (h.trans hy))
        have hzero:(t-u)•e=0:=by rw [sub_smul,hh,sub_self]
        exact he ((smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr htu))
      have hbne:a.1≠b.2:=by
        intro h
        have hh:t'•e'=u'•e':=add_left_cancel (hx'.symm.trans (hab.symm.trans (h.trans hy')))
        have hzero:(t'-u')•e'=0:=by rw [sub_smul,hh,sub_self]
        exact he' ((smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr htu'))
      let L:Finset (Fin 4→K):={a.1,a.2,b.2}
      have hLS:L⊆S:=by
        intro x hxL
        simp only [L,mem_insert,mem_singleton] at hxL
        rcases hxL with rfl|rfl|rfl <;> assumption
      have hLc:L.card=3:=by simp [L,hane,hbne,heq]
      exfalso
      apply hcap L hLS hLc
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨z,e,?_⟩
      intro x hxL
      change x∈L at hxL
      simp only [L,mem_insert,mem_singleton] at hxL
      rcases hxL with rfl|rfl|rfl
      · exact ⟨t,by simpa [vadd_eq_add,add_comm] using hx⟩
      · exact ⟨u,by simpa [vadd_eq_add,add_comm] using hy⟩
      · exact ⟨u'*((t')⁻¹*t),by simpa [vadd_eq_add,add_comm] using hby⟩
  change T.card ≤ S.card
  rw [←card_image_of_injOn hi]
  apply card_le_card
  intro x hx
  obtain ⟨xy,hxy,rfl⟩:=mem_image.mp hx
  exact ((mem_globalEqualThroughThirdPairs F d z S xy).mp hxy).1

private noncomputable def globalForcedEqualThirds (F:MvPolynomial (Fin 4) K) (d:Fin 4→K)
    (S:Finset (Fin 4→K)):Finset (Fin 4→K):=by
  classical exact univ.filter (fun z=>eval z F=0 ∧ z∉S ∧
    (globalEqualThroughThirdPairs F d z S).Nonempty)

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset
namespace CR68N6
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N6
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

lemma delta_zero_eta_ne (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (hδ:projectionLeading F d (z 0)=0) (c:K) (hc:projectionLeading F d c≠0):
    eval d (pderiv 0 (part F 3))≠0:=by
  intro h
  unfold projectionLeading at hδ hc
  rw [h,mul_zero,add_zero] at hδ hc
  exact hc hδ

lemma within_trace_third_bound_if_occupied (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K) (h2:(2:K)≠0)
    (hz:eval z F=0)
    (han:∀ r:Fin 4→K,r 0=0→ r 3=0→ r≠0→ eval r (part F 3)≠0)
    (S:Finset (Fin 4→K)) (hSz:∀ x∈S,eval x F=0) (hs:∀ x∈S,¬SingularTrace F (x 0))
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (throughThirdPairs F d z S Eq).card ≤ 4*(Fintype.card K+1):=by
  classical
  by_cases h:(throughThirdPairs F d z S Eq).Nonempty
  · obtain ⟨xy,hxy⟩:=h
    obtain ⟨hxyS,hW,e,t,u,he0,he,ht,hu,htu,hx,hy⟩:=(mem_throughThirdPairs F d z S Eq xy).mp hxy
    have hx0:xy.1 0=z 0:=by rw [hx];simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he0]
    have hzs:¬SingularTrace F (z 0):=by rw [←hx0];exact hs _ (mem_product.mp hxyS).1
    exact (actual_third_point_signed_incidence F hF d z hd hq h2 hzs hz han S hSz hcap 0).1
  · simp [not_nonempty_iff_eq_empty.mp h]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

namespace CR68N4
variable {K:Type*} [Field K]
private def res22 {R:Type*} [CommRing R] (a b c d e f:R):R:=
  a^2*f^2-a*b*e*f+a*c*e^2-2*a*c*d*f+b^2*d*f-b*c*d*e+c^2*d^2
theorem res22_common_root (a b c d e f t:K)
    (hA:a*t^2+b*t+c=0) (hB:d*t^2+e*t+f=0):
    res22 a b c d e f=0:=by
  have hc:c= -a*t^2-b*t:=by linear_combination hA
  have hf:f= -d*t^2-e*t:=by linear_combination hB
  rw [hc,hf]
  unfold res22
  ring
theorem cross_fixed_level_scalar (δ η q p a B0 C0 w k ν t u:K)
    (ht:t≠0) (hu:u≠0) (htu:t≠u)
    (hFt:t*((p+q*ν+η*ν^2)*t^2+(δ*ν^2+a*ν+B0)*t+(C0+w*ν))=0)
    (hFu:u*((p+q*ν+η*ν^2)*u^2+(δ*ν^2+a*ν+B0)*u+(C0+w*ν))=0)
    (hWt:w+(2*δ*ν+a)*t+(2*η*ν+q)*t^2=k)
    (hWu:w+(2*δ*ν+a)*u+(2*η*ν+q)*u^2=k):
    (δ*q-η*a)*ν^2+2*(δ*p-η*B0)*ν+a*p-q*B0=0 ∧
    (-η*(w+k))*ν^2+(-k*q-2*η*C0)*ν+(w-k)*p-q*C0=0:=by
  let A:=p+q*ν+η*ν^2
  let B:=δ*ν^2+a*ν+B0
  let C:=C0+w*ν
  let W:=2*δ*ν+a
  let V:=2*η*ν+q
  have ht':A*t^2+B*t+C=0:=(mul_eq_zero.mp hFt).resolve_left ht
  have hu':A*u^2+B*u+C=0:=(mul_eq_zero.mp hFu).resolve_left hu
  have h1:(t-u)*(A*(t+u)+B)=0:=by linear_combination ht'-hu'
  have hB:A*(t+u)+B=0:=(mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr htu)
  have hC:C=A*t*u:=by linear_combination ht'-t*hB
  change w+W*t+V*t^2=k at hWt
  change w+W*u+V*u^2=k at hWu
  have h2:(t-u)*(W+V*(t+u))=0:=by linear_combination hWt-hWu
  have hW:W+V*(t+u)=0:=(mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr htu)
  have hk:w-k=V*t*u:=by linear_combination hWt-t*hW
  have hR:W*A-V*B=0:=by linear_combination A*hW-V*hB
  have hS:(w-k)*A-V*C=0:=by linear_combination A*hk-V*hC
  dsimp [A,B,C,W,V] at hR hS
  constructor
  · linear_combination hR
  · linear_combination hS
end CR68N4
end

section
open Polynomial
namespace CR68N4
variable {K:Type*} [Field K]
private noncomputable def fixedHeightPoly (δ eta h w k:K) (q p q1 p2 p1:Polynomial K):Polynomial K:=
  let a:=q1+C (2*eta*h)
  let B0:=p2+C h*q
  let C0:=p1+C h*q1+C (eta*h^2)
  res22 (C δ*q-C eta*a) (C (2:K)*(C δ*p-C eta*B0)) (a*p-q*B0)
    (C (-eta*(w+k))) (-C k*q-C (2*eta)*C0) (C (w-k)*p-q*C0)
end CR68N4
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N5 CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
private noncomputable def fixedHeightRegularDirections (F:MvPolynomial (Fin 4) K) (d z r:Fin 4→K) (k:K):Finset K:=by
  classical
  exact univ.filter fun ν=>∃ t u:K,t≠0 ∧ u≠0 ∧ t≠u ∧
    eval (z+t•(r+ν•d)) F=0 ∧ eval (z+u•(r+ν•d)) F=0 ∧
    secantSigned F d (z+t•(r+ν•d))=k ∧ secantSigned F d (z+u•(r+ν•d))=k ∧
    eval (r+ν•d) (part F 3)≠0
lemma mem_fixedHeightRegularDirections (F:MvPolynomial (Fin 4) K) (d z r:Fin 4→K) (k ν:K):
    ν∈fixedHeightRegularDirections F d z r k ↔ ∃ t u:K,t≠0 ∧ u≠0 ∧ t≠u ∧
    eval (z+t•(r+ν•d)) F=0 ∧ eval (z+u•(r+ν•d)) F=0 ∧
    secantSigned F d (z+t•(r+ν•d))=k ∧ secantSigned F d (z+u•(r+ν•d))=k ∧
    eval (r+ν•d) (part F 3)≠0:=by
  classical simp [fixedHeightRegularDirections]
lemma cross_fixed_level_relations (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0) (hq:4 < Fintype.card K)
    (hz:eval z F=0) (k ν:K) (hν:ν∈fixedHeightRegularDirections F d z r k):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let η:=projectionLeadingSlope F d r
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let a:=Q.coeff 1+2*η*z 3
    let B0:=P.coeff 2+z 3*Q.coeff 2
    let C0:=P.coeff 1+z 3*Q.coeff 1+η*(z 3)^2
    let w:=secantSigned F d z
    (δ*Q.coeff 2-η*a)*ν^2+2*(δ*P.coeff 3-η*B0)*ν+a*P.coeff 3-Q.coeff 2*B0=0 ∧
    (-η*(w+k))*ν^2+(-k*Q.coeff 2-2*η*C0)*ν+(w-k)*P.coeff 3-Q.coeff 2*C0=0 ∧
    P.coeff 3+ν*Q.coeff 2+η*ν^2≠0:=by
  intro b δ η Q P a B0 C0 w
  obtain ⟨t,u,ht,hu,htu,hFt,hFu,hWt,hWu,hA⟩:=(mem_fixedHeightRegularDirections F d z r k ν).mp hν
  rw [cross_secant_carrier_cubic F hF d z r hd hr3 hq ν t,hz] at hFt
  rw [cross_secant_carrier_cubic F hF d z r hd hr3 hq ν u,hz] at hFu
  rw [cross_secant_signed_quadratic F hF d z r hd hr3 ν t] at hWt
  rw [cross_secant_signed_quadratic F hF d z r hd hr3 ν u] at hWu
  have hw:w=2*δ*z 3+Q.coeff 0:=by
    have hQ0:Q.coeff 0=eval b (directionalDerivative F d):=by rw [Polynomial.coeff_zero_eq_eval_zero];simp [Q,eval_line]
    rw [hQ0];rfl
  have hFt':t*((P.coeff 3+Q.coeff 2*ν+η*ν^2)*t^2+(δ*ν^2+a*ν+B0)*t+(C0+w*ν))=0:=by
    dsimp [a,B0,C0];rw [hw]
    linear_combination hFt
  have hFu':u*((P.coeff 3+Q.coeff 2*ν+η*ν^2)*u^2+(δ*ν^2+a*ν+B0)*u+(C0+w*ν))=0:=by
    dsimp [a,B0,C0];rw [hw]
    linear_combination hFu
  have hWt':w+(2*δ*ν+a)*t+(2*η*ν+Q.coeff 2)*t^2=k:=by
    dsimp [a];linear_combination hWt
  have hWu':w+(2*δ*ν+a)*u+(2*η*ν+Q.coeff 2)*u^2=k:=by
    dsimp [a];linear_combination hWu
  obtain ⟨hR,hS⟩:=cross_fixed_level_scalar δ η (Q.coeff 2) (P.coeff 3) a B0 C0 w k ν t u ht hu htu hFt' hFu' hWt' hWu'
  refine ⟨?_,hS,?_⟩
  · linear_combination hR
  · rw [←cross_secant_leading_coeff F hF d z r hd hr3 hq ν]
    exact hA
end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def fixedHeightProjectedY (F:MvPolynomial (Fin 4) K) (d z u v:Fin 4→K) (k x:K):Finset K:=by
  classical exact univ.filter fun y=>(fixedHeightRegularDirections F d z (crossTraceRay u v (x,y)) k).Nonempty

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem fixed_height_nu_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0) (hq:4 < Fintype.card K)
    (hδ:projectionLeading F d (z 0)≠0) (h2:(2:K)≠0)
    (hz:eval z F=0) (k:K) (hk:k≠0) (hkw:k^2≠(secantSigned F d z)^2):
    (fixedHeightRegularDirections F d z r k).card ≤ 2:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let η:=projectionLeadingSlope F d r
  let Q:=line (directionalDerivative F d) b r
  let P:=line F b r
  let a:=Q.coeff 1+2*η*z 3
  let B0:=P.coeff 2+z 3*Q.coeff 2
  let C0:=P.coeff 1+z 3*Q.coeff 1+η*(z 3)^2
  let w:=secantSigned F d z
  let R:=quadratic (δ*Q.coeff 2-η*a) (2*(δ*P.coeff 3-η*B0)) (a*P.coeff 3-Q.coeff 2*B0)
  let T:=quadratic (-η*(w+k)) (-k*Q.coeff 2-2*η*C0) ((w-k)*P.coeff 3-Q.coeff 2*C0)
  have hrootR:∀ ν∈fixedHeightRegularDirections F d z r k,R.eval ν=0:=by
    intro ν hν
    have hh:=(cross_fixed_level_relations F hF d z r hd hr3 hq hz k ν hν).1
    simp [R,quadratic,a,B0,δ,η,Q,P,b]
    linear_combination hh
  have hrootT:∀ ν∈fixedHeightRegularDirections F d z r k,T.eval ν=0:=by
    intro ν hν
    have hh:=(cross_fixed_level_relations F hF d z r hd hr3 hq hz k ν hν).2.1
    simp [T,quadratic,C0,δ,η,Q,P,w,b]
    linear_combination hh
  have hboundR(hR:R≠0):(fixedHeightRegularDirections F d z r k).card ≤ 2:=by
    apply (card_le_card (t:=R.roots.toFinset) ?_).trans
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans (quadratic_degree ..))
    · intro ν hν
      exact Multiset.mem_toFinset.mpr (Polynomial.mem_roots hR |>.mpr (hrootR ν hν))
  have hboundT(hT:T≠0):(fixedHeightRegularDirections F d z r k).card ≤ 2:=by
    apply (card_le_card (t:=T.roots.toFinset) ?_).trans
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' T).trans (quadratic_degree ..))
    · intro ν hν
      exact Multiset.mem_toFinset.mpr (Polynomial.mem_roots hT |>.mpr (hrootT ν hν))
  have hwk:w+k≠0:=by intro h;apply hkw;linear_combination (k-w)*h
  by_cases hη:η=0
  · by_cases hQ:Q.coeff 2=0
    · by_cases hP:P.coeff 3=0
      · have hEmpty:fixedHeightRegularDirections F d z r k=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro ν hν
          have hh:=(cross_fixed_level_relations F hF d z r hd hr3 hq hz k ν hν).2.2
          change P.coeff 3+ν*Q.coeff 2+η*ν^2≠0 at hh
          simp [hP,hQ,hη] at hh
        simp [hEmpty]
      · apply hboundR
        intro he
        have hh:=congrArg (fun U:Polynomial K=>U.coeff 1) he
        simp only [R,quadratic_coeff1,Polynomial.coeff_zero,hη,zero_mul,sub_zero] at hh
        exact (mul_ne_zero h2 (mul_ne_zero hδ hP)) hh
    · apply hboundT
      intro he
      have hh:=congrArg (fun U:Polynomial K=>U.coeff 1) he
      simp only [T,quadratic_coeff1,Polynomial.coeff_zero,hη,mul_zero,zero_mul,sub_zero] at hh
      exact (mul_ne_zero (neg_ne_zero.mpr hk) hQ) hh
  · apply hboundT
    intro he
    have hh:=congrArg (fun U:Polynomial K=>U.coeff 2) he
    simp only [T,quadratic_coeff2,Polynomial.coeff_zero] at hh
    exact (mul_ne_zero (neg_ne_zero.mpr hη) hwk) hh

private noncomputable def crossFixedHeightDirections (F:MvPolynomial (Fin 4) K) (d z u v:Fin 4→K) (k:K):Finset ((K×K)×K):=by
  classical exact (univ:Finset (K×K)).biUnion fun xy=>(fixedHeightRegularDirections F d z (crossTraceRay u v xy) k).image (fun ν=>(xy,ν))

end CR68N14
end

section

open Polynomial
namespace CR68N4
variable {K:Type*}[Field K]

theorem cubic_weighted_res22_top (a b c d e f:Polynomial K) (aT bT cT dT eT fT:K)
    (ha:TopBound 1 a aT)(hb:TopBound 3 b bT)(hc:TopBound 4 c cT)
    (hd:TopBound 0 d dT)(he:TopBound 1 e eT)(hf:TopBound 3 f fT):
    TopBound 9 (res22 a b c d e f) (bT^2*dT*fT):=by
  have h1:=(ha.sq.mul hf.sq).pad (show 8 < 9 by decide)
  have h2:=(((ha.mul hb).mul he).mul hf).pad (show 8 < 9 by decide)
  have h3:=((ha.mul hc).mul he.sq).pad (show 7 < 9 by decide)
  have h4:=(((((TopBound.ofNat (K:=K) 2).mul ha).mul hc).mul hd).mul hf).pad (show 8 < 9 by decide)
  have h5:=(hb.sq.mul hd).mul hf
  have h6:=(((hb.mul hc).mul hd).mul he).pad (show 8 < 9 by decide)
  have h7:=(hc.sq.mul hd.sq).pad (show 8 < 9 by decide)
  simpa [res22] using ((((((h1.sub h2).add h3).sub h4).add h5).sub h6).add h7)

theorem cubic_fixed_height_top (δ eta h w k qT pT q1T p2T p1T:K)
    (q p q1 p2 p1:Polynomial K)(hq:TopBound 1 q qT)(hp:TopBound 3 p pT)
    (hq1:TopBound 1 q1 q1T)(hp2:TopBound 2 p2 p2T)(hp1:TopBound 1 p1 p1T):
    TopBound 9 (fixedHeightPoly δ eta h w k q p q1 p2 p1)
      (-4*δ^2*eta*(w^2-k^2)*pT^3):=by
  let a:=q1+C (2*eta*h)
  let B0:=p2+C h*q
  let C0:=p1+C h*q1+C (eta*h^2)
  have ha:TopBound 1 a q1T:=by simpa [a] using hq1.add ((TopBound.const (2*eta*h)).pad (show 0 < 1 by decide))
  have hB:TopBound 2 B0 p2T:=by simpa [B0] using hp2.add ((hq.scale h).pad (show 1 < 2 by decide))
  have hC:TopBound 1 C0 (p1T+h*q1T):=by
    simpa only [C0,add_zero] using (hp1.add (hq1.scale h)).add ((TopBound.const (eta*h^2)).pad (show 0 < 1 by decide))
  have hA:=(hq.scale δ).sub (ha.scale eta)
  have hD:=((hp.scale δ).sub ((hB.scale eta).pad (show 2 < 3 by decide))).scale 2
  have hE:TopBound 4 (a*p-q*B0) (q1T*pT):=by
    simpa using (ha.mul hp).sub ((hq.mul hB).pad (show 3 < 4 by decide))
  have hG:=TopBound.const (-eta*(w+k))
  have hH:TopBound 1 (-C k*q-C (2*eta)*C0) (-k*qT-2*eta*(p1T+h*q1T)):=by
    simpa [map_neg,neg_mul] using (hq.scale (-k)).sub (hC.scale (2*eta))
  have hI:TopBound 3 (C (w-k)*p-q*C0) ((w-k)*pT):=by
    simpa using (hp.scale (w-k)).sub ((hq.mul hC).pad (show 2 < 3 by decide))
  have hh:=cubic_weighted_res22_top _ _ _ _ _ _ _ _ _ _ _ _ hA hD hE hG hH hI
  refine ⟨hh.deg,?_⟩
  change (res22 (C δ*q-C eta*a) (C (2:K)*(C δ*p-C eta*B0)) (a*p-q*B0)
    (C (-eta*(w+k))) (-C k*q-C (2*eta)*C0) (C (w-k)*p-q*C0)).coeff 9=_
  rw [hh.coeff]
  ring

end CR68N4

open Polynomial
namespace CR68N4
variable {K:Type*}[Field K]

theorem cubic_fixed_height_eta_zero_nonzero (δ h w k:K)
    (q p q1 p2 p1:Polynomial K)
    (hδ:δ≠0)(hq0:q≠0)(hq:q.natDegree ≤ 1)(hp:p.natDegree=3)
    (hq1:q1.natDegree ≤ 1)(hp2:p2.natDegree ≤ 2)(hp1:p1.natDegree ≤ 1)
    (hkw:w^2≠k^2):
    fixedHeightPoly δ 0 h w k q p q1 p2 p1≠0 ∧ (fixedHeightPoly δ 0 h w k q p q1 p2 p1).natDegree ≤ 8:=by
  let n:=q.natDegree
  let C0:=p1+C h*q1
  let B0:=p2+C h*q
  have hC: C0.natDegree ≤ 1:=natDegree_add_le_of_le hp1 ((natDegree_C_mul_le ..).trans hq1)
  have hB:B0.natDegree ≤ 2:=natDegree_add_le_of_le hp2 ((natDegree_C_mul_le ..).trans (hq.trans (show 1 ≤ 2 by decide)))
  let L:=C (δ^2*(w^2-k^2))*q^2*p^2
  let R:= -C (2*δ^2*w)*q^3*p*C0+C (δ^2)*q^4*C0^2+C (δ*k^2)*q^3*(q1*p-q*B0)
  have he:fixedHeightPoly δ 0 h w k q p q1 p2 p1=L+R:=by
    unfold fixedHeightPoly res22 L R C0 B0
    simp [map_mul,map_pow,map_sub,map_neg,map_ofNat]
    ring
  have hLn:L≠0:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hδ) (sub_ne_zero.mpr hkw))) (pow_ne_zero 2 hq0)) (pow_ne_zero 2 (by intro h; simp [h] at hp))
  have hLd:L.natDegree=2*n+6:=by
    unfold L
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hδ) (sub_ne_zero.mpr hkw))) (pow_ne_zero 2 hq0)) (pow_ne_zero 2 (by intro h; simp [h] at hp)),
      natDegree_C_mul (by exact mul_ne_zero (pow_ne_zero _ hδ) (sub_ne_zero.mpr hkw)),natDegree_pow,natDegree_pow,hp]
  have hR1:(-C (2*δ^2*w)*q^3*p*C0).natDegree ≤ 3*n+4:=by
    apply natDegree_mul_le_of_le (m:=3*n+3) (n:=1) _ hC
    apply natDegree_mul_le_of_le (m:=3*n) (n:=3) _ hp.le
    rw [←map_neg]
    exact (natDegree_C_mul_le ..).trans (by rw [natDegree_pow])
  have hR2:(C (δ^2)*q^4*C0^2).natDegree ≤ 4*n+2:=by
    apply natDegree_mul_le_of_le (m:=4*n) (n:=2) _ (natDegree_pow_le_of_le 2 hC)
    exact (natDegree_C_mul_le ..).trans (by rw [natDegree_pow])
  have hR3:(C (δ*k^2)*q^3*(q1*p-q*B0)).natDegree ≤ 3*n+4:=by
    apply natDegree_mul_le_of_le (m:=3*n) (n:=4)
    · exact (natDegree_C_mul_le ..).trans (by rw [natDegree_pow])
    · exact natDegree_sub_le_of_le (natDegree_mul_le_of_le hq1 hp.le) ((natDegree_mul_le_of_le hq hB).trans (show 1+2 ≤ 4 by decide))
  have hRd:R.natDegree < 2*n+6:=by
    unfold R
    have hn:n ≤ 1:=hq
    apply lt_of_le_of_lt (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hR1 (hR2.trans (show 4*n+2 ≤ 3*n+4 by omega))) hR3)
    omega
  have hdeg:(L+R).natDegree=L.natDegree:=natDegree_add_eq_left_of_natDegree_lt (by rw [hLd];exact hRd)
  rw [he]
  refine ⟨?_,by rw [hdeg,hLd];have hn:n ≤ 1:=hq;omega⟩
  intro hz
  rw [hz,natDegree_zero,hLd] at hdeg
  omega

end CR68N4
end

section

open Polynomial
namespace CR68N4
variable {K:Type*}[Field K]

theorem cubic_opposite_signed_top (δ eta h k qT pT q1T p2T p1T:K)
    (q p q1 p2 p1:Polynomial K)(hq:TopBound 1 q qT)(hp:TopBound 3 p pT)
    (hq1:TopBound 1 q1 q1T)(hp2:TopBound 2 p2 p2T)(hp1:TopBound 1 p1 p1T):
    TopBound 8 (fixedHeightPoly δ eta h (-k) k q p q1 p2 p1)
      (-4*k*eta*(δ*qT-eta*q1T)*(k*q1T+2*δ*(p1T+h*q1T))*pT^2):=by
  let a:=q1+C (2*eta*h)
  let B0:=p2+C h*q
  let C0:=p1+C h*q1+C (eta*h^2)
  have ha:TopBound 1 a q1T:=by simpa [a] using hq1.add ((TopBound.const (2*eta*h)).pad (show 0 < 1 by decide))
  have hB:TopBound 2 B0 p2T:=by simpa [B0] using hp2.add ((hq.scale h).pad (show 1 < 2 by decide))
  have hC:TopBound 1 C0 (p1T+h*q1T):=by
    simpa only [C0,add_zero] using (hp1.add (hq1.scale h)).add ((TopBound.const (eta*h^2)).pad (show 0 < 1 by decide))
  have hA:TopBound 1 (C δ*q-C eta*a) (δ*qT-eta*q1T):=(hq.scale δ).sub (ha.scale eta)
  have hD:TopBound 3 (C (2:K)*(C δ*p-C eta*B0)) (2*(δ*pT)):=by simpa using ((hp.scale δ).sub ((hB.scale eta).pad (show 2 < 3 by decide))).scale 2
  have hE:TopBound 4 (a*p-q*B0) (q1T*pT):=by
    simpa using (ha.mul hp).sub ((hq.mul hB).pad (show 3 < 4 by decide))
  have hH:TopBound 1 (-C k*q-C (2*eta)*C0) (-k*qT-2*eta*(p1T+h*q1T)):=by
    simpa [map_neg,neg_mul] using (hq.scale (-k)).sub (hC.scale (2*eta))
  have hI:TopBound 3 (C ((-k)-k)*p-q*C0) (((-k)-k)*pT):=by
    simpa using (hp.scale ((-k)-k)).sub ((hq.mul hC).pad (show 2 < 3 by decide))
  have h1:=hA.sq.mul hI.sq
  have h2:=((hA.mul hD).mul hH).mul hI
  have h3:=((hA.mul hE).mul hH.sq).pad (show 7 < 8 by decide)
  have hh:= (h1.sub h2).add h3
  have he:fixedHeightPoly δ eta h (-k) k q p q1 p2 p1=
      (C δ*q-C eta*a)^2*(C ((-k)-k)*p-q*C0)^2-
      (C δ*q-C eta*a)*(C (2:K)*(C δ*p-C eta*B0))*(-C k*q-C (2*eta)*C0)*(C ((-k)-k)*p-q*C0)+
      (C δ*q-C eta*a)*(a*p-q*B0)*(-C k*q-C (2*eta)*C0)^2:=by simp [fixedHeightPoly,res22,a,B0,C0]
  rw [he]
  refine ⟨hh.deg,?_⟩
  rw [hh.coeff]
  ring
end CR68N4
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_opposite_signed_nu_count_or_exception (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0) (hq:4 < Fintype.card K)
    (hz:eval z F=0) (k:K) (hk:k≠0) (hw:secantSigned F d z = -k):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let η:=projectionLeadingSlope F d r
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let a:=Q.coeff 1+2*η*z 3
    (fixedHeightRegularDirections F d z r k).card ≤ 2 ∨
      δ*Q.coeff 2-η*a=0 ∧ 4*η*P.coeff 3=(Q.coeff 2)^2:=by
  classical
  intro b δ η Q P a
  let B0:=P.coeff 2+z 3*Q.coeff 2
  let C0:=P.coeff 1+z 3*Q.coeff 1+η*(z 3)^2
  let R:=quadratic (δ*Q.coeff 2-η*a) (2*(δ*P.coeff 3-η*B0)) (a*P.coeff 3-Q.coeff 2*B0)
  let T:=quadratic 0 (-k*Q.coeff 2-2*η*C0) ((-k-k)*P.coeff 3-Q.coeff 2*C0)
  have hrootR:∀ ν∈fixedHeightRegularDirections F d z r k,R.eval ν=0:=by
    intro ν hν
    have hh:=(cross_fixed_level_relations F hF d z r hd hr3 hq hz k ν hν).1
    simp [R,quadratic,a,B0,δ,η,Q,P,b]
    linear_combination hh
  have hrootT:∀ ν∈fixedHeightRegularDirections F d z r k,T.eval ν=0:=by
    intro ν hν
    have hh:=(cross_fixed_level_relations F hF d z r hd hr3 hq hz k ν hν).2.1
    simp only [hw,neg_add_cancel,mul_zero,zero_mul,zero_add] at hh
    simp [T,quadratic,affine,C0,δ,η,Q,P,b]
    linear_combination hh
  have hboundR(hR:R≠0):(fixedHeightRegularDirections F d z r k).card ≤ 2:=by
    apply (card_le_card (t:=R.roots.toFinset) ?_).trans
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans (quadratic_degree ..))
    · intro ν hν
      exact Multiset.mem_toFinset.mpr (Polynomial.mem_roots hR |>.mpr (hrootR ν hν))
  have hboundT(hT:T≠0):(fixedHeightRegularDirections F d z r k).card ≤ 2:=by
    apply (card_le_card (t:=T.roots.toFinset) ?_).trans
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' T).trans (quadratic_degree ..))
    · intro ν hν
      exact Multiset.mem_toFinset.mpr (Polynomial.mem_roots hT |>.mpr (hrootT ν hν))
  by_cases hR:R=0
  · by_cases hT:T=0
    · right
      have hr:=congrArg (fun U:Polynomial K=>U.coeff 2) hR
      simp only [R,quadratic_coeff2,Polynomial.coeff_zero] at hr
      have ht1:=congrArg (fun U:Polynomial K=>U.coeff 1) hT
      simp only [T,quadratic_coeff1,Polynomial.coeff_zero] at ht1
      have ht0:=congrArg (fun U:Polynomial K=>U.coeff 0) hT
      simp [T,quadratic,affine] at ht0
      refine ⟨hr,?_⟩
      apply (mul_left_cancel₀ hk)
      linear_combination -2*η*ht0+Q.coeff 2*ht1
    · exact Or.inl (hboundT hT)
  · exact Or.inl (hboundR hR)
end CR68N14
end

section

open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def oppositeExceptionalRays (F:MvPolynomial (Fin 4) K)(d z u v:Fin 4→K):Finset (K×K):=by
  classical
  exact univ.filter fun xy=>
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let r:=crossTraceRay u v xy
    let η:=projectionLeadingSlope F d r
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    δ*Q.coeff 2-η*(Q.coeff 1+2*η*z 3)=0 ∧ 4*η*P.coeff 3=(Q.coeff 2)^2

theorem cubic_opposite_exceptional_rays_card (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K)(hq:4 < Fintype.card K)
    (hu0:u 0=0)(hu3:u 3=0)(hv0:v 0=0)(hv3:v 3=0)
    (hlin:BinaryProjectionLinear F d)(hu:eval u (part F 3)≠0)
    (hη:eval d (pderiv 0 (part F 3))≠0)(h4:(4:K)≠0)
    (y0:K)(hres:∀ xy∈oppositeExceptionalRays F d z u v,xy.2=y0):
    (oppositeExceptionalRays F d z u v).card ≤ 3:=by
  classical
  let b:=projectionBase d z
  let eta:=eval d (pderiv 0 (part F 3))
  let r0:Fin 4→K:=![1,0,0,0]+y0•v
  let q:=slopeTopQPoly F d r0 u
  let p:=slopeTopPPoly F r0 u
  let R:=Polynomial.C (4*eta)*p-q^2
  have hq2:=slopeTopQ_top F d r0 u
  have hzero:q.coeff 2=0:=hq2.coeff.trans (hlin u hu0 hu3)
  have hqdeg:q.natDegree ≤ 1:=by
    by_contra! hh
    have hdeg:q.natDegree=2:=by have h:=hq2.deg;change q.natDegree ≤ 2 at h;omega
    have hn:q≠0:=by intro hh;rw [hh,Polynomial.natDegree_zero] at hdeg;omega
    exact leadingCoeff_ne_zero.mpr hn (by rw [←coeff_natDegree,hdeg,hzero])
  have hpT:=slopeTopP_top F r0 u
  have hRtop:TopBound 3 R (4*eta*eval u (part F 3)):=by
    simpa [R] using (hpT.scale (4*eta)).sub (((TopBound.of_degree hqdeg).sq).pad (show 2 < 3 by decide))
  have hRn:R≠0:=by
    intro h
    have hh:=hRtop.coeff
    rw [h,Polynomial.coeff_zero] at hh
    exact mul_ne_zero (mul_ne_zero h4 hη) hu hh.symm
  have hi:oppositeExceptionalRays F d z u v ⊆ (R.roots.toFinset.image fun x=>(x,y0)):=by
    intro xy hxy
    have hy:=hres xy hxy
    obtain ⟨hz1,hz2⟩:=(mem_filter.mp hxy).2
    let r:=crossTraceRay u v xy
    have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 xy
    have he:r0+xy.1•u=r:=by
      dsimp [r0,r,crossTraceRay]
      rw [hy]
      abel
    have hηr:projectionLeadingSlope F d r=eta:=by unfold projectionLeadingSlope;change crossTraceRay u v xy 0*eta=eta;rw [hr.1];ring
    apply mem_image.mpr
    refine ⟨xy.1,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRn).mpr ?_),?_⟩
    · change R.eval xy.1=0
      simp only [R,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow]
      rw [slopeTopQPoly_eval F hF d b r0 u xy.1,slopeTopPPoly_eval F hF b r0 u xy.1,he]
      change 4*eta*(line F b r).coeff 3-(line (directionalDerivative F d) b r).coeff 2^2=0
      change 4*projectionLeadingSlope F d r*(line F b r).coeff 3=(line (directionalDerivative F d) b r).coeff 2^2 at hz2
      rw [hηr] at hz2
      linear_combination hz2
    · exact Prod.ext rfl hy.symm
  exact (card_le_card hi).trans (card_image_le.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hRtop.deg)))
end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def cubicMatchResidualGrad (F:MvPolynomial (Fin 4) K)(d z r:Fin 4→K):K:=
  projectionLeading F d (z 0)*(slopeTopQPoly F d ![1,0,0,0] r).coeff 1 -
  eval d (pderiv 0 (part F 3))*(line (directionalDerivative F d) (projectionBase d z) r).coeff 1

theorem cubicMatchResidualGrad_add_smul (F:MvPolynomial (Fin 4) K)(d z r s:Fin 4→K)(c:K):
    cubicMatchResidualGrad F d z (r+c•s)=cubicMatchResidualGrad F d z r+c*cubicMatchResidualGrad F d z s:=by
  unfold cubicMatchResidualGrad slopeTopQPoly
  simp only [line_coeff_one_deriv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  ring

theorem cubic_qtop_affine (F:MvPolynomial (Fin 4) K)(d w r:Fin 4→K)
    (hlin:BinaryProjectionLinear F d)(hr0:r 0=0)(hr3:r 3=0):
    projectionCoefficientTop F d (w+r)=projectionCoefficientTop F d w+(slopeTopQPoly F d w r).coeff 1:=by
  let q:=slopeTopQPoly F d w r
  have hdeg:q.natDegree ≤ 2:=line_part_degree _ _ _ 2
  have ht:q.coeff 2=0:=(line_part_top _ _ _ 2).trans (hlin r hr0 hr3)
  have hl:q.natDegree ≤ 1:=by
    by_contra! h
    have hD:q.natDegree=2:=by omega
    have hn:q≠0:=by intro h;rw [h,Polynomial.natDegree_zero] at hD;omega
    exact leadingCoeff_ne_zero.mpr hn (by rw [←coeff_natDegree,hD,ht])
  have he:=Polynomial.eq_X_add_C_of_natDegree_le_one hl
  have hv:q.eval 1=projectionCoefficientTop F d (w+r):=by
    unfold q slopeTopQPoly
    rw [eval_line,one_smul]
    rfl
  have h0':q.eval 0=projectionCoefficientTop F d w:=by
    unfold q slopeTopQPoly
    rw [eval_line,zero_smul,add_zero]
    rfl
  have h0:q.coeff 0=projectionCoefficientTop F d w:=by
    have hx:=congrArg (fun p:Polynomial K=>p.eval 0) he
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,mul_zero,zero_add] at hx
    exact hx.symm.trans h0'
  rw [he] at hv
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,mul_one] at hv
  rw [←hv,h0];dsimp [q];ring

theorem cubic_residual_affine (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K)(hlin:BinaryProjectionLinear F d)(hr0:r 0=0)(hr3:r 3=0):
    let w:Fin 4→K:=![1,0,0,0]
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let η:=eval d (pderiv 0 (part F 3))
    δ*(line (directionalDerivative F d) b (w+r)).coeff 2-
      η*((line (directionalDerivative F d) b (w+r)).coeff 1+2*η*z 3)=
      δ*(line (directionalDerivative F d) b w).coeff 2-
      η*((line (directionalDerivative F d) b w).coeff 1+2*η*z 3)+
      cubicMatchResidualGrad F d z r:=by
  intro w b δ η
  rw [projection_coefficient_top_identity F hF d b (w+r),projection_coefficient_top_identity F hF d b w,
      cubic_qtop_affine F d w r hlin hr0 hr3]
  unfold cubicMatchResidualGrad
  change _ = _ + (δ * (slopeTopQPoly F d w r).coeff 1 - η * (line (directionalDerivative F d) b r).coeff 1)
  simp only [line_coeff_one_deriv,Pi.add_apply,add_mul,sum_add_distrib]
  ring

end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_fixed_height_projected_y_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hlin:BinaryProjectionLinear F d)(hv:eval v (part F 3)≠0)
    (hδ0:projectionLeading F d (z 0)≠0)(h2:(2:K)≠0)
    (k:K) (hkw:k^2≠(secantSigned F d z)^2) (x:K):
    (fixedHeightProjectedY F d z u v k x).card ≤ 9:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let η:=eval d (pderiv 0 (part F 3))
  let w:=secantSigned F d z
  let r0:Fin 4→K:=![1,0,0,0]+x•u
  let q:=slopeTopQPoly F d r0 v
  let p:=slopeTopPPoly F r0 v
  let q1:=slopeCoeffOnePoly (directionalDerivative F d) b r0 v
  let p2:=slopeF2Poly F b r0 v
  let p1:=slopeCoeffOnePoly F b r0 v
  let R:=fixedHeightPoly δ η (z 3) w k q p q1 p2 p1
  have hq2:=slopeTopQ_top F d r0 v
  have hzero:q.coeff 2=0:=hq2.coeff.trans (hlin v hv0 hv3)
  have hqdeg:q.natDegree ≤ 1:=by
    by_contra! hh
    have hdeg:q.natDegree=2:=by have h:=hq2.deg;change q.natDegree ≤ 2 at h;omega
    have hn:q≠0:=by intro hh;rw [hh,Polynomial.natDegree_zero] at hdeg;omega
    exact leadingCoeff_ne_zero.mpr hn (by rw [←coeff_natDegree,hdeg,hzero])
  have hpT:=slopeTopP_top F r0 v
  have hpdeg:p.natDegree=3:=natDegree_eq_of_le_of_coeff_ne_zero hpT.deg (hpT.coeff ▸ hv)
  have hkw':w^2≠k^2:=Ne.symm hkw
  have htwoFour:(4:K)≠0:=by simpa only [show (4:K)=2^2 by ring] using pow_ne_zero 2 h2
  by_cases hcase:η=0∧q=0
  · have hEmpty:fixedHeightProjectedY F d z u v k x=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨ν,hν⟩:=(mem_filter.mp hy).2
      let r:=crossTraceRay u v (x,y)
      have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)
      have hη:projectionLeadingSlope F d r=0:=by unfold projectionLeadingSlope;change crossTraceRay u v (x,y) 0*eval d (pderiv 0 (part F 3))=0;rw [hr.1];simpa [η] using hcase.1
      have hQ0:(line (directionalDerivative F d) b r).coeff 2=0:=by
        rw [←show q.eval y=(line (directionalDerivative F d) b r).coeff 2 from slopeTopQPoly_eval F hF d b r0 v y]
        simp [hcase.2]
      obtain ⟨_,hS,hA⟩:=cross_fixed_level_relations F hF d z r hd hr.2 hq hz k ν hν
      change (-projectionLeadingSlope F d r*(secantSigned F d z+k))*ν^2+
        (-k*(line (directionalDerivative F d) b r).coeff 2-2*projectionLeadingSlope F d r*(_))*ν+
        (secantSigned F d z-k)*(line F b r).coeff 3-(line (directionalDerivative F d) b r).coeff 2*(_)=0 at hS
      change (line F b r).coeff 3+ν*(line (directionalDerivative F d) b r).coeff 2+projectionLeadingSlope F d r*ν^2≠0 at hA
      simp only [hη,hQ0,zero_mul,mul_zero,neg_zero,zero_sub,add_zero,zero_add,sub_zero] at hS hA
      exact mul_ne_zero (sub_ne_zero.mpr (fun he=>hkw' (by change (secantSigned F d z)^2=k^2;rw [he]))) hA hS
    simp [hEmpty]
  have hR:(R≠0 ∧ R.natDegree ≤ 9):=by
    by_cases hη:η=0
    · have hqn:q≠0:=fun h=>hcase ⟨hη,h⟩
      have hh:=cubic_fixed_height_eta_zero_nonzero δ (z 3) w k q p q1 p2 p1 hδ0 hqn hqdeg hpdeg
        (slopeCoeffOnePoly_degree _ _ _ _) (slopeF2Poly_degree _ _ _ _) (slopeCoeffOnePoly_degree _ _ _ _) hkw'
      rw [show R=fixedHeightPoly δ 0 (z 3) w k q p q1 p2 p1 by simp [R,hη]]
      exact ⟨hh.1,hh.2.trans (by decide)⟩
    · have hh:=cubic_fixed_height_top δ η (z 3) w k _ _ _ _ _ q p q1 p2 p1
        (TopBound.of_degree hqdeg) hpT (slopeCoeffOne_top _ b r0 v)
        (slopeF2_top F hF b r0 v hq) (slopeCoeffOne_top F b r0 v)
      refine ⟨?_,hh.deg⟩
      intro he
      have hc:=hh.coeff
      change R.coeff 9=_ at hc
      rw [he,Polynomial.coeff_zero] at hc
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr htwoFour) (pow_ne_zero 2 hδ0)) hη)
        (sub_ne_zero.mpr hkw')) (pow_ne_zero 3 hv) hc.symm
  have hRn:=hR.1
  have hsub:fixedHeightProjectedY F d z u v k x⊆R.roots.toFinset:=by
    intro y hy
    obtain ⟨ν,hν⟩:=(mem_filter.mp hy).2
    let r:=crossTraceRay u v (x,y)
    have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)
    have hη:projectionLeadingSlope F d r=η:=by unfold projectionLeadingSlope;change crossTraceRay u v (x,y) 0*eval d (pderiv 0 (part F 3))=η;rw [hr.1];simp [η]
    obtain ⟨hR',hS',hA⟩:=cross_fixed_level_relations F hF d z r hd hr.2 hq hz k ν hν
    simp only [hη] at hR' hS'
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let a:=Q.coeff 1+2*η*z 3
    let B0:=P.coeff 2+z 3*Q.coeff 2
    let C0:=P.coeff 1+z 3*Q.coeff 1+η*(z 3)^2
    have he:r0+y•v=r:=rfl
    have hh:=res22_common_root (δ*Q.coeff 2-η*a) (2*(δ*P.coeff 3-η*B0)) (a*P.coeff 3-Q.coeff 2*B0)
      (-η*(w+k)) (-k*Q.coeff 2-2*η*C0) ((w-k)*P.coeff 3-Q.coeff 2*C0) ν
      (by dsimp [a,B0,Q,P,b,δ];linear_combination hR') (by dsimp [C0,Q,P,b,w];linear_combination hS')
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hRn,Polynomial.IsRoot.def]
    change R.eval y=0
    simp only [R,fixedHeightPoly,res22,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_neg]
    rw [show q.eval y=Q.coeff 2 from (slopeTopQPoly_eval F hF d b r0 v y).trans (by rw [he]),
      show p.eval y=P.coeff 3 from (slopeTopPPoly_eval F hF b r0 v y).trans (by rw [he]),
      show q1.eval y=Q.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he]),
      show p2.eval y=P.coeff 2 from (slopeF2Poly_eval F hF b r0 v hq y).trans (by rw [he]),
      show p1.eval y=P.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he])]
    simpa [res22,a,B0,C0,mul_assoc] using hh
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hR.2))

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_cross_fixed_height_direction_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0) (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hδ:projectionLeading F d (z 0)≠0) (h2:(2:K)≠0)
    (k:K) (hk:k≠0) (hkw:k^2≠(secantSigned F d z)^2)
    (hlin:BinaryProjectionLinear F d)(hv:eval v (part F 3)≠0):
    (crossFixedHeightDirections F d z u v k).card ≤ 18*Fintype.card K:=by
  classical
  let E:=fun x y:K=>fixedHeightRegularDirections F d z (crossTraceRay u v (x,y)) k
  let Y:=fun x:K=>fixedHeightProjectedY F d z u v k x
  let L:Finset ((K×K)×K):=(univ:Finset K).biUnion fun x=>(Y x).biUnion fun y=>
    (E x y).image fun ν=>((x,y),ν)
  have hsub:crossFixedHeightDirections F d z u v k⊆L:=by
    intro a ha
    obtain ⟨xy,_,ha'⟩:=mem_biUnion.mp ha
    obtain ⟨ν,hν,rfl⟩:=mem_image.mp ha'
    exact mem_biUnion.mpr ⟨xy.1,mem_univ _,mem_biUnion.mpr
      ⟨xy.2,mem_filter.mpr ⟨mem_univ _,⟨ν,hν⟩⟩,mem_image.mpr ⟨ν,hν,rfl⟩⟩⟩
  have hL(x:K):((Y x).biUnion fun y=>(E x y).image fun ν=>((x,y),ν)).card ≤ 18:=by
    calc
      _ ≤ ∑ y∈Y x,((E x y).image fun ν=>((x,y),ν)).card:=card_biUnion_le
      _ ≤ ∑ y∈Y x,2:=sum_le_sum fun y _=>(card_image_le.trans
        (fixed_height_nu_count F hF d z _ hd (crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)).2 hq hδ h2 hz k hk hkw))
      _=2*(Y x).card:=by simp [mul_comm]
      _ ≤ 18:=Nat.mul_le_mul_left 2 (cubic_fixed_height_projected_y_count F hF d z u v hd hq hz hu0 hu3 hv0 hv3 hlin hv hδ h2 k hkw x)
  calc
    _ ≤ L.card:=card_le_card hsub
    _ ≤ ∑ x:K,((Y x).biUnion fun y=>(E x y).image fun ν=>((x,y),ν)).card:=card_biUnion_le
    _ ≤ ∑ x:K,18:=sum_le_sum fun x _=>hL x
    _=18*Fintype.card K:=by simp [mul_comm]

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def fixedHeightCrossPairs (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)) (k:K):Finset ((Fin 4→K)×(Fin 4→K)):=by
  classical exact (crossThroughThirdPairs F d z S).filter (fun xy=>secantSigned F d xy.1=k ∧ eval (xy.2-xy.1) (part F 3)≠0)
theorem fixed_height_cross_pair_packing_of_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hdet:u 1*v 2-u 2*v 1≠0) (k:K) (N:ℕ)
    (hE:(crossFixedHeightDirections F d z u v k).card ≤ N)
    (S:Finset (Fin 4→K)) (hSz:∀ x∈S,eval x F=0)
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightCrossPairs F d z S k).card ≤ 2*N:=by
  classical
  let E:=crossFixedHeightDirections F d z u v k
  let L:=fun j:(K×K)×K=>actualLinePairs S z (crossTraceRay u v j.1+j.2•d)
    (fun x y=>secantSigned F d x=k ∧ secantSigned F d y=k)
  let U:=E.biUnion L
  have hsub:fixedHeightCrossPairs F d z S k⊆U:=by
    intro xy hxy
    obtain ⟨hxy0,hk,hA⟩:=mem_filter.mp hxy
    obtain ⟨hxS,hyS,hR,e,t,s,he0,ht,hs',hts,hx,hy⟩:=(mem_crossThroughThirdPairs F d z S xy).mp hxy0
    have hR':secantSigned F d xy.1=k ∧ secantSigned F d xy.2=k:=⟨hk,hR.symm.trans hk⟩
    obtain ⟨ab,ν,heq⟩:=cross_direction_normalize d e u v hd.1 hd.2.1 he0 hu0 hu3 hv0 hv3 hdet
    have hx':xy.1=z+(t*e 0)•(crossTraceRay u v ab+ν•d):=by
      calc
        xy.1=z+t•e:=hx
        _=z+t•(e 0•(crossTraceRay u v ab+ν•d)):=congrArg (fun w=>z+t•w) heq
        _=_:=by rw [smul_smul]
    have hy':xy.2=z+(s*e 0)•(crossTraceRay u v ab+ν•d):=by
      calc
        xy.2=z+s•e:=hy
        _=z+s•(e 0•(crossTraceRay u v ab+ν•d)):=congrArg (fun w=>z+s•w) heq
        _=_:=by rw [smul_smul]
    have hν:ν∈fixedHeightRegularDirections F d z (crossTraceRay u v ab) k:=by
      apply (mem_fixedHeightRegularDirections F d z _ k ν).mpr
      refine ⟨t*e 0,s*e 0,mul_ne_zero ht he0,mul_ne_zero hs' he0,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
      · exact fun h=>hts (mul_right_cancel₀ he0 h)
      · rw [←hx'];exact hSz _ hxS
      · rw [←hy'];exact hSz _ hyS
      · rw [←hx'];exact hR'.1
      · rw [←hy'];exact hR'.2
      · intro hh
        have hδ':xy.2-xy.1=(s*e 0-t*e 0)•(crossTraceRay u v ab+ν•d):=by
          rw [hx',hy',add_sub_add_left_eq_sub,sub_smul]
        apply hA
        rw [hδ',hom_eval_smul _ 3 (part_homogeneous F 3),hh,mul_zero]
    have hk:(ab,ν)∈E:=by
      apply mem_biUnion.mpr
      exact ⟨ab,mem_univ _,mem_image.mpr ⟨ν,hν,rfl⟩⟩
    have he:e≠0:=by intro h;apply he0;simp [h]
    have hxyne:xy.1≠xy.2:=by
      intro h
      have hh:t•e=s•e:=add_left_cancel (hx.symm.trans (h.trans hy))
      have hzero:(t-s)•e=0:=by rw [sub_smul,hh,sub_self]
      exact he ((smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hts))
    have hxne:xy.1≠z:=by
      intro h
      have hh:z+t•e=z+0:=by simpa [hx,add_zero] using h
      exact he ((smul_eq_zero.mp (add_left_cancel hh)).resolve_left ht)
    have hyne:xy.2≠z:=by
      intro h
      have hh:z+s•e=z+0:=by simpa [hy,add_zero] using h
      exact he ((smul_eq_zero.mp (add_left_cancel hh)).resolve_left hs')
    exact mem_biUnion.mpr ⟨(ab,ν),hk,(mem_actualLinePairs S z _ _ xy).mpr ⟨hxS,hyS,hxyne,hxne,hyne,⟨t*e 0,hx'⟩,⟨s*e 0,hy'⟩,hR'⟩⟩
  have hL(k:(K×K)×K):(L k).card ≤ 2:=line_pairs_cap_card_le_two S hcap z _ _
  calc
    _ ≤ U.card:=card_le_card hsub
    _ ≤ ∑ k∈E,(L k).card:=card_biUnion_le
    _ ≤ ∑ k∈E,2:=sum_le_sum fun k _=>hL k
    _=2*E.card:=by simp [mul_comm]
    _ ≤ 2*N:=Nat.mul_le_mul_left _ hE

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def fixedHeightGlobalPairs (F:MvPolynomial (Fin 4) K) (d z:Fin 4→K)
    (S:Finset (Fin 4→K)) (k:K):Finset ((Fin 4→K)×(Fin 4→K)):=by
  classical
  exact (globalEqualThroughThirdPairs F d z S).filter
    (fun xy=>secantSigned F d xy.1=k ∧ eval (xy.2-xy.1) (part F 3)≠0)

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_fixed_height_cross_pair_bound (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K) (hd:BaseSingular F d) (hδ:projectionLeading F d (z 0)≠0) (hq:8 < Fintype.card K)
    (h2:(2:K)≠0) (hz:eval z F=0) (hQ:BinaryProjectionLinear F d)
    (han:∀ r:Fin 4→K,r 0=0→ r 3=0→ r≠0→ eval r (part F 3)≠0)
    (k:K) (hk:k≠0) (hkw:k^2≠(secantSigned F d z)^2)
    (S:Finset (Fin 4→K)) (hSz:∀ x∈S,eval x F=0)
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightCrossPairs F d z S k).card ≤ 36*Fintype.card K:=by
  let u:Fin 4→K:=![0,1,0,0]
  let v:Fin 4→K:=![0,0,1,0]
  have hu0:u 0=0:=rfl
  have hu3:u 3=0:=rfl
  have hv0:v 0=0:=rfl
  have hv3:v 3=0:=rfl
  have hdet:u 1*v 2-u 2*v 1≠0:=by simp [u,v]
  have hvn:v≠0:=by intro h;exact one_ne_zero (congrFun h 2)
  have hv:=han v hv0 hv3 hvn
  have hE:=cubic_cross_fixed_height_direction_count F hF d z u v hd (by omega) hz hu0 hu3 hv0 hv3 hδ h2 k hk hkw hQ hv
  have hh:=fixed_height_cross_pair_packing_of_count F hF d z u v hd hu0 hu3 hv0 hv3 hdet k _ hE S hSz hcap
  exact hh.trans (by ring_nf;exact le_rfl)

theorem cubic_fixed_height_global_pair_bound (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K) (hd:BaseSingular F d) (hδ:projectionLeading F d (z 0)≠0) (hq:8 < Fintype.card K)
    (h2:(2:K)≠0) (hz:eval z F=0) (hQ:BinaryProjectionLinear F d)
    (han:∀ r:Fin 4→K,r 0=0→ r 3=0→ r≠0→ eval r (part F 3)≠0)
    (k:K) (hk:k≠0) (hkw:k^2≠(secantSigned F d z)^2)
    (S:Finset (Fin 4→K)) (hSz:∀ x∈S,eval x F=0) (hs:∀ x∈S,¬SingularTrace F (x 0))
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightGlobalPairs F d z S k).card ≤ 41*Fintype.card K:=by
  classical
  have hsub:fixedHeightGlobalPairs F d z S k⊆
      fixedHeightCrossPairs F d z S k∪throughThirdPairs F d z S Eq:=by
    intro xy hxy
    obtain ⟨hxy',hk',hA⟩:=mem_filter.mp hxy
    obtain ⟨hx,hy,hW,e,t,u,he,ht,hu,htu,hx',hy'⟩:=(mem_globalEqualThroughThirdPairs F d z S xy).mp hxy'
    by_cases he0:e 0=0
    · exact mem_union.mpr (Or.inr ((mem_throughThirdPairs F d z S Eq xy).mpr
        ⟨mem_product.mpr ⟨hx,hy⟩,hW,e,t,u,he0,he,ht,hu,htu,hx',hy'⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨(mem_crossThroughThirdPairs F d z S xy).mpr
        ⟨hx,hy,hW,e,t,u,he0,ht,hu,htu,hx',hy'⟩,hk',hA⟩))
  have hcross:=cubic_fixed_height_cross_pair_bound F hF d z hd hδ hq h2 hz hQ han k hk hkw S hSz hcap
  have hwithin:=within_trace_third_bound_if_occupied F hF d z hd (by omega) h2 hz han S hSz hs hcap
  apply (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add hcross hwithin).trans ?_))
  omega

end CR68N14

end

section

open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14

namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubicMatchResidualGrad_zero (F:MvPolynomial (Fin 4) K)(d z:Fin 4→K):
    cubicMatchResidualGrad F d z 0=0:=by
  unfold cubicMatchResidualGrad slopeTopQPoly
  simp [line_coeff_one_deriv]

theorem cubicMatchResidualGrad_smul (F:MvPolynomial (Fin 4) K)(d z r:Fin 4→K)(c:K):
    cubicMatchResidualGrad F d z (c•r)=c*cubicMatchResidualGrad F d z r:=by
  simpa [cubicMatchResidualGrad_zero] using cubicMatchResidualGrad_add_smul F d z 0 r c

theorem cubic_match_residual_frame (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K)(hlin:BinaryProjectionLinear F d)
    (hu0:u 0=0)(hu3:u 3=0)(hv0:v 0=0)(hv3:v 3=0)
    (hu:cubicMatchResidualGrad F d z u=0)(hv:cubicMatchResidualGrad F d z v≠0):
    (∀ x:K,let b:=projectionBase d z
      let r0:Fin 4→K:=![1,0,0,0]+x•u
      projectionLeading F d (z 0)*(slopeTopQPoly F d r0 v).coeff 1-
        eval d (pderiv 0 (part F 3))*(line (directionalDerivative F d) b v).coeff 1≠0) ∧
      ∃ y0:K,∀ xy∈oppositeExceptionalRays F d z u v,xy.2=y0:=by
  let b:=projectionBase d z
  let w:Fin 4→K:=![1,0,0,0]
  let δ:=projectionLeading F d (z 0)
  let η:=eval d (pderiv 0 (part F 3))
  let R:=fun r:Fin 4→K=> δ*(line (directionalDerivative F d) b r).coeff 2-
    η*((line (directionalDerivative F d) b r).coeff 1+2*η*z 3)
  let g:=cubicMatchResidualGrad F d z v
  have hR (x y:K):R (w+x•u+y•v)=R w+y*g:=by
    have hvv:=cubic_residual_affine F hF d z (x•u+y•v) hlin
      (by simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu0,hv0])
      (by simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu3,hv3])
    change R (w+(x•u+y•v))=R w+cubicMatchResidualGrad F d z (x•u+y•v) at hvv
    rw [←add_assoc,cubicMatchResidualGrad_add_smul,cubicMatchResidualGrad_smul,hu,mul_zero,zero_add] at hvv
    exact hvv
  constructor
  · intro x
    let r0:=w+x•u
    have ht:R (r0+v)=R w+g:=by simpa [r0,one_smul] using hR x 1
    have h0:R r0=R w:=by simpa [r0] using hR x 0
    have hq:=cubic_qtop_affine F d r0 v hlin hv0 hv3
    have hlin':(line (directionalDerivative F d) b (r0+v)).coeff 1=
       (line (directionalDerivative F d) b r0).coeff 1+(line (directionalDerivative F d) b v).coeff 1:=by
      simp only [line_coeff_one_deriv,Pi.add_apply,add_mul,sum_add_distrib]
    dsimp [R] at ht h0
    rw [projection_coefficient_top_identity F hF, hq, hlin'] at ht
    rw [projection_coefficient_top_identity F hF] at h0
    have he:δ*(slopeTopQPoly F d r0 v).coeff 1 -
      η*(line (directionalDerivative F d) b v).coeff 1=g:=by linear_combination ht-h0
    change δ*(slopeTopQPoly F d r0 v).coeff 1 -
      η*(line (directionalDerivative F d) b v).coeff 1≠0
    rw [he]
    exact hv
  · refine ⟨-(R w)/g,?_⟩
    intro xy hxy
    obtain ⟨hh,_⟩:=(mem_filter.mp hxy).2
    have hηxy:projectionLeadingSlope F d (crossTraceRay u v xy)=η:=by
      unfold projectionLeadingSlope
      change crossTraceRay u v xy 0*η=η
      rw [(crossTraceRay_coords u v hu0 hu3 hv0 hv3 xy).1]
      ring
    change δ*(line (directionalDerivative F d) b (crossTraceRay u v xy)).coeff 2-
      projectionLeadingSlope F d (crossTraceRay u v xy)*((line (directionalDerivative F d) b (crossTraceRay u v xy)).coeff 1+
       2*projectionLeadingSlope F d (crossTraceRay u v xy)*z 3)=0 at hh
    rw [hηxy] at hh
    change R (crossTraceRay u v xy)=0 at hh
    have hcr:crossTraceRay u v xy=w+xy.1•u+xy.2•v:=rfl
    rw [hcr,hR] at hh
    apply (eq_div_iff hv).mpr
    linear_combination hh
end CR68N14
end

section

open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def cubicMatchLevelGrad (F:MvPolynomial (Fin 4) K)(d z:Fin 4→K)(k:K)(r:Fin 4→K):K:=
 k*(line (directionalDerivative F d) (projectionBase d z) r).coeff 1+
 2*projectionLeading F d (z 0)*((line F (projectionBase d z) r).coeff 1+
 z 3*(line (directionalDerivative F d) (projectionBase d z) r).coeff 1)

theorem cubicMatchLevelGrad_add_smul (F:MvPolynomial (Fin 4) K)(d z r s:Fin 4→K)(k c:K):
    cubicMatchLevelGrad F d z k (r+c•s)=cubicMatchLevelGrad F d z k r+c*cubicMatchLevelGrad F d z k s:=by
  unfold cubicMatchLevelGrad
  simp only [line_coeff_one_deriv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  ring

theorem cubic_match_adapted_basis (F:MvPolynomial (Fin 4) K)(d z:Fin 4→K)(k:K)
    (hR:cubicMatchResidualGrad F d z ![0,1,0,0]≠0 ∨
      cubicMatchResidualGrad F d z ![0,0,1,0]≠0)
    (hG:cubicMatchLevelGrad F d z k ![0,1,0,0]≠0 ∨
      cubicMatchLevelGrad F d z k ![0,0,1,0]≠0):
    ∃ u v:Fin 4→K,u 0=0 ∧ u 3=0 ∧ v 0=0 ∧ v 3=0 ∧ u 1*v 2-u 2*v 1≠0 ∧
      cubicMatchResidualGrad F d z u=0 ∧ cubicMatchResidualGrad F d z v≠0 ∧ cubicMatchLevelGrad F d z k v≠0:=by
  let e:Fin 4→K:=![0,1,0,0]
  let f:Fin 4→K:=![0,0,1,0]
  let r:=cubicMatchResidualGrad F d z
  let g:=cubicMatchLevelGrad F d z k
  let a:=r e
  let b:=r f
  let c:=g e
  let D:=g f
  change a≠0∨b≠0 at hR
  change c≠0∨D≠0 at hG
  let u:=b•e+(-a)•f
  have hu0:u 0=0:=by simp [u,e,f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hu3:u 3=0:=by simp [u,e,f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hu1:u 1=b:=by simp [u,e,f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hu2:u 2= -a:=by simp [u,e,f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hru:r u=0:=by
    dsimp [u,r]
    rw [cubicMatchResidualGrad_add_smul,cubicMatchResidualGrad_smul]
    change b*a + (-a)*b=0
    ring
  have hem:r (e+f)=a+b:=by simpa using cubicMatchResidualGrad_add_smul F d z e f 1
  have hgm:g (e+f)=c+D:=by simpa using cubicMatchLevelGrad_add_smul F d z e f k 1
  by_cases ae:a=0
  · have bn:b≠0:=hR.resolve_left (not_ne_iff.mpr ae)
    by_cases he:D=0
    · have cn:c≠0:=hG.resolve_right (not_ne_iff.mpr he)
      refine ⟨u,e+f,hu0,hu3,by simp [e,f,Pi.add_apply],by simp [e,f,Pi.add_apply],?_,hru,?_,?_⟩
      · rw [hu1,hu2,ae];simpa [e,f,Pi.add_apply] using bn
      · change r (e+f)≠0;rw [hem,ae,zero_add];exact bn
      · change g (e+f)≠0;rw [hgm,he,add_zero];exact cn
    · refine ⟨u,f,hu0,hu3,rfl,rfl,?_,hru,bn,he⟩
      rw [hu1,hu2];simpa [f] using bn
  · by_cases ce:c=0
    · have dn:D≠0:=hG.resolve_left (not_ne_iff.mpr ce)
      by_cases be:b=0
      · refine ⟨u,e+f,hu0,hu3,by simp [e,f,Pi.add_apply],by simp [e,f,Pi.add_apply],?_,hru,?_,?_⟩
        · rw [hu1,hu2,be];simpa [e,f,Pi.add_apply] using ae
        · change r (e+f)≠0;rw [hem,be,add_zero];exact ae
        · change g (e+f)≠0;rw [hgm,ce,zero_add];exact dn
      · refine ⟨u,f,hu0,hu3,rfl,rfl,?_,hru,be,dn⟩
        rw [hu1,hu2];simpa [f] using be
    · refine ⟨u,e,hu0,hu3,rfl,rfl,?_,hru,ae,ce⟩
      rw [hu1,hu2];simpa [e] using ae

end CR68N14
end

section

namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_opposite_eta_zero_relations (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K)(hd:BaseSingular F d)(hr3:r 3=0)(hq:4 < Fintype.card K)
    (hz:eval z F=0)(k:K)(hk:k≠0)(hw:secantSigned F d z= -k)
    (hη:projectionLeadingSlope F d r=0)(h2:(2:K)≠0)
    (ν:K)(hν:ν∈fixedHeightRegularDirections F d z r k):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let C0:=P.coeff 1+z 3*Q.coeff 1
    let B0:=P.coeff 2+z 3*Q.coeff 2
    Q.coeff 2≠0 ∧ -k*Q.coeff 2*ν-2*k*P.coeff 3-Q.coeff 2*C0=0 ∧
      P.coeff 3*(k^2*Q.coeff 1+2*δ*k*C0)+Q.coeff 2*(δ*C0^2-k^2*B0)=0:=by
  intro b δ Q P C0 B0
  obtain ⟨hR,hS,hA⟩:=cross_fixed_level_relations F hF d z r hd hr3 hq hz k ν hν
  simp only [hη,zero_mul,mul_zero,add_zero,sub_zero,neg_zero,zero_add,hw] at hR hS hA
  change δ*Q.coeff 2*ν^2+2*(δ*P.coeff 3)*ν+Q.coeff 1*P.coeff 3-Q.coeff 2*B0=0 at hR
  change -k*Q.coeff 2*ν+(-k-k)*P.coeff 3-Q.coeff 2*C0=0 at hS
  change P.coeff 3+ν*Q.coeff 2≠0 at hA
  refine ⟨?_,by linear_combination hS,?_⟩
  · intro hq0
    rw [hq0,mul_zero,add_zero] at hA
    have he:2*k*P.coeff 3=0:=by rw [hq0] at hS;linear_combination -hS
    exact mul_ne_zero (mul_ne_zero h2 hk) hA he
  · linear_combination k^2*hR+(δ*k*ν-δ*C0)*hS

theorem cubic_opposite_eta_zero_nu_unique (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K)(hd:BaseSingular F d)(hr3:r 3=0)(hq:4 < Fintype.card K)
    (hz:eval z F=0)(k:K)(hk:k≠0)(hw:secantSigned F d z= -k)
    (hη:projectionLeadingSlope F d r=0)(h2:(2:K)≠0):
    (fixedHeightRegularDirections F d z r k).card ≤ 1:=by
  apply card_le_one.mpr
  intro ν hν ν' hν'
  obtain ⟨hq0,hS,_⟩:=cubic_opposite_eta_zero_relations F hF d z r hd hr3 hq hz k hk hw hη h2 ν hν
  obtain ⟨_,hS',_⟩:=cubic_opposite_eta_zero_relations F hF d z r hd hr3 hq hz k hk hw hη h2 ν' hν'
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show k*(line (directionalDerivative F d) (projectionBase d z) r).coeff 2*(ν-ν')=0 by
    linear_combination hS'-hS)).resolve_left (mul_ne_zero hk hq0))

end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_opposite_eta_zero_y_count (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K)(hd:BaseSingular F d)(hq:4 < Fintype.card K)
    (hz:eval z F=0)(hu0:u 0=0)(hu3:u 3=0)(hv0:v 0=0)(hv3:v 3=0)
    (hlin:BinaryProjectionLinear F d)(hv:eval v (part F 3)≠0)
    (h2:(2:K)≠0)(k:K)(hk:k≠0)(hw:secantSigned F d z= -k)
    (hη0:eval d (pderiv 0 (part F 3))=0)
    (hg:cubicMatchLevelGrad F d z k v≠0)(x:K):
    (fixedHeightProjectedY F d z u v k x).card ≤ 4:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let r0:Fin 4→K:=![1,0,0,0]+x•u
  let q:=slopeTopQPoly F d r0 v
  let p:=slopeTopPPoly F r0 v
  let q1:=slopeCoeffOnePoly (directionalDerivative F d) b r0 v
  let p2:=slopeF2Poly F b r0 v
  let p1:=slopeCoeffOnePoly F b r0 v
  let C0:=p1+Polynomial.C (z 3)*q1
  let B0:=p2+Polynomial.C (z 3)*q
  let R:=p*(Polynomial.C (k^2)*q1+Polynomial.C (2*δ*k)*C0)+q*(Polynomial.C δ*C0^2-Polynomial.C (k^2)*B0)
  have hq2:=slopeTopQ_top F d r0 v
  have hzero:q.coeff 2=0:=hq2.coeff.trans (hlin v hv0 hv3)
  have hqdeg:q.natDegree ≤ 1:=by
    by_contra! hh
    have hdeg:q.natDegree=2:=by have h:=hq2.deg;change q.natDegree ≤ 2 at h;omega
    have hn:q≠0:=by intro hh;rw [hh,Polynomial.natDegree_zero] at hdeg;omega
    exact leadingCoeff_ne_zero.mpr hn (by rw [←coeff_natDegree,hdeg,hzero])
  have hpT:=slopeTopP_top F r0 v
  have hqT:=TopBound.of_degree hqdeg
  have hq1:=slopeCoeffOne_top (directionalDerivative F d) b r0 v
  have hp2:=slopeF2_top F hF b r0 v hq
  have hp1:=slopeCoeffOne_top F b r0 v
  have hC:=hp1.add (hq1.scale (z 3))
  have hB:=hp2.add ((hqT.scale (z 3)).pad (show 1 < 2 by decide))
  have hL:TopBound 4 R (eval v (part F 3)*(k*(cubicMatchLevelGrad F d z k v))) :=by
    have hL:TopBound 1 (Polynomial.C (k^2)*q1+Polynomial.C (2*δ*k)*C0)
        (k*(cubicMatchLevelGrad F d z k v)):=by
      convert (hq1.scale (k^2)).add (hC.scale (2*δ*k)) using 1 <;> simp only [cubicMatchLevelGrad,δ,b] <;> ring
    have hD:=((hC.sq.scale δ).sub (hB.scale (k^2)))
    have he:= (hpT.mul hL).add ((hqT.mul hD).pad (show 3 < 4 by decide))
    simpa [R,C0,B0,p,p1,p2,q1] using he
  have hRn:R≠0:=by
    intro he
    have h:=hL.coeff
    rw [he,Polynomial.coeff_zero] at h
    exact mul_ne_zero hv (mul_ne_zero hk hg) h.symm
  apply (card_le_card (t:=R.roots.toFinset) ?_).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hL.deg))
  intro y hy
  obtain ⟨ν,hν⟩:=(mem_filter.mp hy).2
  let r:=crossTraceRay u v (x,y)
  have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)
  have hη:projectionLeadingSlope F d r=0:=by unfold projectionLeadingSlope;rw [hη0,mul_zero]
  have hh:=(cubic_opposite_eta_zero_relations F hF d z r hd hr.2 hq hz k hk hw hη h2 ν hν).2.2
  let Q:=line (directionalDerivative F d) b r
  let P:=line F b r
  have he:r0+y•v=r:=rfl
  apply Multiset.mem_toFinset.mpr
  rw [Polynomial.mem_roots hRn,Polynomial.IsRoot.def]
  change R.eval y=0
  simp only [R,C0,B0,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow]
  rw [show q.eval y=Q.coeff 2 from (slopeTopQPoly_eval F hF d b r0 v y).trans (by rw [he]),
      show p.eval y=P.coeff 3 from (slopeTopPPoly_eval F hF b r0 v y).trans (by rw [he]),
      show q1.eval y=Q.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he]),
      show p2.eval y=P.coeff 2 from (slopeF2Poly_eval F hF b r0 v hq y).trans (by rw [he]),
      show p1.eval y=P.coeff 1 from (slopeCoeffOnePoly_eval F b r0 v y).trans (by rw [he])]
  exact hh

end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_opposite_eta_zero_direction_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0) (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (h2:(2:K)≠0)
    (k:K) (hk:k≠0) (hw:secantSigned F d z= -k)
    (hη0:eval d (pderiv 0 (part F 3))=0) (hg:cubicMatchLevelGrad F d z k v≠0)
    (hlin:BinaryProjectionLinear F d)(hv:eval v (part F 3)≠0):
    (crossFixedHeightDirections F d z u v k).card ≤ 4*Fintype.card K:=by
  classical
  let E:=fun x y:K=>fixedHeightRegularDirections F d z (crossTraceRay u v (x,y)) k
  let Y:=fun x:K=>fixedHeightProjectedY F d z u v k x
  let L:Finset ((K×K)×K):=(univ:Finset K).biUnion fun x=>(Y x).biUnion fun y=>
    (E x y).image fun ν=>((x,y),ν)
  have hsub:crossFixedHeightDirections F d z u v k⊆L:=by
    intro a ha
    obtain ⟨xy,_,ha'⟩:=mem_biUnion.mp ha
    obtain ⟨ν,hν,rfl⟩:=mem_image.mp ha'
    exact mem_biUnion.mpr ⟨xy.1,mem_univ _,mem_biUnion.mpr
      ⟨xy.2,mem_filter.mpr ⟨mem_univ _,⟨ν,hν⟩⟩,mem_image.mpr ⟨ν,hν,rfl⟩⟩⟩
  have hL(x:K):((Y x).biUnion fun y=>(E x y).image fun ν=>((x,y),ν)).card ≤ 4:=by
    calc
      _ ≤ ∑ y∈Y x,((E x y).image fun ν=>((x,y),ν)).card:=card_biUnion_le
      _ ≤ ∑ y∈Y x,1:=sum_le_sum fun y _=>card_image_le.trans
        (cubic_opposite_eta_zero_nu_unique F hF d z _ hd (crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)).2 hq hz k hk hw
          (by unfold projectionLeadingSlope;rw [hη0,mul_zero]) h2)
      _=(Y x).card:=by simp
      _ ≤ 4:=cubic_opposite_eta_zero_y_count F hF d z u v hd hq hz hu0 hu3 hv0 hv3 hlin hv h2 k hk hw hη0 hg x
  calc
    _ ≤ L.card:=card_le_card hsub
    _ ≤ ∑ x:K,((Y x).biUnion fun y=>(E x y).image fun ν=>((x,y),ν)).card:=card_biUnion_le
    _ ≤ ∑ x:K,4:=sum_le_sum fun x _=>hL x
    _=4*Fintype.card K:=by simp [mul_comm]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section
open Polynomial
namespace CR68N4
variable {K:Type*} [Field K]

end CR68N4
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N5 CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem delta_zero_fixed_height_nu_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0) (hq:4 < Fintype.card K)
    (hη:projectionLeadingSlope F d r≠0)
    (hz:eval z F=0) (k:K) (hk:k≠0) (hkw:k^2≠(secantSigned F d z)^2):
    (fixedHeightRegularDirections F d z r k).card ≤ 2:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let η:=projectionLeadingSlope F d r
  let Q:=line (directionalDerivative F d) b r
  let P:=line F b r
  let a:=Q.coeff 1+2*η*z 3
  let B0:=P.coeff 2+z 3*Q.coeff 2
  let C0:=P.coeff 1+z 3*Q.coeff 1+η*(z 3)^2
  let w:=secantSigned F d z
  let R:=quadratic (δ*Q.coeff 2-η*a) (2*(δ*P.coeff 3-η*B0)) (a*P.coeff 3-Q.coeff 2*B0)
  let T:=quadratic (-η*(w+k)) (-k*Q.coeff 2-2*η*C0) ((w-k)*P.coeff 3-Q.coeff 2*C0)
  have hrootT:∀ ν∈fixedHeightRegularDirections F d z r k,T.eval ν=0:=by
    intro ν hν
    have hh:=(cross_fixed_level_relations F hF d z r hd hr3 hq hz k ν hν).2.1
    simp [T,quadratic,C0,δ,η,Q,P,w,b]
    linear_combination hh
  have hboundT(hT:T≠0):(fixedHeightRegularDirections F d z r k).card ≤ 2:=by
    apply (card_le_card (t:=T.roots.toFinset) ?_).trans
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' T).trans (quadratic_degree ..))
    · intro ν hν
      exact Multiset.mem_toFinset.mpr (Polynomial.mem_roots hT |>.mpr (hrootT ν hν))
  have hwk:w+k≠0:=by intro h;apply hkw;linear_combination (k-w)*h
  apply hboundT
  intro he
  have hh:=congrArg (fun U:Polynomial K=>U.coeff 2) he
  simp only [T,quadratic_coeff2,Polynomial.coeff_zero] at hh
  exact (mul_ne_zero (neg_ne_zero.mpr hη) hwk) hh

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem same_sign_direction_equations (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0)
    (ν:K) (hν:ν∈fixedHeightRegularDirections F d z r (secantSigned F d z)):
    let b:=projectionBase d z
    let δ:=projectionLeading F d (z 0)
    let η:=projectionLeadingSlope F d r
    let Q:=line (directionalDerivative F d) b r
    2*δ*ν+Q.coeff 1+2*η*z 3=0 ∧ 2*η*ν+Q.coeff 2=0:=by
  intro b δ η Q
  obtain ⟨t,u,ht,hu,htu,_,_,hWt,hWu,_⟩:=(mem_fixedHeightRegularDirections F d z r _ ν).mp hν
  rw [cross_secant_signed_quadratic F hF d z r hd hr3 ν t] at hWt
  rw [cross_secant_signed_quadratic F hF d z r hd hr3 ν u] at hWu
  let W:=2*δ*ν+Q.coeff 1+2*η*z 3
  let V:=2*η*ν+Q.coeff 2
  have ht':t*(W+V*t)=0:=by dsimp [W,V];linear_combination hWt
  have hu':u*(W+V*u)=0:=by dsimp [W,V];linear_combination hWu
  have hT:W+V*t=0:=(mul_eq_zero.mp ht').resolve_left ht
  have hU:W+V*u=0:=(mul_eq_zero.mp hu').resolve_left hu
  have hV:V=0:=(mul_eq_zero.mp (show V*(t-u)=0 by linear_combination hT-hU)).resolve_right (sub_ne_zero.mpr htu)
  exact ⟨by linear_combination hT-t*hV,hV⟩

lemma same_sign_nu_unique (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K) (hd:BaseSingular F d) (hr3:r 3=0)
    (h2:(2:K)≠0) (hn:projectionLeading F d (z 0)≠0 ∨ projectionLeadingSlope F d r≠0):
    (fixedHeightRegularDirections F d z r (secantSigned F d z)).card ≤ 1:=by
  classical
  apply card_le_one.mpr
  intro ν hν ν' hν'
  obtain ⟨hW,hV⟩:=same_sign_direction_equations F hF d z r hd hr3 ν hν
  obtain ⟨hW',hV'⟩:=same_sign_direction_equations F hF d z r hd hr3 ν' hν'
  rcases hn with hδ|hη
  · have hh:2*projectionLeading F d (z 0)*(ν-ν')=0:=by linear_combination hW-hW'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 hδ))
  · have hh:2*projectionLeadingSlope F d r*(ν-ν')=0:=by linear_combination hV-hV'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 hη))

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem same_sign_cross_direction_count_of_bounds (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0) (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (N:ℕ) (hY:∀ x:K,(fixedHeightProjectedY F d z u v (secantSigned F d z) x).card ≤ N)
    (hNu:∀ x y:K,(fixedHeightRegularDirections F d z (crossTraceRay u v (x,y)) (secantSigned F d z)).card ≤ 1):
    (crossFixedHeightDirections F d z u v (secantSigned F d z)).card ≤ N*Fintype.card K:=by
  classical
  let E:=fun x y:K=>fixedHeightRegularDirections F d z (crossTraceRay u v (x,y)) (secantSigned F d z)
  let Y:=fun x:K=>fixedHeightProjectedY F d z u v (secantSigned F d z) x
  let L:Finset ((K×K)×K):=(univ:Finset K).biUnion fun x=>(Y x).biUnion fun y=>
    (E x y).image fun ν=>((x,y),ν)
  have hsub:crossFixedHeightDirections F d z u v (secantSigned F d z)⊆L:=by
    intro a ha
    obtain ⟨xy,_,ha'⟩:=mem_biUnion.mp ha
    obtain ⟨ν,hν,rfl⟩:=mem_image.mp ha'
    exact mem_biUnion.mpr ⟨xy.1,mem_univ _,mem_biUnion.mpr
      ⟨xy.2,mem_filter.mpr ⟨mem_univ _,⟨ν,hν⟩⟩,mem_image.mpr ⟨ν,hν,rfl⟩⟩⟩
  have hL(x:K):((Y x).biUnion fun y=>(E x y).image fun ν=>((x,y),ν)).card ≤ N:=by
    calc
      _ ≤ ∑ y∈Y x,((E x y).image fun ν=>((x,y),ν)).card:=card_biUnion_le
      _ ≤ ∑ y∈Y x,1:=sum_le_sum fun y _=>card_image_le.trans (hNu x y)
      _=(Y x).card:=by simp
      _ ≤ N:=hY x
  calc
    _ ≤ L.card:=card_le_card hsub
    _ ≤ ∑ x:K,((Y x).biUnion fun y=>(E x y).image fun ν=>((x,y),ν)).card:=card_biUnion_le
    _ ≤ ∑ x:K,N:=sum_le_sum fun x _=>hL x
    _=N*Fintype.card K:=by simp [mul_comm]
end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_same_sign_y_count (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K)(hd:BaseSingular F d)(hlin:BinaryProjectionLinear F d)
    (hu0:u 0=0)(hu3:u 3=0)(hv0:v 0=0)(hv3:v 3=0)
    (hv:cubicMatchResidualGrad F d z v≠0)(x:K):
    (fixedHeightProjectedY F d z u v (secantSigned F d z) x).card ≤ 1:=by
  classical
  let b:=projectionBase d z
  let w:Fin 4→K:=![1,0,0,0]
  let δ:=projectionLeading F d (z 0)
  let η:=eval d (pderiv 0 (part F 3))
  let R:=fun r:Fin 4→K=>δ*(line (directionalDerivative F d) b r).coeff 2-
    η*((line (directionalDerivative F d) b r).coeff 1+2*η*z 3)
  have hR (y:K):R (crossTraceRay u v (x,y))=R w+x*cubicMatchResidualGrad F d z u+y*cubicMatchResidualGrad F d z v:=by
    have h:=cubic_residual_affine F hF d z (x•u+y•v) hlin
      (by simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu0,hv0])
      (by simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu3,hv3])
    change R (w+(x•u+y•v))=R w+cubicMatchResidualGrad F d z (x•u+y•v) at h
    rw [cubicMatchResidualGrad_add_smul,cubicMatchResidualGrad_smul] at h
    change R (w+x•u+y•v)=_
    simpa only [←add_assoc] using h
  have hzero (y:K)(hy:y∈fixedHeightProjectedY F d z u v (secantSigned F d z) x):
      R (crossTraceRay u v (x,y))=0:=by
    obtain ⟨ν,hν⟩:=(mem_filter.mp hy).2
    let r:=crossTraceRay u v (x,y)
    obtain ⟨hW,hV⟩:=same_sign_direction_equations F hF d z r hd
      (crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)).2 ν hν
    have hη:projectionLeadingSlope F d r=η:=by
      unfold projectionLeadingSlope
      change crossTraceRay u v (x,y) 0*η=η
      rw [(crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)).1,one_mul]
    rw [hη] at hW hV
    change R r=0
    dsimp [R,δ,b]
    linear_combination projectionLeading F d (z 0)*hV-η*hW
  apply card_le_one.mpr
  intro y hy y' hy'
  have h:=hzero y hy
  have h':=hzero y' hy'
  rw [hR] at h h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show cubicMatchResidualGrad F d z v*(y-y')=0 by
    linear_combination h-h')).resolve_left hv)

end CR68N14

end

section

open Polynomial
namespace CR68N4
variable {K:Type*}[Field K]

theorem cubic_delta_zero_res22_top (a b c d e f:Polynomial K) (aT bT cT dT eT fT:K)
    (ha:TopBound 1 a aT)(hb:TopBound 2 b bT)(hc:TopBound 4 c cT)
    (hd:TopBound 0 d dT)(he:TopBound 1 e eT)(hf:TopBound 3 f fT):
    TopBound 8 (res22 a b c d e f) ((aT*fT-cT*dT)^2):=by
  have h1:=ha.sq.mul hf.sq
  have h2:=(((ha.mul hb).mul he).mul hf).pad (show 7 < 8 by decide)
  have h3:=((ha.mul hc).mul he.sq).pad (show 7 < 8 by decide)
  have h4:=((((TopBound.ofNat (K:=K) 2).mul ha).mul hc).mul hd).mul hf
  have h5:=((hb.sq.mul hd).mul hf).pad (show 7 < 8 by decide)
  have h6:=(((hb.mul hc).mul hd).mul he).pad (show 7 < 8 by decide)
  have h7:=hc.sq.mul hd.sq
  have hh:=((((((h1.sub h2).add h3).sub h4).add h5).sub h6).add h7)
  convert hh using 1 <;> simp [res22] <;> ring

theorem cubic_delta_zero_fixed_height_top (eta h w k qT pT q1T p2T p1T:K)
    (q p q1 p2 p1:Polynomial K)(hq:TopBound 1 q qT)(hp:TopBound 3 p pT)
    (hq1:TopBound 1 q1 q1T)(hp2:TopBound 2 p2 p2T)(hp1:TopBound 1 p1 p1T):
    TopBound 8 (fixedHeightPoly 0 eta h w k q p q1 p2 p1)
      ((2*eta*k*q1T*pT)^2):=by
  let a:=q1+C (2*eta*h)
  let B0:=p2+C h*q
  let C0:=p1+C h*q1+C (eta*h^2)
  have ha:TopBound 1 a q1T:=by simpa [a] using hq1.add ((TopBound.const (2*eta*h)).pad (show 0 < 1 by decide))
  have hB:TopBound 2 B0 p2T:=by simpa [B0] using hp2.add ((hq.scale h).pad (show 1 < 2 by decide))
  have hC:TopBound 1 C0 (p1T+h*q1T):=by
    simpa only [C0,add_zero] using (hp1.add (hq1.scale h)).add ((TopBound.const (eta*h^2)).pad (show 0 < 1 by decide))
  have hA:TopBound 1 (-C eta*a) (-eta*q1T):=by simpa [map_neg,neg_mul] using ha.scale (-eta)
  have hD:TopBound 2 (C (2:K)*(-C eta*B0)) (2*(-eta*p2T)):=by simpa [map_neg,neg_mul] using (hB.scale (-eta)).scale 2
  have hE:TopBound 4 (a*p-q*B0) (q1T*pT):=by simpa using (ha.mul hp).sub ((hq.mul hB).pad (show 3 < 4 by decide))
  have hG:=TopBound.const (-eta*(w+k))
  have hH:TopBound 1 (-C k*q-C (2*eta)*C0) (-k*qT-2*eta*(p1T+h*q1T)):=by
    simpa [map_neg,neg_mul] using (hq.scale (-k)).sub (hC.scale (2*eta))
  have hI:TopBound 3 (C (w-k)*p-q*C0) ((w-k)*pT):=by
    simpa using (hp.scale (w-k)).sub ((hq.mul hC).pad (show 2 < 3 by decide))
  have hh:=cubic_delta_zero_res22_top _ _ _ _ _ _ _ _ _ _ _ _ hA hD hE hG hH hI
  have he:fixedHeightPoly 0 eta h w k q p q1 p2 p1=
    res22 (-C eta*a) (C (2:K)*(-C eta*B0)) (a*p-q*B0)
      (C (-eta*(w+k))) (-C k*q-C (2*eta)*C0) (C (w-k)*p-q*C0):=by
    simp [fixedHeightPoly,a,B0,C0,neg_mul]
  rw [he]
  refine ⟨hh.deg,?_⟩
  rw [hh.coeff]
  ring

theorem cubic_delta_zero_constant_a_res22_top (a b c d e f:Polynomial K) (aT bT cT dT eT fT:K)
    (ha:TopBound 0 a aT)(hb:TopBound 2 b bT)(hc:TopBound 3 c cT)
    (hd:TopBound 0 d dT)(he:TopBound 1 e eT)(hf:TopBound 3 f fT):
    TopBound 7 (res22 a b c d e f) (bT^2*dT*fT):=by
  have h1:=(ha.sq.mul hf.sq).pad (show 6 < 7 by decide)
  have h2:=(((ha.mul hb).mul he).mul hf).pad (show 6 < 7 by decide)
  have h3:=((ha.mul hc).mul he.sq).pad (show 5 < 7 by decide)
  have h4:=(((((TopBound.ofNat (K:=K) 2).mul ha).mul hc).mul hd).mul hf).pad (show 6 < 7 by decide)
  have h5:=(hb.sq.mul hd).mul hf
  have h6:=(((hb.mul hc).mul hd).mul he).pad (show 6 < 7 by decide)
  have h7:=(hc.sq.mul hd.sq).pad (show 6 < 7 by decide)
  simpa [res22] using ((((((h1.sub h2).add h3).sub h4).add h5).sub h6).add h7)

theorem cubic_delta_zero_constant_a_top (eta h w k qT pT q1T p2T p1T:K)
    (q p q1 p2 p1:Polynomial K)(hq:TopBound 1 q qT)(hp:TopBound 3 p pT)
    (hq1:TopBound 0 q1 q1T)(hp2:TopBound 2 p2 p2T)(hp1:TopBound 1 p1 p1T):
    TopBound 7 (fixedHeightPoly 0 eta h w k q p q1 p2 p1)
      (-4*eta^3*p2T^2*(w^2-k^2)*pT):=by
  let a:=q1+C (2*eta*h)
  let B0:=p2+C h*q
  let C0:=p1+C h*q1+C (eta*h^2)
  have ha:TopBound 0 a (q1T+2*eta*h):=hq1.add (TopBound.const _)
  have hB:TopBound 2 B0 p2T:=by simpa [B0] using hp2.add ((hq.scale h).pad (show 1 < 2 by decide))
  have hC:TopBound 1 C0 p1T:=by
    simpa only [C0,add_zero] using (hp1.add ((hq1.scale h).pad (show 0 < 1 by decide))).add ((TopBound.const (eta*h^2)).pad (show 0 < 1 by decide))
  have hA:TopBound 0 (-C eta*a) (-eta*(q1T+2*eta*h)):=by simpa [map_neg,neg_mul] using ha.scale (-eta)
  have hD:TopBound 2 (C (2:K)*(-C eta*B0)) (2*(-eta*p2T)):=by simpa [map_neg,neg_mul] using (hB.scale (-eta)).scale 2
  have hE:TopBound 3 (a*p-q*B0) ((q1T+2*eta*h)*pT-qT*p2T):=(ha.mul hp).sub (hq.mul hB)
  have hG:=TopBound.const (-eta*(w+k))
  have hH:TopBound 1 (-C k*q-C (2*eta)*C0) (-k*qT-2*eta*p1T):=by
    simpa [map_neg,neg_mul] using (hq.scale (-k)).sub (hC.scale (2*eta))
  have hI:TopBound 3 (C (w-k)*p-q*C0) ((w-k)*pT):=by
    simpa using (hp.scale (w-k)).sub ((hq.mul hC).pad (show 2 < 3 by decide))
  have hh:=cubic_delta_zero_constant_a_res22_top _ _ _ _ _ _ _ _ _ _ _ _ hA hD hE hG hH hI
  have he:fixedHeightPoly 0 eta h w k q p q1 p2 p1=
    res22 (-C eta*a) (C (2:K)*(-C eta*B0)) (a*p-q*B0)
      (C (-eta*(w+k))) (-C k*q-C (2*eta)*C0) (C (w-k)*p-q*C0):=by
    simp [fixedHeightPoly,a,B0,C0,neg_mul]
  rw [he]
  refine ⟨hh.deg,?_⟩
  rw [hh.coeff]
  ring

end CR68N4
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_delta_zero_projected_y_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hδ:projectionLeading F d (z 0)=0) (hlin:BinaryProjectionLinear F d)
    (hη:eval d (pderiv 0 (part F 3))≠0)(h2:(2:K)≠0)
    (k:K)(hk:k≠0)(hkw:k^2≠(secantSigned F d z)^2)(hv:eval v (part F 3)≠0)
    (hgood:(line (directionalDerivative F d) (projectionBase d z) v).coeff 1≠0 ∨
       ((line (directionalDerivative F d) (projectionBase d z) v).coeff 1=0 ∧
         (line F (projectionBase d z) v).coeff 2≠0)) (x:K):
    (fixedHeightProjectedY F d z u v k x).card ≤ 8:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let η:=eval d (pderiv 0 (part F 3))
  let w:=secantSigned F d z
  let r0:Fin 4→K:=![1,0,0,0]+x•u
  let q:=slopeTopQPoly F d r0 v
  let p:=slopeTopPPoly F r0 v
  let q1:=slopeCoeffOnePoly (directionalDerivative F d) b r0 v
  let p2:=slopeF2Poly F b r0 v
  let p1:=slopeCoeffOnePoly F b r0 v
  let R:=fixedHeightPoly δ η (z 3) w k q p q1 p2 p1
  have hq2:=slopeTopQ_top F d r0 v
  have hzero:q.coeff 2=0:=hq2.coeff.trans (hlin v hv0 hv3)
  have hqdeg:q.natDegree ≤ 1:=by
    by_contra! hh
    have hdeg:q.natDegree=2:=by have h:=hq2.deg;change q.natDegree ≤ 2 at h;omega
    have hn:q≠0:=by intro hh;rw [hh,Polynomial.natDegree_zero] at hdeg;omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hn (by rw [←Polynomial.coeff_natDegree,hdeg,hzero])
  have hpT:=slopeTopP_top F r0 v
  have hq1T:=slopeCoeffOne_top (directionalDerivative F d) b r0 v
  have hp2T:=slopeF2_top F hF b r0 v hq
  have hkw':w^2≠k^2:=Ne.symm hkw
  have hR:R≠0∧R.natDegree ≤ 8:=by
    rw [show R=fixedHeightPoly 0 η (z 3) w k q p q1 p2 p1 by simp [R,δ,hδ]]
    rcases hgood with hG|⟨hG,hB⟩
    · have hh:=cubic_delta_zero_fixed_height_top η (z 3) w k _ _ _ _ _ q p q1 p2 p1
        (TopBound.of_degree hqdeg) hpT hq1T hp2T (slopeCoeffOne_top F b r0 v)
      refine ⟨?_,hh.deg⟩
      intro hzR
      have hc:=hh.coeff
      rw [hzR,Polynomial.coeff_zero] at hc
      exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hη) hk) hG) hv) hc.symm
    · have hq1deg:q1.natDegree ≤ 0:=by
        by_contra! hn
        have hdeg:q1.natDegree=1:=by have hh:=hq1T.deg;change q1.natDegree ≤ 1 at hh;omega
        have hnq:q1≠0:=by intro h;rw [h,Polynomial.natDegree_zero] at hdeg;omega
        have hcoeff:q1.coeff 1=0:=hq1T.coeff.trans hG
        exact Polynomial.leadingCoeff_ne_zero.mpr hnq (by rw [←Polynomial.coeff_natDegree,hdeg,hcoeff])
      have hh:=cubic_delta_zero_constant_a_top η (z 3) w k _ _ _ _ _ q p q1 p2 p1
        (TopBound.of_degree hqdeg) hpT (TopBound.of_degree hq1deg) hp2T (slopeCoeffOne_top F b r0 v)
      refine ⟨?_,hh.deg.trans (by decide)⟩
      intro hzR
      have hc:=hh.coeff
      rw [hzR,Polynomial.coeff_zero] at hc
      have h4:(4:K)≠0:=by simpa only [show (4:K)=2^2 by ring] using pow_ne_zero 2 h2
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4) (pow_ne_zero 3 hη)) (pow_ne_zero 2 hB))
        (sub_ne_zero.mpr hkw')) hv hc.symm
  have hRn:=hR.1
  have hsub:fixedHeightProjectedY F d z u v k x⊆R.roots.toFinset:=by
    intro y hy
    obtain ⟨ν,hν⟩:=(mem_filter.mp hy).2
    let r:=crossTraceRay u v (x,y)
    have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)
    have hη:projectionLeadingSlope F d r=η:=by unfold projectionLeadingSlope;change crossTraceRay u v (x,y) 0*eval d (pderiv 0 (part F 3))=η;rw [hr.1];simp [η]
    obtain ⟨hR',hS',hA⟩:=cross_fixed_level_relations F hF d z r hd hr.2 hq hz k ν hν
    simp only [hη] at hR' hS'
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let a:=Q.coeff 1+2*η*z 3
    let B0:=P.coeff 2+z 3*Q.coeff 2
    let C0:=P.coeff 1+z 3*Q.coeff 1+η*(z 3)^2
    have he:r0+y•v=r:=rfl
    have hh:=res22_common_root (δ*Q.coeff 2-η*a) (2*(δ*P.coeff 3-η*B0)) (a*P.coeff 3-Q.coeff 2*B0)
      (-η*(w+k)) (-k*Q.coeff 2-2*η*C0) ((w-k)*P.coeff 3-Q.coeff 2*C0) ν
      (by dsimp [a,B0,Q,P,b,δ];linear_combination hR') (by dsimp [C0,Q,P,b,w];linear_combination hS')
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hRn,Polynomial.IsRoot.def]
    change R.eval y=0
    simp only [R,fixedHeightPoly,res22,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_neg]
    rw [show q.eval y=Q.coeff 2 from (slopeTopQPoly_eval F hF d b r0 v y).trans (by rw [he]),
      show p.eval y=P.coeff 3 from (slopeTopPPoly_eval F hF b r0 v y).trans (by rw [he]),
      show q1.eval y=Q.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he]),
      show p2.eval y=P.coeff 2 from (slopeF2Poly_eval F hF b r0 v hq y).trans (by rw [he]),
      show p1.eval y=P.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he])]
    simpa [res22,a,B0,C0,mul_assoc] using hh
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hR.2))

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_delta_zero_direction_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0) (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hδ:projectionLeading F d (z 0)=0) (hη:eval d (pderiv 0 (part F 3))≠0)
    (k:K) (hk:k≠0) (hkw:k^2≠(secantSigned F d z)^2)
    (hlin:BinaryProjectionLinear F d)(h2:(2:K)≠0)(hv:eval v (part F 3)≠0)
    (hgood:(line (directionalDerivative F d) (projectionBase d z) v).coeff 1≠0 ∨
       ((line (directionalDerivative F d) (projectionBase d z) v).coeff 1=0 ∧
         (line F (projectionBase d z) v).coeff 2≠0)):
    (crossFixedHeightDirections F d z u v k).card ≤ 16*Fintype.card K:=by
  classical
  let E:=fun x y:K=>fixedHeightRegularDirections F d z (crossTraceRay u v (x,y)) k
  let Y:=fun x:K=>fixedHeightProjectedY F d z u v k x
  let L:Finset ((K×K)×K):=(univ:Finset K).biUnion fun x=>(Y x).biUnion fun y=>
    (E x y).image fun ν=>((x,y),ν)
  have hsub:crossFixedHeightDirections F d z u v k⊆L:=by
    intro a ha
    obtain ⟨xy,_,ha'⟩:=mem_biUnion.mp ha
    obtain ⟨ν,hν,rfl⟩:=mem_image.mp ha'
    exact mem_biUnion.mpr ⟨xy.1,mem_univ _,mem_biUnion.mpr
      ⟨xy.2,mem_filter.mpr ⟨mem_univ _,⟨ν,hν⟩⟩,mem_image.mpr ⟨ν,hν,rfl⟩⟩⟩
  have hL(x:K):((Y x).biUnion fun y=>(E x y).image fun ν=>((x,y),ν)).card ≤ 16:=by
    calc
      _ ≤ ∑ y∈Y x,((E x y).image fun ν=>((x,y),ν)).card:=card_biUnion_le
      _ ≤ ∑ y∈Y x,2:=sum_le_sum fun y _=>(card_image_le.trans
        (delta_zero_fixed_height_nu_count F hF d z _ hd (crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)).2 hq (by unfold projectionLeadingSlope;rw [(crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)).1,one_mul];exact hη) hz k hk hkw))
      _=2*(Y x).card:=by simp [mul_comm]
      _ ≤ 16:=Nat.mul_le_mul_left 2 (cubic_delta_zero_projected_y_count F hF d z u v hd hq hz hu0 hu3 hv0 hv3 hδ hlin hη h2 k hk hkw hv hgood x)
  calc
    _ ≤ L.card:=card_le_card hsub
    _ ≤ ∑ x:K,((Y x).biUnion fun y=>(E x y).image fun ν=>((x,y),ν)).card:=card_biUnion_le
    _ ≤ ∑ x:K,16:=sum_le_sum fun x _=>hL x
    _=16*Fintype.card K:=by simp [mul_comm]

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_delta_zero_global_pair_bound (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K) (hd:BaseSingular F d) (hδ:projectionLeading F d (z 0)=0) (hq:8 < Fintype.card K)
    (hz:eval z F=0) (hQ:BinaryProjectionLinear F d)
    (hη:eval d (pderiv 0 (part F 3))≠0)
    (h2:(2:K)≠0)
    (hgood:∃ r:Fin 4→K,r 0=0 ∧ r 3=0 ∧
      ((line (directionalDerivative F d) (projectionBase d z) r).coeff 1≠0 ∨
        ((line (directionalDerivative F d) (projectionBase d z) r).coeff 1=0 ∧
          (line F (projectionBase d z) r).coeff 2≠0)))
    (han:∀ r:Fin 4→K,r 0=0→ r 3=0→ r≠0→ eval r (part F 3)≠0)
    (k:K) (hk:k≠0) (hkw:k^2≠(secantSigned F d z)^2)
    (S:Finset (Fin 4→K)) (hSz:∀ x∈S,eval x F=0) (hs:∀ x∈S,¬SingularTrace F (x 0))
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightGlobalPairs F d z S k).card ≤ 32*Fintype.card K:=by
  classical
  obtain ⟨v,hv0,hv3,hG⟩:=hgood
  have hvn:v≠0:=by
    intro he
    rw [he] at hG
    have h1:(line (directionalDerivative F d) (projectionBase d z) (0:Fin 4→K)).coeff 1=0:=by rw [line_coeff_one_deriv];simp
    have h2':(line F (projectionBase d z) (0:Fin 4→K)).coeff 2=0:=by
      rw [affine_line_coeff_two F hF _ _ (by omega)]
      have hz2:eval (0:Fin 4→K) (part F 2)=0:=by
        simpa using hom_eval_smul (part F 2) 2 (part_homogeneous F 2) (0:K) d
      have hz3(j:Fin 4):eval (0:Fin 4→K) (pderiv j (part F 3))=0:=by
        simpa using hom_eval_smul (pderiv j (part F 3)) 2 ((part_homogeneous F 3).pderiv (i:=j)) (0:K) d
      simp only [hz2,hz3,mul_zero,sum_const_zero,add_zero]
    simp [h1,h2'] at hG
  have hv:=han v hv0 hv3 hvn
  have hb:∃ u:Fin 4→K,u 0=0∧u 3=0∧u 1*v 2-u 2*v 1≠0:=by
    by_cases h:v 2=0
    · have hv1:v 1≠0:=by
        intro h1
        apply hvn
        funext i;fin_cases i <;> assumption
      exact ⟨![0,0,1,0],rfl,rfl,by simpa using neg_ne_zero.mpr hv1⟩
    · exact ⟨![0,1,0,0],rfl,rfl,by simpa using h⟩
  obtain ⟨u,hu0,hu3,hdet⟩:=hb
  have hE:=cubic_delta_zero_direction_count F hF d z u v hd (by omega) hz hu0 hu3 hv0 hv3 hδ hη k hk hkw hQ h2 hv hG
  have hcross:=fixed_height_cross_pair_packing_of_count F hF d z u v hd hu0 hu3 hv0 hv3 hdet k _ hE S hSz hcap
  have hsub:fixedHeightGlobalPairs F d z S k⊆fixedHeightCrossPairs F d z S k:=by
    intro xy hxy
    obtain ⟨hxy',hk',hA⟩:=mem_filter.mp hxy
    obtain ⟨hx,hy,hW,e,t,u,he,ht,hu,htu,hx',hy'⟩:=(mem_globalEqualThroughThirdPairs F d z S xy).mp hxy'
    have he0:e 0≠0:=by
      intro he0
      have hx0:xy.1 0=z 0:=by rw [hx'];simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he0]
      exact projection_leading_nonzero F d hd _ (hs _ hx) (hx0 ▸ hδ)
    exact mem_filter.mpr ⟨(mem_crossThroughThirdPairs F d z S xy).mpr
      ⟨hx,hy,hW,e,t,u,he0,ht,hu,htu,hx',hy'⟩,hk',hA⟩
  exact (card_le_card hsub).trans (hcross.trans (by ring_nf;exact le_rfl))

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*}[Field K][Fintype K][DecidableEq K]
private def CubicDeltaCritical (F:MvPolynomial (Fin 4) K)(d z:Fin 4→K):Prop:=
  projectionLeading F d (z 0)=0∧
    ∀ v:Fin 4→K,v 0=0→v 3=0→(line F (projectionBase d z) v).coeff 2=0
private noncomputable def cubicDeltaCriticalAnchors (F:MvPolynomial (Fin 4) K)(d:Fin 4→K):Finset (Fin 4→K):=by
  classical exact univ.filter (CubicDeltaCritical F d)
theorem cubic_critical_base_unique (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z z':Fin 4→K)(hd:BaseSingular F d)(hq:4 < Fintype.card K)(h3:(3:K)≠0)
    (hη:eval d (pderiv 0 (part F 3))≠0)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0)
    (hz:CubicDeltaCritical F d z)(hz':CubicDeltaCritical F d z'):
    projectionBase d z=projectionBase d z':=by
  have hz0:projectionLeading F d (z 0)=0:=hz.1
  have hz0':projectionLeading F d (z' 0)=0:=hz'.1
  have htrace:z 0=z' 0:=by
    unfold projectionLeading at hz0 hz0'
    have he:(z 0-z' 0)*eval d (pderiv 0 (part F 3))=0:=by linear_combination hz0-hz0'
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hη)
  let b:=projectionBase d z
  let b':=projectionBase d z'
  let v:=b'-b
  have hb0:b 0=z 0:=by simp [b,projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hd.1]
  have hb0':b' 0=z' 0:=by simp [b',projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hd.1]
  have hb3:b 3=0:=(projection_base_identity d z hd.2.1).1
  have hb3':b' 3=0:=(projection_base_identity d z' hd.2.1).1
  have hv0:v 0=0:=by simp [v,Pi.sub_apply,hb0,hb0',htrace]
  have hv3:v 3=0:=by simp [v,Pi.sub_apply,hb3,hb3']
  have hF2:(line F b v).coeff 2=0:=hz.2 v hv0 hv3
  have hF2':(line F b' v).coeff 2=0:=hz'.2 v hv0 hv3
  rw [affine_line_coeff_two F hF b v hq] at hF2
  rw [affine_line_coeff_two F hF b' v hq] at hF2'
  have hsum:∑ j:Fin 4,v j*eval v (pderiv j (part F 3))=0:=by
    have heval:∑ j:Fin 4,v j*eval v (pderiv j (part F 3))=
        (∑ j:Fin 4,b' j*eval v (pderiv j (part F 3)))-(∑ j:Fin 4,b j*eval v (pderiv j (part F 3))):=by
      simp [v,Pi.sub_apply,sub_mul,sum_sub_distrib]
    rw [heval]
    linear_combination hF2'-hF2
  have hEuler:=congrArg (eval v) ((part_homogeneous F 3).sum_X_mul_pderiv)
  have hF3:eval v (part F 3)=0:=by
    have hh:∑ j:Fin 4,v j*eval v (pderiv j (part F 3))=3*eval v (part F 3):=by simpa [map_sum,map_mul,eval_X] using hEuler
    rw [hsum] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left h3
  have hv:v=0:=by by_contra hn;exact han v hv0 hv3 hn hF3
  exact (sub_eq_zero.mp hv).symm

theorem cubic_delta_critical_count (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hd:BaseSingular F d)(hq:4 < Fintype.card K)(h3:(3:K)≠0)
    (hη:eval d (pderiv 0 (part F 3))≠0)
    (han:∀ w:Fin 4→K,w 0=0→w 3=0→w≠0→eval w (part F 3)≠0):
    (cubicDeltaCriticalAnchors F d).card ≤ Fintype.card K:=by
  classical
  rw [←card_univ]
  apply card_le_card_of_injOn (fun z:Fin 4→K=>z 3) (t:=univ)
  · intro z hz;exact mem_univ _
  · intro z hz z' hz' h
    change z 3=z' 3 at h
    have hb:=cubic_critical_base_unique F hF d z z' hd hq h3 hη han (mem_filter.mp hz).2 (mem_filter.mp hz').2
    calc
      z=projectionBase d z+z 3•d:=(projection_base_identity d z hd.2.1).2
      _=projectionBase d z'+z' 3•d:=by rw [hb,h]
      _=z':=(projection_base_identity d z' hd.2.1).2.symm

theorem cubic_noncritical_delta_pair_bound (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K)(hd:BaseSingular F d)(hδ:projectionLeading F d (z 0)=0)(hq:8 < Fintype.card K)
    (hz:eval z F=0)(hQ:BinaryProjectionLinear F d)(hη:eval d (pderiv 0 (part F 3))≠0)
    (h2:(2:K)≠0)(hn:z∉cubicDeltaCriticalAnchors F d)
    (han : ∀ v : Fin 4 → K, v 0 = 0 → v 3 = 0 → v ≠ 0 → eval v (part F 3) ≠ 0)
    (k:K)(hk:k≠0)(hkw:k^2≠(secantSigned F d z)^2)
    (S:Finset (Fin 4→K))(hSz:∀ x∈S,eval x F=0)(hs:∀ x∈S,¬SingularTrace F (x 0))
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightGlobalPairs F d z S k).card ≤ 32*Fintype.card K:=by
  classical
  apply cubic_delta_zero_global_pair_bound F hF d z hd hδ hq hz hQ hη h2 _ han k hk hkw S hSz hs hcap
  have he:∃ v:Fin 4→K,v 0=0∧v 3=0∧(line F (projectionBase d z) v).coeff 2≠0:=by
    by_contra! h
    apply hn
    exact mem_filter.mpr ⟨mem_univ _,hδ,h⟩
  obtain ⟨v,hv0,hv3,hv2⟩:=he
  refine ⟨v,hv0,hv3,?_⟩
  by_cases h1:(line (directionalDerivative F d) (projectionBase d z) v).coeff 1=0
  · exact Or.inr ⟨h1,hv2⟩
  · exact Or.inl h1
end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N5 CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem choose_cubic_cross_good_basis (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K) (hd:BaseSingular F d) (hq:13 < Fintype.card K) (h2:(2:K)≠0)
    (hs:¬SingularTrace F (z 0)) (hw:secantSigned F d z≠0)
    (hlev:¬ProjectionLevelSingular F d (z 0) (projectionDiscriminant F d (projectionBase d z)))
    (hQ:BinaryProjectionLinear F d)
    (han:∀ w:Fin 4→K,w 0=0→ w 3=0→ w≠0→ eval w (part F 3)≠0):
    ∃ u v:Fin 4→K,u 0=0 ∧ u 3=0 ∧ v 0=0 ∧ v 3=0 ∧
      u 1*v 2-u 2*v 1≠0 ∧ tangentTopAt F d z v≠0 ∧ infinityTopAt F d z v≠0:=by
  classical
  let u:Fin 4→K:=![0,1,0,0]
  let v:Fin 4→K:=![0,0,1,0]
  have hu0:u 0=0:=rfl
  have hu3:u 3=0:=rfl
  have hv0:v 0=0:=rfl
  have hv3:v 3=0:=rfl
  have hdet:u 1*v 2-u 2*v 1≠0:=by simp [u,v]
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let q:=slopeTopQPoly F d u v
  let p:=slopeTopPPoly F u v
  let q1:=slopeCoeffOnePoly (directionalDerivative F d) b u v
  let p2:=slopeF2Poly F b u v
  let p1:=slopeCoeffOnePoly F b u v
  let c0:=p1+Polynomial.C (z 3)*q1
  let w:=secantSigned F d z
  let n:=Polynomial.C (-w⁻¹)*c0
  let T:=tangentPoly δ (z 3) q p q1 p2 n
  let I:=infinityPoly δ (z 3) w q p q1 p2 c0
  have hδ:δ≠0:=projection_leading_nonzero F d hd (z 0) hs
  have hqzero:q=0:=by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q (Function.injective_id (α:=K))
    · intro s
      change q.eval s=0
      rw [show q.eval s=(line (directionalDerivative F d) b (u+s•v)).coeff 2 from slopeTopQPoly_eval F hF d b u v s,projection_coefficient_top_identity F hF]
      exact hQ _ (by simp [hu0,hv0,Pi.add_apply,Pi.smul_apply,smul_eq_mul]) (by simp [hu3,hv3,Pi.add_apply,Pi.smul_apply,smul_eq_mul])
    · have hh:= (slopeTopQ_top F d u v).deg
      change q.natDegree ≤ 2 at hh
      omega
  have ⟨hpdeg,hpi⟩:=slopeTopPPoly_irred F u v hu0 hu3 hv0 hv3 hdet han
  have hq1:q1.natDegree ≤ 1:=slopeCoeffOnePoly_degree _ _ _ _
  have hp2:p2.natDegree ≤ 2:=slopeF2Poly_degree _ _ _ _
  have hc0:c0.natDegree ≤ 1:=Polynomial.natDegree_add_le_of_le (slopeCoeffOnePoly_degree _ _ _ _)
    ((Polynomial.natDegree_C_mul_le ..).trans hq1)
  have hn:n.natDegree ≤ 1:=(Polynomial.natDegree_C_mul_le ..).trans hc0
  have hnW:Polynomial.C (2*δ)*n+q1≠0:=own_level_tangent_derivative_nonzero F hF d z u v hd
    (by omega) hu0 hu3 hv0 hv3 hdet hw hlev
  have hTe:T=p*(Polynomial.C (2*δ)*n+q1):=by
    simp [T,tangentPoly,hqzero,map_mul,map_ofNat]
    ring
  have hTn:T≠0:=by rw [hTe];exact mul_ne_zero (by intro h;change p.natDegree=3 at hpdeg;rw [h,Polynomial.natDegree_zero] at hpdeg;omega) hnW
  have hTd:T.natDegree ≤ 4:=by
    rw [hTe]
    exact Polynomial.natDegree_mul_le_of_le hpdeg.le (Polynomial.natDegree_add_le_of_le ((Polynomial.natDegree_C_mul_le ..).trans hn) hq1)
  let Bad:=T.roots.toFinset
  have hBad:Bad.card ≤ 4:=(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' T).trans hTd)
  have hExists:∃ s:K,s∉Bad:=by
    by_contra! h
    have he:Bad=univ:=by ext a;simp [h a]
    rw [he,card_univ] at hBad
    omega
  obtain ⟨s,hs'⟩:=hExists
  have hTval:T.eval s≠0:=by
    intro h;apply hs';exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hTn).mpr h)
  let v':=u+s•v
  have hv'0:v' 0=0:=by simp [v',hu0,hv0,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hv'3:v' 3=0:=by simp [v',hu3,hv3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hdet':v 1*v' 2-v 2*v' 1≠0:=by
    have he:v 1*v' 2-v 2*v' 1= -(u 1*v 2-u 2*v 1):=by simp [v',Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    rw [he];exact neg_ne_zero.mpr hdet
  have hQeval:q.eval s=(line (directionalDerivative F d) b v').coeff 2:=slopeTopQPoly_eval F hF d b u v s
  have hPeval:p.eval s=(line F b v').coeff 3:=slopeTopPPoly_eval F hF b u v s
  have hQ1eval:q1.eval s=(line (directionalDerivative F d) b v').coeff 1:=slopeCoeffOnePoly_eval _ _ _ _ _
  have hP2eval:p2.eval s=(line F b v').coeff 2:=slopeF2Poly_eval F hF b u v (by omega) s
  have hP1eval:p1.eval s=(line F b v').coeff 1:=slopeCoeffOnePoly_eval _ _ _ _ _
  refine ⟨v,v',hv0,hv3,hv'0,hv'3,hdet',?_ ,?_⟩
  · intro he
    apply hTval
    simp only [T,tangentPoly,n,c0,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow]
    rw [hQeval,hPeval,hQ1eval,hP2eval,hP1eval]
    unfold tangentTopAt tangentTop at he
    dsimp [δ,w,b] at *
    linear_combination he
  · have hvn:v'≠0:=by intro he;apply hdet';simp [he]
    have hp3:(line F b v').coeff 3≠0:=by rw [line_coeff_general F b v' 3 hF]; exact han v' hv'0 hv'3 hvn
    have hq2:(line (directionalDerivative F d) b v').coeff 2=0:=by
      rw [projection_coefficient_top_identity F hF]
      exact hQ v' hv'0 hv'3
    unfold infinityTopAt infinityTop
    dsimp [δ,b,w]
    rw [hq2]
    have he:(0:K)*(0:K)=0:=by ring
    simp only [zero_mul,mul_zero,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),zero_add,add_zero,sub_zero,zero_sub]
    exact mul_ne_zero (mul_ne_zero hδ (pow_ne_zero _ hp3)) (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 hδ) hp3))

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N5 CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_equal_level_tangent_slope_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:6 < Fintype.card K)
    (hz:eval z F=0) (hw:secantSigned F d z≠0)
    (hs:¬ProjectionLevelSingular F d (z 0) (projectionDiscriminant F d (projectionBase d z)))
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hdet:u 1*v 2-u 2*v 1≠0) (hQ:BinaryProjectionLinear F d)
    (han:∀ w:Fin 4→K,w 0=0→ w 3=0→ w≠0→ eval w (part F 3)≠0):
    (equalLevelTangentSlopes F d z u v).card ≤ 4:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let q:=slopeTopQPoly F d u v
  let p:=slopeTopPPoly F u v
  let q1:=slopeCoeffOnePoly (directionalDerivative F d) b u v
  let p2:=slopeF2Poly F b u v
  let p1:=slopeCoeffOnePoly F b u v
  let w0:=secantSigned F d z
  let n:=Polynomial.C (-w0⁻¹)*(p1+Polynomial.C (z 3)*q1)
  let R:=tangentPoly δ (z 3) q p q1 p2 n
  have hqzero:q=0:=by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q (Function.injective_id (α:=K))
    · intro s
      change q.eval s=0
      rw [show q.eval s=(line (directionalDerivative F d) b (u+s•v)).coeff 2 from slopeTopQPoly_eval F hF d b u v s,projection_coefficient_top_identity F hF]
      exact hQ _ (by simp [hu0,hv0,Pi.add_apply,Pi.smul_apply,smul_eq_mul]) (by simp [hu3,hv3,Pi.add_apply,Pi.smul_apply,smul_eq_mul])
    · have hh:= (slopeTopQ_top F d u v).deg
      change q.natDegree ≤ 2 at hh
      omega
  have ⟨hpdeg,hpi⟩:=slopeTopPPoly_irred F u v hu0 hu3 hv0 hv3 hdet han
  have hq1:q1.natDegree ≤ 1:=slopeCoeffOnePoly_degree _ _ _ _
  have hp2:p2.natDegree ≤ 2:=slopeF2Poly_degree _ _ _ _
  have hn:n.natDegree ≤ 1:=(Polynomial.natDegree_C_mul_le ..).trans
    (Polynomial.natDegree_add_le_of_le (slopeCoeffOnePoly_degree _ _ _ _) ((Polynomial.natDegree_C_mul_le ..).trans hq1))
  have hnW:Polynomial.C (2*δ)*n+q1≠0:=
    own_level_tangent_derivative_nonzero F hF d z u v hd hq hu0 hu3 hv0 hv3 hdet hw hs
  have hRe:R=p*(Polynomial.C (2*δ)*n+q1):=by
    simp [R,tangentPoly,hqzero,map_mul,map_ofNat]
    ring
  have hRn:R≠0:=by rw [hRe];exact mul_ne_zero (by intro h;change p.natDegree=3 at hpdeg;rw [h,Polynomial.natDegree_zero] at hpdeg;omega) hnW
  have hRdeg:R.natDegree ≤ 4:=by
    rw [hRe]
    exact Polynomial.natDegree_mul_le_of_le hpdeg.le (Polynomial.natDegree_add_le_of_le ((Polynomial.natDegree_C_mul_le ..).trans hn) hq1)
  have hsub:equalLevelTangentSlopes F d z u v⊆R.roots.toFinset:=by
    intro s hsm
    obtain ⟨ν,t,ht,hC,hFt,hW⟩:=(mem_equalLevelTangentSlopes F d z u v s).mp hsm
    let r:=u+s•v
    have hr0:r 0=0:=by simp [r,hu0,hv0,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hr3:r 3=0:=by simp [r,hu3,hv3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    have hC':P.coeff 1+z 3*Q.coeff 1+w0*ν=0:=by
      change (line F z (r+ν•d)).coeff 1=0 at hC
      rw [tangent_cubic_coeff_one F hF d z r hd hr0 hr3 (by omega) ν] at hC
      exact hC
    have hν:ν=n.eval s:=by
      simp only [n,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C]
      rw [show p1.eval s=P.coeff 1 from slopeCoeffOnePoly_eval _ _ _ _ _,
        show q1.eval s=Q.coeff 1 from slopeCoeffOnePoly_eval _ _ _ _ _]
      have hw0:w0≠0:=hw
      field_simp [hw0]
      linear_combination hC'
    have hW':2*δ*ν+Q.coeff 1+Q.coeff 2*t=0:=by
      change secantSigned F d (z+t•(r+ν•d))=secantSigned F d z at hW
      rw [secant_signed_quadratic F hF d z r hd hr0 hr3 ν t] at hW
      have hh:t*(2*δ*ν+Q.coeff 1+Q.coeff 2*t)=0:=by linear_combination hW
      exact (mul_eq_zero.mp hh).resolve_left ht
    have hQ0:Q.coeff 0=eval b (directionalDerivative F d):=by rw [Polynomial.coeff_zero_eq_eval_zero];simp [Q,eval_line]
    have hw0:w0=2*δ*z 3+Q.coeff 0:=by rw [hQ0];rfl
    have hF':(P.coeff 3+ν*Q.coeff 2)*t+(P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2)=0:=by
      change eval (z+t•(r+ν•d)) F=0 at hFt
      rw [secant_carrier_cubic F hF d z r hd hr0 hr3 (by omega) ν t,hz] at hFt
      change (P.coeff 3+ν*Q.coeff 2)*t^3+(P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2)*t^2+
        (P.coeff 1+2*δ*z 3*ν+z 3*Q.coeff 1+ν*Q.coeff 0)*t+0=0 at hFt
      have hC'':P.coeff 1+2*δ*z 3*ν+z 3*Q.coeff 1+ν*Q.coeff 0=0:=by
        rw [hw0] at hC'
        linear_combination hC'
      rw [hC'',zero_mul,add_zero,add_zero] at hFt
      have hh:t^2*((P.coeff 3+ν*Q.coeff 2)*t+(P.coeff 2+δ*ν^2+ν*Q.coeff 1+z 3*Q.coeff 2))=0:=by linear_combination hFt
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 ht)
    have hr:(2*δ*ν+Q.coeff 1)*P.coeff 3+Q.coeff 2*(δ*ν^2-P.coeff 2-z 3*Q.coeff 2)=0:=by
      linear_combination (P.coeff 3+ν*Q.coeff 2)*hW'-Q.coeff 2*hF'
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hRn,Polynomial.IsRoot.def]
    change R.eval s=0
    simp only [R,tangentPoly,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_C]
    rw [show q.eval s=Q.coeff 2 from slopeTopQPoly_eval F hF d b u v s,
      show p.eval s=P.coeff 3 from slopeTopPPoly_eval F hF b u v s,
      show q1.eval s=Q.coeff 1 from slopeCoeffOnePoly_eval _ _ _ _ _,
      show p2.eval s=P.coeff 2 from slopeF2Poly_eval F hF b u v (by omega) s,←hν]
    exact hr
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hRdeg))

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K I:Type*} [Field K] [Fintype K] [DecidableEq K] [DecidableEq I]

theorem cubic_equal_level_degenerate_neighbor_bound (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K) (hd:BaseSingular F d) (hq:6 < Fintype.card K) (h2:(2:K)≠0)
    (hs:¬SingularTrace F (z 0)) (hw:secantSigned F d z≠0)
    (hlev:¬ProjectionLevelSingular F d (z 0) (projectionDiscriminant F d (projectionBase d z)))
    (hQ:BinaryProjectionLinear F d)
    (han:∀ w:Fin 4→K,w 0=0→ w 3=0→ w≠0→ eval w (part F 3)≠0)
    (S:Finset (Fin 4→K)) (hz:z∈S) (hSz:∀ x∈S,eval x F=0)
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (sameSignedInfinityNeighbors F d z S).card ≤ 10 ∧
    (sameSignedTangentNeighbors F d z S).card ≤ 5:=by
  classical
  let u:Fin 4→K:=![0,1,0,0]
  let v:Fin 4→K:=![0,0,1,0]
  have hu0:u 0=0:=rfl
  have hu3:u 3=0:=rfl
  have hv0:v 0=0:=rfl
  have hv3:v 3=0:=rfl
  have hdet:u 1*v 2-u 2*v 1≠0:=by simp [u,v]
  let r:=adaptedSecantRay u v
  have hvn:v≠0:=by intro h;apply hdet;simp [h]
  have hr(j:Option K):r j 0=0 ∧ r j 3=0 ∧ r j≠0:=by
    cases j with
    | none => exact ⟨hv0,hv3,hvn⟩
    | some s =>
      exact ⟨by simp [r,adaptedSecantRay,hu0,hv0,Pi.add_apply,Pi.smul_apply,smul_eq_mul],
        by simp [r,adaptedSecantRay,hu3,hv3,Pi.add_apply,Pi.smul_apply,smul_eq_mul],
        slope_basis_nonzero u v hdet s⟩
  have hnorm(x:Fin 4→K)(hx:x≠z)(hx0:x 0=z 0)(hW:secantSigned F d x=secantSigned F d z):
      ∃ j:Option K,∃ t ν:K,t≠0 ∧ x-z=t•(r j+ν•d):=by
    have hbase:=same_signed_neighbor_nonvertical F d z x hd h2 hs hx0 hx hW
    have he0:(x-z) 0=0:=by simp [Pi.sub_apply,hx0]
    exact adapted_direction_normalize d (x-z) u v hd.1 hd.2.1 he0 hbase hu0 hu3 hv0 hv3 hdet
  have hT:=cubic_equal_level_tangent_slope_count F hF d z u v hd hq (hSz z hz) hw hlev hu0 hu3 hv0 hv3 hdet hQ han
  let JT:=insert (none:Option K) ((equalLevelTangentSlopes F d z u v).image some)
  have hJT:JT.card ≤ 5:=by
    calc
      JT.card ≤ ((equalLevelTangentSlopes F d z u v).image some).card+1:=card_insert_le _ _
      _=(equalLevelTangentSlopes F d z u v).card+1:=by rw [card_image_of_injective _ (Option.some_injective K)]
      _ ≤ 5:=by omega
  constructor
  · have he:sameSignedInfinityNeighbors F d z S=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxS,hne,hx0,hW,hL⟩:=(mem_sameSignedInfinityNeighbors F d z S x).mp hx
      obtain ⟨j,t,ν,ht,hrep⟩:=hnorm x hne hx0 hW
      have hL':eval (r j+ν•d) (part F 3)=0:=by
        rw [hrep,hom_eval_smul _ 3 (part_homogeneous F 3)] at hL
        exact (mul_eq_zero.mp hL).resolve_left (pow_ne_zero _ ht)
      rw [singular_infinity_linear_height F hF d (r j) hd (hr j).1 (by omega) ν,
        hQ (r j) (hr j).1 (hr j).2.1,mul_zero,add_zero] at hL'
      exact han (r j) (hr j).1 (hr j).2.1 (hr j).2.2 hL'
    simp [he]
  · apply le_trans (one_direction_neighbor_packing S (sameSignedTangentNeighbors F d z S) z d hz
      (filter_subset _ _) (by simp [sameSignedTangentNeighbors]) hcap JT r
      (fun j ν=>(line F z (r j+ν•d)).coeff 1=0) ?_ ?_) hJT
    · intro j hj ν ν' hν hν'
      rw [tangent_cubic_coeff_one F hF d z (r j) hd (hr j).1 (hr j).2.1 (by omega) ν] at hν
      rw [tangent_cubic_coeff_one F hF d z (r j) hd (hr j).1 (hr j).2.1 (by omega) ν'] at hν'
      have he:secantSigned F d z*(ν-ν')=0:=by linear_combination hν-hν'
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hw)
    · intro x hx
      obtain ⟨hxS,hne,hx0,hW,hL⟩:=(mem_sameSignedTangentNeighbors F d z S x).mp hx
      obtain ⟨j,t,ν,ht,hrep⟩:=hnorm x hne hx0 hW
      have hxrep:x=z+t•(r j+ν•d):=by linear_combination hrep
      have hL':(line F z (r j+ν•d)).coeff 1=0:=by
        rw [hrep,line_coeff_one_deriv] at hL
        rw [line_coeff_one_deriv]
        simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum] at hL
        exact (mul_eq_zero.mp hL).resolve_left ht
      refine ⟨j,?_ ,ν,t,hL',hxrep⟩
      cases j with
      | none=>exact mem_insert_self _ _
      | some s=>
        change x=z+t•(u+s•v+ν•d) at hxrep
        apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨s,?_ ,rfl⟩
        apply (mem_equalLevelTangentSlopes F d z u v s).mpr
        exact ⟨ν,t,ht,hL',by rw [←hxrep];exact hSz x hxS,by rw [←hxrep];exact hW⟩

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_global_degenerate_neighbor_bound (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K) (hd:BaseSingular F d) (hq:13 < Fintype.card K) (h2:(2:K)≠0)
    (hs:¬SingularTrace F (z 0)) (hw:secantSigned F d z≠0)
    (hlev:¬ProjectionLevelSingular F d (z 0) (projectionDiscriminant F d (projectionBase d z)))
    (hQ:BinaryProjectionLinear F d)
    (han:∀ w:Fin 4→K,w 0=0→ w 3=0→ w≠0→ eval w (part F 3)≠0)
    (S:Finset (Fin 4→K)) (hz:z∈S) (hSz:∀ x∈S,eval x F=0)
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (allSignedInfinityNeighbors F d z S).card ≤ 27*Fintype.card K+10 ∧
    (allSignedTangentNeighbors F d z S).card ≤ 4*Fintype.card K+5:=by
  classical
  obtain ⟨u,v,hu0,hu3,hv0,hv3,hdet,hvT,hvI⟩:=choose_cubic_cross_good_basis F hF d z hd hq h2 hs hw hlev hQ han
  have ⟨hT,hI⟩:=cross_bad_direction_packing F hF d z u v hd (by omega) h2 (hSz z hz) hs hw hu0 hu3 hv0 hv3 hvT hvI
  have ⟨hi0,ht0⟩:=cubic_equal_level_degenerate_neighbor_bound F hF d z hd (by omega) h2 hs hw hlev hQ han S hz hSz hcap
  let I:=allSignedInfinityNeighbors F d z S
  let T:=allSignedTangentNeighbors F d z S
  let CI:=I.filter fun x=>x 0≠z 0
  let CT:=T.filter fun x=>x 0≠z 0
  have hCI:CI⊆S:=(filter_subset _ _).trans (filter_subset _ _)
  have hCT:CT⊆S:=(filter_subset _ _).trans (filter_subset _ _)
  have hzCI:z∉CI:=by simp [CI]
  have hzCT:z∉CT:=by simp [CT]
  have hnorm(x:Fin 4→K)(hx0:x 0≠z 0):∃ (ab:K×K) (t ν:K),t≠0 ∧ x-z=t•(crossTraceRay u v ab+ν•d):=by
    have he0:(x-z) 0≠0:=by simpa [Pi.sub_apply] using sub_ne_zero.mpr hx0
    obtain ⟨ab,ν,heq⟩:=cross_direction_normalize d (x-z) u v hd.1 hd.2.1 he0 hu0 hu3 hv0 hv3 hdet
    exact ⟨ab,(x-z) 0,ν,he0,heq⟩
  have hCIb:CI.card ≤ 27*Fintype.card K:=by
    apply (one_direction_neighbor_packing S CI z d hz hCI hzCI hcap (crossBadInfinityDir F d z u v)
      (fun (k:(K×K)×K)=>crossTraceRay u v k.1) (fun k ν=>ν=k.2) (by intro j hj ν ν' hν hν';exact hν.trans hν'.symm) ?_).trans hI
    intro x hx
    obtain ⟨hxI,hx0⟩:=mem_filter.mp hx
    obtain ⟨hxS,hne,hW,hA⟩:=(mem_allSignedInfinityNeighbors F d z S x).mp hxI
    obtain ⟨ab,t,ν,ht,hrep⟩:=hnorm x hx0
    have hxrep:x=z+t•(crossTraceRay u v ab+ν•d):=by linear_combination hrep
    have hA':eval (crossTraceRay u v ab+ν•d) (part F 3)=0:=by
      rw [hrep,hom_eval_smul _ 3 (part_homogeneous F 3)] at hA
      exact (mul_eq_zero.mp hA).resolve_left (pow_ne_zero _ ht)
    have hν:ν∈crossBadInfinityHeights F d z (crossTraceRay u v ab):=
      (mem_crossBadInfinityHeights F d z _ ν).mpr ⟨t,ht,hA',by rw [←hxrep];exact hSz _ hxS,by rw [←hxrep];exact hW⟩
    have hab:ab∈crossBadInfinityProj F d z u v:=by
      unfold crossBadInfinityProj
      apply mem_biUnion.mpr
      exact ⟨ab.1,mem_univ _,mem_image.mpr ⟨ab.2,(mem_crossBadInfinityY F d z u v _ _).mpr
        ⟨ν,t,ht,hA',by rw [←hxrep];exact hSz _ hxS,by rw [←hxrep];exact hW⟩,by cases ab;rfl⟩⟩
    have hj:(ab,ν)∈crossBadInfinityDir F d z u v:=by
      unfold crossBadInfinityDir
      exact mem_biUnion.mpr ⟨ab,hab,mem_image.mpr ⟨ν,hν,rfl⟩⟩
    exact ⟨(ab,ν),hj,ν,t,rfl,hxrep⟩
  have hCTb:CT.card ≤ 4*Fintype.card K:=by
    apply (one_direction_neighbor_packing S CT z d hz hCT hzCT hcap (crossBadTangentProj F d z u v)
      (crossTraceRay u v) (fun ab ν=>(line F z (crossTraceRay u v ab+ν•d)).coeff 1=0) ?_ ?_).trans hT
    · intro ab hab ν ν' hν hν'
      have hr3:crossTraceRay u v ab 3=0:=(crossTraceRay_coords u v hu0 hu3 hv0 hv3 ab).2
      rw [cross_secant_tangent_coeff F hF d z _ hd hr3 (by omega) ν] at hν
      rw [cross_secant_tangent_coeff F hF d z _ hd hr3 (by omega) ν'] at hν'
      have hh:(ν-ν')*secantSigned F d z=0:=by linear_combination hν-hν'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hw)
    · intro x hx
      obtain ⟨hxT,hx0⟩:=mem_filter.mp hx
      obtain ⟨hxS,hne,hW,hL⟩:=(mem_allSignedTangentNeighbors F d z S x).mp hxT
      obtain ⟨ab,t,ν,ht,hrep⟩:=hnorm x hx0
      have hxrep:x=z+t•(crossTraceRay u v ab+ν•d):=by linear_combination hrep
      have hL':(line F z (crossTraceRay u v ab+ν•d)).coeff 1=0:=by
        rw [hrep,line_coeff_one_deriv] at hL
        rw [line_coeff_one_deriv]
        simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum] at hL
        exact (mul_eq_zero.mp hL).resolve_left ht
      have hab:ab∈crossBadTangentProj F d z u v:=by
        unfold crossBadTangentProj
        apply mem_biUnion.mpr
        exact ⟨ab.1,mem_univ _,mem_image.mpr ⟨ab.2,(mem_crossBadTangentY F d z u v _ _).mpr
          ⟨ν,t,ht,hL',by rw [←hxrep];exact hSz _ hxS,by rw [←hxrep];exact hW⟩,by cases ab;rfl⟩⟩
      exact ⟨ab,hab,ν,t,hL',hxrep⟩
  have hIsub:I⊆CI∪sameSignedInfinityNeighbors F d z S:=by
    intro x hx
    obtain ⟨hxS,hne,hW,hL⟩:=(mem_allSignedInfinityNeighbors F d z S x).mp hx
    by_cases h:x 0=z 0
    · exact mem_union.mpr (Or.inr ((mem_sameSignedInfinityNeighbors F d z S x).mpr ⟨hxS,hne,h,hW,hL⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,h⟩))
  have hTsub:T⊆CT∪sameSignedTangentNeighbors F d z S:=by
    intro x hx
    obtain ⟨hxS,hne,hW,hL⟩:=(mem_allSignedTangentNeighbors F d z S x).mp hx
    by_cases h:x 0=z 0
    · exact mem_union.mpr (Or.inr ((mem_sameSignedTangentNeighbors F d z S x).mpr ⟨hxS,hne,h,hW,hL⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,h⟩))
  exact ⟨(card_le_card hIsub).trans ((card_union_le _ _).trans (Nat.add_le_add hCIb hi0)),
    (card_le_card hTsub).trans ((card_union_le _ _).trans (Nat.add_le_add hCTb ht0))⟩

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
theorem cubic_global_regular_equal_height_pair_loss (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d:Fin 4→K) (hd:BaseSingular F d) (hq:13 < Fintype.card K) (h2:(2:K)≠0)
    (hQ:BinaryProjectionLinear F d)
    (han:∀ w:Fin 4→K,w 0=0→ w 3=0→ w≠0→ eval w (part F 3)≠0)
    (S:Finset (Fin 4→K))
    (hSz:∀ x∈S,eval x F=0) (hs:∀ x∈S,¬SingularTrace F (x 0))
    (hw:∀ x∈S,secantSigned F d x≠0)
    (hlev:∀ x∈S,¬ProjectionLevelSingular F d (x 0) (projectionDiscriminant F d (projectionBase d x)))
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (equalHeightPairs F d S).card ≤ (regularEqualHeightPairs F d S).card+(35*Fintype.card K+21)*S.card:=by
  classical
  let T:=equalHeightPairs F d S
  let G:=regularEqualHeightPairs F d S
  let D:=T.filter fun xy=>xy.1=xy.2
  let I:=T.filter fun xy=>xy.1≠xy.2 ∧ eval (xy.2-xy.1) (part F 3)=0
  let B:=T.filter fun xy=>xy.1≠xy.2 ∧ (line F xy.1 (xy.2-xy.1)).coeff 1=0
  let C:=T.filter fun xy=>xy.1≠xy.2 ∧ (line F xy.2 (xy.1-xy.2)).coeff 1=0
  have hT:T⊆G∪D∪I∪B∪C:=by
    intro xy hxy
    obtain ⟨hxa,hya,heq⟩:=(mem_equalHeightPairs F d S xy).mp hxy
    by_cases hne:xy.1=xy.2
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hxy,hne⟩))))))))
    · by_cases hI:eval (xy.2-xy.1) (part F 3)=0
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hxy,hne,hI⟩))))))
      · by_cases hB:(line F xy.1 (xy.2-xy.1)).coeff 1=0
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hxy,hne,hB⟩))))
        · by_cases hC:(line F xy.2 (xy.1-xy.2)).coeff 1=0
          · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hxy,hne,hC⟩))
          · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
              ((mem_regularEqualHeightPairs F d S xy).mpr ⟨hxa,hya,heq,hne,hI,hB,hC⟩))))))))
  have hD:D.card ≤ S.card:=by
    have hi:Set.InjOn (fun xy:(Fin 4→K)×(Fin 4→K)=>xy.1) (D:Set ((Fin 4→K)×(Fin 4→K))):=by
      intro a ha b hb hab
      exact Prod.ext hab (((mem_filter.mp ha).2.symm.trans hab).trans (mem_filter.mp hb).2)
    rw [←card_image_of_injOn hi]
    apply card_le_card
    intro x hx
    obtain ⟨xy,hxy,rfl⟩:=mem_image.mp hx
    exact ((mem_equalHeightPairs F d S xy).mp (mem_filter.mp hxy).1).1
  have hbound(x:Fin 4→K)(hx:x∈S):=(cubic_global_degenerate_neighbor_bound F hF d x hd hq h2
    (hs x hx) (hw x hx) (hlev x hx) hQ han S hx hSz hcap)
  have hI:I.card ≤ (27*Fintype.card K+10)*S.card:=by
    rw [card_eq_sum_card_fiberwise (s:=I) (f:=fun xy=>xy.1) (t:=S)
      (by intro xy hxy;exact ((mem_equalHeightPairs F d S xy).mp (mem_filter.mp hxy).1).1)]
    have hf(x:Fin 4→K)(hx:x∈S):(I.filter fun xy=>xy.1=x).card ≤ 27*Fintype.card K+10:=by
      let L:=I.filter fun xy=>xy.1=x
      have hi:Set.InjOn (fun xy:(Fin 4→K)×(Fin 4→K)=>xy.2) (L:Set ((Fin 4→K)×(Fin 4→K))):=by
        intro a ha b hb hab
        exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
      change L.card ≤ 27*Fintype.card K+10
      rw [←card_image_of_injOn hi]
      apply (card_le_card ?_).trans (hbound x hx).1
      intro y hy
      obtain ⟨xy,hxy,rfl⟩:=mem_image.mp hy
      obtain ⟨hxyI,hxe⟩:=mem_filter.mp hxy
      obtain ⟨hxyT,hne,hI'⟩:=mem_filter.mp hxyI
      obtain ⟨hxS,hyS,heq⟩:=(mem_equalHeightPairs F d S xy).mp hxyT
      refine (mem_allSignedInfinityNeighbors F d x S xy.2).mpr ⟨hyS,?_ ,?_ ,?_⟩
      · exact fun h=>hne (hxe.trans h.symm)
      · rw [←hxe];exact heq.symm
      · rwa [←hxe]
    calc
      _ ≤ ∑ x∈S,(27*Fintype.card K+10):=sum_le_sum fun x hx=>hf x hx
      _=(27*Fintype.card K+10)*S.card:=by simp [mul_comm]
  have hB:B.card ≤ (4*Fintype.card K+5)*S.card:=by
    rw [card_eq_sum_card_fiberwise (s:=B) (f:=fun xy=>xy.1) (t:=S)
      (by intro xy hxy;exact ((mem_equalHeightPairs F d S xy).mp (mem_filter.mp hxy).1).1)]
    have hf(x:Fin 4→K)(hx:x∈S):(B.filter fun xy=>xy.1=x).card ≤ 4*Fintype.card K+5:=by
      let L:=B.filter fun xy=>xy.1=x
      have hi:Set.InjOn (fun xy:(Fin 4→K)×(Fin 4→K)=>xy.2) (L:Set ((Fin 4→K)×(Fin 4→K))):=by
        intro a ha b hb hab
        exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
      change L.card ≤ 4*Fintype.card K+5
      rw [←card_image_of_injOn hi]
      apply (card_le_card ?_).trans (hbound x hx).2
      intro y hy
      obtain ⟨xy,hxy,rfl⟩:=mem_image.mp hy
      obtain ⟨hxyB,hxe⟩:=mem_filter.mp hxy
      obtain ⟨hxyT,hne,hB'⟩:=mem_filter.mp hxyB
      obtain ⟨hxS,hyS,heq⟩:=(mem_equalHeightPairs F d S xy).mp hxyT
      refine (mem_allSignedTangentNeighbors F d x S xy.2).mpr ⟨hyS,?_ ,?_ ,?_⟩
      · exact fun h=>hne (hxe.trans h.symm)
      · rw [←hxe];exact heq.symm
      · rwa [←hxe]
    calc
      _ ≤ ∑ x∈S,(4*Fintype.card K+5):=sum_le_sum fun x hx=>hf x hx
      _=(4*Fintype.card K+5)*S.card:=by simp [mul_comm]
  have hC:C.card ≤ (4*Fintype.card K+5)*S.card:=by
    have hinj:Function.Injective (fun xy:(Fin 4→K)×(Fin 4→K)=>(xy.2,xy.1)):=fun a b h=>Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    rw [←card_image_of_injective C hinj]
    apply (card_le_card ?_).trans hB
    intro xy hxy
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hxy
    obtain ⟨haT,hne,hC'⟩:=mem_filter.mp ha
    obtain ⟨haS,hbS,heq⟩:=(mem_equalHeightPairs F d S a).mp haT
    exact mem_filter.mpr ⟨(mem_equalHeightPairs F d S (a.2,a.1)).mpr ⟨hbS,haS,heq.symm⟩,hne.symm,hC'⟩
  have hh: T.card ≤ G.card+D.card+I.card+B.card+C.card:=by
    calc
      T.card ≤ (G∪D∪I∪B∪C).card:=card_le_card hT
      _ ≤ (G∪D∪I∪B).card+C.card:=card_union_le _ _
      _ ≤ ((G∪D∪I).card+B.card)+C.card:=Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ (((G∪D).card+I.card)+B.card)+C.card:=Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
      _ ≤ G.card+D.card+I.card+B.card+C.card:=Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _
  change T.card ≤ G.card+(35*Fintype.card K+21)*S.card
  calc
    T.card ≤ G.card+D.card+I.card+B.card+C.card:=hh
    _ ≤ G.card+S.card+(27*Fintype.card K+10)*S.card+(4*Fintype.card K+5)*S.card+(4*Fintype.card K+5)*S.card:=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hD _) hI) hB) hC
    _=G.card+(35*Fintype.card K+21)*S.card:=by ring

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*}[Field K][Fintype K][DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
variable {K:Type*}[Field K][Fintype K][DecidableEq K]

end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
theorem native_cubic_opposite_eta_zero_gradient_global_pairs (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K)(hd:BaseSingular F d)(hq:8 < Fintype.card K)
    (h2:(2:K)≠0)(hz:eval z F=0)(hlin:BinaryProjectionLinear F d)
    (han:∀ r:Fin 4→K,r 0=0 → r 3=0 → r≠0 → eval r (part F 3)≠0)
    (k:K)(hk:k≠0)(hw:secantSigned F d z= -k)
    (hη0:eval d (pderiv 0 (part F 3))=0)
    (hG:cubicMatchLevelGrad F d z k ![0,1,0,0]≠0 ∨ cubicMatchLevelGrad F d z k ![0,0,1,0]≠0)
    (S:Finset (Fin 4→K))(hSz:∀ x∈S,eval x F=0)(hs:∀ x∈S,¬SingularTrace F (x 0))
    (hcap:∀ T⊆S,T.card=3 → ¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightGlobalPairs F d z S k).card ≤ 13*Fintype.card K:=by
  classical
  have hframe:∃ u v:Fin 4→K,u 0=0 ∧ u 3=0 ∧ v 0=0 ∧ v 3=0 ∧
    u 1*v 2-u 2*v 1≠0 ∧ cubicMatchLevelGrad F d z k v≠0:=by
    rcases hG with h|h
    · exact ⟨![0,0,1,0],![0,1,0,0],rfl,rfl,rfl,rfl,by simp,h⟩
    · exact ⟨![0,1,0,0],![0,0,1,0],rfl,rfl,rfl,rfl,by simp,h⟩
  obtain ⟨u,v,hu0,hu3,hv0,hv3,hdet,hgv⟩:=hframe
  have hvn:v≠0:=by intro h;apply hdet;simp [h]
  have hv:=han v hv0 hv3 hvn
  have hsub:fixedHeightGlobalPairs F d z S k⊆
      fixedHeightCrossPairs F d z S k∪throughThirdPairs F d z S Eq:=by
    intro xy hxy
    obtain ⟨hxy',hk',hA⟩:=mem_filter.mp hxy
    obtain ⟨hx,hy,hW,e,t,u,he,ht,hu,htu,hx',hy'⟩:=(mem_globalEqualThroughThirdPairs F d z S xy).mp hxy'
    by_cases he0:e 0=0
    · exact mem_union.mpr (Or.inr ((mem_throughThirdPairs F d z S Eq xy).mpr
        ⟨mem_product.mpr ⟨hx,hy⟩,hW,e,t,u,he0,he,ht,hu,htu,hx',hy'⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨(mem_crossThroughThirdPairs F d z S xy).mpr
        ⟨hx,hy,hW,e,t,u,he0,ht,hu,htu,hx',hy'⟩,hk',hA⟩))
  have hD:=cubic_opposite_eta_zero_direction_count F hF d z u v hd (by omega) hz hu0 hu3 hv0 hv3 h2 k hk hw hη0 hgv hlin hv
  have hcross:=fixed_height_cross_pair_packing_of_count F hF d z u v hd hu0 hu3 hv0 hv3 hdet k _ hD S hSz hcap
  have hwithin:=within_trace_third_bound_if_occupied F hF d z hd (by omega) h2 hz han S hSz hs hcap
  apply (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add hcross hwithin).trans ?_))
  omega

theorem native_cubic_same_sign_all_delta_global_pairs (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K)(hd:BaseSingular F d)(hq:8 < Fintype.card K)
    (h2:(2:K)≠0)(hz:eval z F=0)(hlin:BinaryProjectionLinear F d)
    (hn:projectionLeading F d (z 0)≠0 ∨ eval d (pderiv 0 (part F 3))≠0)
    (hR:cubicMatchResidualGrad F d z ![0,1,0,0]≠0 ∨
      cubicMatchResidualGrad F d z ![0,0,1,0]≠0)
    (han:∀ r:Fin 4→K,r 0=0→ r 3=0→ r≠0→ eval r (part F 3)≠0)
    (S:Finset (Fin 4→K))(hSz:∀ x∈S,eval x F=0)(hs:∀ x∈S,¬SingularTrace F (x 0))
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightGlobalPairs F d z S (secantSigned F d z)).card ≤ 7*Fintype.card K:=by
  classical
  have hcross:(fixedHeightCrossPairs F d z S (secantSigned F d z)).card ≤ 2*Fintype.card K:=by
    have hframe:∃ u v:Fin 4→K,u 0=0 ∧ u 3=0 ∧ v 0=0 ∧ v 3=0 ∧
      u 1*v 2-u 2*v 1≠0 ∧ cubicMatchResidualGrad F d z v≠0:=by
      rcases hR with h|h
      · refine ⟨![0,0,1,0],![0,1,0,0],rfl,rfl,rfl,rfl,?_,h⟩
        simp
      · refine ⟨![0,1,0,0],![0,0,1,0],rfl,rfl,rfl,rfl,?_,h⟩
        simp
    obtain ⟨u,v,hu0,hu3,hv0,hv3,hdet,hv⟩:=hframe
    have hY(x:K):=(cubic_same_sign_y_count F hF d z u v hd hlin hu0 hu3 hv0 hv3 hv x)
    have hNu(x y:K):=(same_sign_nu_unique F hF d z (crossTraceRay u v (x,y)) hd
      (crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)).2 h2 (hn.imp id (fun hη=>by unfold projectionLeadingSlope;rw [(crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)).1,one_mul];exact hη)))
    have hE:=same_sign_cross_direction_count_of_bounds F hF d z u v hd (by omega) hz hu0 hu3 hv0 hv3 1 hY hNu
    have hh:=fixed_height_cross_pair_packing_of_count F hF d z u v hd hu0 hu3 hv0 hv3 hdet _ _ hE S hSz hcap
    omega
  have hsub:fixedHeightGlobalPairs F d z S (secantSigned F d z)⊆
      fixedHeightCrossPairs F d z S (secantSigned F d z)∪throughThirdPairs F d z S Eq:=by
    intro xy hxy
    obtain ⟨hxy',hk',hA⟩:=mem_filter.mp hxy
    obtain ⟨hx,hy,hW,e,t,u,he,ht,hu,htu,hx',hy'⟩:=(mem_globalEqualThroughThirdPairs F d z S xy).mp hxy'
    by_cases he0:e 0=0
    · exact mem_union.mpr (Or.inr ((mem_throughThirdPairs F d z S Eq xy).mpr
        ⟨mem_product.mpr ⟨hx,hy⟩,hW,e,t,u,he0,he,ht,hu,htu,hx',hy'⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨(mem_crossThroughThirdPairs F d z S xy).mpr
        ⟨hx,hy,hW,e,t,u,he0,ht,hu,htu,hx',hy'⟩,hk',hA⟩))
  have hwithin:=within_trace_third_bound_if_occupied F hF d z hd (by omega) h2 hz han S hSz hs hcap
  apply (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add hcross hwithin).trans ?_))
  omega

end CR68N14
end

section
open Finset Polynomial CR68N11
namespace CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem binary_cubic_critical_count
    (a b c d e f g h i j:K)(h3:(3:K)≠0)(hd:d≠0)
    (han:∀ x y:K,x≠0∨y≠0→a*x^3+b*x^2*y+c*x*y^2+d*y^3≠0):
    ((univ:Finset (K×K)).filter fun xy=>
      3*a*xy.1^2+2*b*xy.1*xy.2+c*xy.2^2+e*xy.1+f*xy.2+g=0 ∧
      b*xy.1^2+2*c*xy.1*xy.2+3*d*xy.2^2+h*xy.1+i*xy.2+j=0).card ≤ 12:=by
  classical
  let U:=C (9*a*d-b*c)*X^2+C (3*d*e-c*h)*X+C (3*d*g-c*j)
  let V:=C (6*b*d-2*c*c)*X+C (3*d*f-c*i)
  let W:=C (2*c)*X+C i
  let Z:=C b*X^2+C h*X+C j
  let R:=C (3*d)*U^2-W*U*V+Z*V^2
  have hX:TopBound 1 (X:K[X]) 1:=⟨by simp,by simp⟩
  have hU:TopBound 2 U (9*a*d-b*c):=by
    dsimp [U]
    simpa using (((TopBound.const (9*a*d-b*c)).mul (hX.sq)).add
      (((TopBound.const (3*d*e-c*h)).mul hX).pad (show 1 < 2 by decide))).add
      ((TopBound.const (3*d*g-c*j)).pad (show 0 < 2 by decide))
  have hV:TopBound 1 V (6*b*d-2*c*c):=by
    dsimp [V]
    simpa using (((TopBound.const (6*b*d-2*c*c)).mul hX).add
      ((TopBound.const (3*d*f-c*i)).pad (show 0 < 1 by decide)))
  have hW:TopBound 1 W (2*c):=by
    dsimp [W]
    simpa using (((TopBound.const (2*c)).mul hX).add ((TopBound.const i).pad (show 0 < 1 by decide)))
  have hZ:TopBound 2 Z b:=by
    dsimp [Z]
    simpa using (((TopBound.const b).mul (hX.sq)).add
      (((TopBound.const h).mul hX).pad (show 1 < 2 by decide))).add
      ((TopBound.const j).pad (show 0 < 2 by decide))
  let A:=9*a*d-b*c
  let B:=6*b*d-2*c*c
  have hR:TopBound 4 R (3*d*A^2-2*c*A*B+b*B^2):=by
    exact (((hU.sq.scale (3*d)).sub ((hW.mul hU).mul hV)).add (hZ.mul hV.sq))
  have hRn:R≠0:=by
    intro hr
    have hh:=hR.coeff
    rw [hr,Polynomial.coeff_zero] at hh
    change 0=3*d*A^2-2*c*A*B+b*B^2 at hh
    by_cases hB:B=0
    · have hA:A=0:=by
        rw [hB] at hh
        simp only [mul_zero,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at hh
        by_contra hn; exact pow_ne_zero 2 hn ((mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero h3 hd))
      have hP:a*(3*d)^3+b*(3*d)^2*(-c)+c*(3*d)*(-c)^2+d*(-c)^3=0:=by
        change 9*a*d-b*c=0 at hA
        change 6*b*d-2*c*c=0 at hB
        linear_combination (3*d^2)*hA-(c*d)*hB
      exact han (3*d) (-c) (Or.inl (mul_ne_zero h3 hd)) hP
    · let y:= -A/B
      have hy:B*y= -A:=by dsimp [y];field_simp
      have hg2:b+2*c*y+3*d*y^2=0:=by
        apply mul_left_cancel₀ (pow_ne_zero 2 hB)
        linear_combination -hh+ (3*d*(B*y-A)+2*c*B)*hy
      have hg1:3*a+2*b*y+c*y^2=0:=by
        apply mul_left_cancel₀ (mul_ne_zero h3 hd)
        change B*y= -A at hy
        dsimp [A,B] at hy
        linear_combination hy+c*hg2
      have hP:a*1^3+b*1^2*y+c*1*y^2+d*y^3=0:=by
        apply mul_left_cancel₀ h3
        linear_combination hg1+y*hg2
      exact han 1 y (Or.inl one_ne_zero) hP
  let E:Finset (K×K):=(univ:Finset (K×K)).filter fun xy=>
    3*a*xy.1^2+2*b*xy.1*xy.2+c*xy.2^2+e*xy.1+f*xy.2+g=0 ∧
    b*xy.1^2+2*c*xy.1*xy.2+3*d*xy.2^2+h*xy.1+i*xy.2+j=0
  let Y(x:K):Finset K:=(univ:Finset K).filter fun y=>b*x^2+2*c*x*y+3*d*y^2+h*x+i*y+j=0
  have hycard(x:K):(Y x).card ≤ 2:=by
    let P:=quadratic (3*d) (2*c*x+i) (b*x^2+h*x+j)
    have hPn:P≠0:=by
      intro hp
      have hh:=congrArg (fun Q:Polynomial K=>Q.coeff 2) hp
      simp only [P,quadratic_coeff2,Polynomial.coeff_zero] at hh
      exact mul_ne_zero h3 hd hh
    apply (card_le_card (t:=P.roots.toFinset) ?_).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans (quadratic_degree ..)))
    intro y hy
    have hh:=(mem_filter.mp hy).2
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hPn,Polynomial.IsRoot.def]
    dsimp [P,quadratic,affine]
    simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow]
    linear_combination hh
  have hsub:E⊆R.roots.toFinset.biUnion (fun x=>(Y x).image fun y=>(x,y)):=by
    intro xy hxy
    obtain ⟨_,h1,h2⟩:=mem_filter.mp hxy
    have hv:V.eval xy.1*xy.2+U.eval xy.1=0:=by
      simp [V,U]
      linear_combination 3*d*h1-c*h2
    have hz:3*d*xy.2^2+W.eval xy.1*xy.2+Z.eval xy.1=0:=by
      simp [W,Z]
      linear_combination h2
    have hr:R.eval xy.1=0:=by
      simp only [R,eval_add,eval_sub,eval_mul,eval_C,eval_pow]
      linear_combination (3*d*(U.eval xy.1-V.eval xy.1*xy.2)-W.eval xy.1*V.eval xy.1)*hv+(V.eval xy.1)^2*hz
    exact mem_biUnion.mpr ⟨xy.1,Multiset.mem_toFinset.mpr (Polynomial.mem_roots hRn |>.mpr hr),
      mem_image.mpr ⟨xy.2,mem_filter.mpr ⟨mem_univ _,h2⟩,by cases xy;rfl⟩⟩
  have hc:R.roots.toFinset.card ≤ 4:=(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hR.deg)
  change E.card ≤ 12
  calc
    _ ≤ _:=card_le_card hsub
    _ ≤ ∑ x∈R.roots.toFinset,((Y x).image fun y=>(x,y)).card:=card_biUnion_le
    _ ≤ ∑ x∈R.roots.toFinset,2:=sum_le_sum fun x _=>card_image_le.trans (hycard x)
    _ ≤ 12:=by simp;omega
end CR68N4
end

section
open Finset MvPolynomial
namespace CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private def BinaryCubicModel (G:K→K→K):Prop:=
  ∃ a b c d e f g h i j:K,∀ x y:K,G x y=
    a*x^3+b*x^2*y+c*x*y^2+d*y^3+e*x^2+f*x*y+g*y^2+h*x+i*y+j

theorem binary_cubic_model_add {G H:K→K→K}(hG:BinaryCubicModel G)(hH:BinaryCubicModel H):
    BinaryCubicModel (fun x y=>G x y+H x y):=by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,hg⟩:=hG
  obtain ⟨a',b',c',d',e',f',g',h',i',j',hh⟩:=hH
  refine ⟨a+a',b+b',c+c',d+d',e+e',f+f',g+g',h+h',i+i',j+j',?_⟩
  intro x y
  change G x y+H x y=_
  rw [hg,hh]
  ring

theorem binary_cubic_model_monomial (v:K)(m n:ℕ)(hm:m+n ≤ 3):
    BinaryCubicModel (fun x y=>v*x^m*y^n):=by
  have hm1:m ≤ 3:=by omega
  have hn1:n ≤ 3:=by omega
  interval_cases m <;> interval_cases n <;> try omega
  · exact ⟨0,0,0,0,0,0,0,0,0,v,by intro x y;ring⟩
  · exact ⟨0,0,0,0,0,0,0,0,v,0,by intro x y;ring⟩
  · exact ⟨0,0,0,0,0,0,v,0,0,0,by intro x y;ring⟩
  · exact ⟨0,0,0,v,0,0,0,0,0,0,by intro x y;ring⟩
  · exact ⟨0,0,0,0,0,0,0,v,0,0,by intro x y;ring⟩
  · exact ⟨0,0,0,0,0,v,0,0,0,0,by intro x y;ring⟩
  · exact ⟨0,0,v,0,0,0,0,0,0,0,by intro x y;ring⟩
  · exact ⟨0,0,0,0,v,0,0,0,0,0,by intro x y;ring⟩
  · exact ⟨0,v,0,0,0,0,0,0,0,0,by intro x y;ring⟩
  · exact ⟨v,0,0,0,0,0,0,0,0,0,by intro x y;ring⟩

theorem trace_binary_cubic_model (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)(t:K):
    BinaryCubicModel (fun x y=>eval ![t,x,y,0] F):=by
  classical
  have hmon(m:Fin 4→₀ℕ)(hm:m∈F.support):
      BinaryCubicModel (fun x y=>eval ![t,x,y,0] (monomial m (F.coeff m))) :=by
    have hd:=(MvPolynomial.le_totalDegree hm).trans hF
    rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_succ] at hd
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hd
    change m 0+(m 1+(m 2+m 3)) ≤ 3 at hd
    have hmn:m 1+m 2 ≤ 3:=by omega
    have he:∀ x y:K,eval ![t,x,y,0] (monomial m (F.coeff m))=(F.coeff m*t^m 0*0^m 3)*x^m 1*y^m 2:=by
      intro x y
      rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
      simp [Fin.prod_univ_succ]
      ring
    obtain ⟨a,b,c,d,e,f,g,h,i,j,hj⟩:=binary_cubic_model_monomial (F.coeff m*t^m 0*0^m 3) (m 1) (m 2) hmn
    exact ⟨a,b,c,d,e,f,g,h,i,j,fun x y=>(he x y).trans (hj x y)⟩
  have hsum:∀ S:Finset (Fin 4→₀ℕ),S⊆F.support→
      BinaryCubicModel (fun x y=>∑ m∈S,eval ![t,x,y,0] (monomial m (F.coeff m))) :=by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨0,0,0,0,0,0,0,0,0,0,by simp⟩
    | @insert m S hm ih =>
      intro hS
      have ha:=hmon m (hS (mem_insert_self _ _))
      obtain ⟨a,b,c,d,e,f,g,h,i,j,hj⟩:=binary_cubic_model_add ha (ih (subset_insert _ _ |>.trans hS))
      refine ⟨a,b,c,d,e,f,g,h,i,j,?_⟩
      intro x y
      change (∑ m∈insert m S,eval ![t,x,y,0] (monomial m (F.coeff m)))=_
      rw [sum_insert hm]
      exact hj x y
  obtain ⟨a,b,c,d,e,f,g,h,i,j,hj⟩:=hsum F.support Subset.rfl
  refine ⟨a,b,c,d,e,f,g,h,i,j,?_⟩
  intro x y
  change eval ![t,x,y,0] F=_
  conv_lhs => rw [F.as_sum,map_sum]
  exact hj x y
end CR68N4
end

section
open Finset MvPolynomial
namespace CR68N4
open CR68N0 (line eval_line)
open CR68N12 CR68N3 CR68N8
open CR68N14
open Polynomial
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def cubicLine (a b c d:K):Polynomial K:=
  Polynomial.C a*Polynomial.X^3+Polynomial.C b*Polynomial.X^2+Polynomial.C c*Polynomial.X+Polynomial.C d

theorem cubicLine_degree (a b c d:K):(cubicLine a b c d).natDegree ≤ 3:=by
  unfold cubicLine
  apply natDegree_add_le_of_le (m:=3) (n:=3)
  apply natDegree_add_le_of_le (m:=3) (n:=3)
  apply natDegree_add_le_of_le (m:=3) (n:=3)
  · exact (natDegree_C_mul_le ..).trans (natDegree_X_pow_le _)
  · exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow_le _).trans (by decide))
  · exact (natDegree_C_mul_le ..).trans (natDegree_X_le.trans (by decide))
  · rw [natDegree_C];omega

@[simp] theorem cubicLine_coeff_one (a b c d:K):(cubicLine a b c d).coeff 1=c:=by
  simp [cubicLine,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X]
@[simp] theorem cubicLine_coeff_three (a b c d:K):(cubicLine a b c d).coeff 3=a:=by
  simp [cubicLine,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X]

theorem trace_binary_model_line_coeffs (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (hq:3 < Fintype.card K)(t a b c d e f g h i j:K)
    (hM:∀ x y:K,eval ![t,x,y,0] F=
      a*x^3+b*x^2*y+c*x*y^2+d*y^3+e*x^2+f*x*y+g*y^2+h*x+i*y+j):
    (∀ x y:K,(line F ![t,x,y,0] ![0,1,0,0]).coeff 1=3*a*x^2+2*b*x*y+c*y^2+2*e*x+f*y+h) ∧
    (∀ x y:K,(line F ![t,x,y,0] ![0,0,1,0]).coeff 1=b*x^2+2*c*x*y+3*d*y^2+f*x+2*g*y+i) ∧
    (∀ x y:K,eval ![0,x,y,0] (part F 3)=a*x^3+b*x^2*y+c*x*y^2+d*y^3):=by
  constructor
  · intro x y
    let P:=cubicLine a (3*a*x+b*y+e) (3*a*x^2+2*b*x*y+c*y^2+2*e*x+f*y+h)
      (a*x^3+b*x^2*y+c*x*y^2+d*y^3+e*x^2+f*x*y+g*y^2+h*x+i*y+j)
    have he:line F ![t,x,y,0] ![0,1,0,0]=P:=by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
      · intro s
        simp only [id_eq,eval_line]
        have hh:(![t,x,y,0]:Fin 4→K)+s•(![0,1,0,0]:Fin 4→K)=![t,x+s,y,0]:=by
          funext n;fin_cases n <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rw [hh,hM]
        simp [P,cubicLine]
        ring
      · exact max_lt ((line_degree_general F _ _ 3 hF).trans_lt hq) ((cubicLine_degree ..).trans_lt hq)
    rw [he,cubicLine_coeff_one]
  constructor
  · intro x y
    let P:=cubicLine d (c*x+3*d*y+g) (b*x^2+2*c*x*y+3*d*y^2+f*x+2*g*y+i)
      (a*x^3+b*x^2*y+c*x*y^2+d*y^3+e*x^2+f*x*y+g*y^2+h*x+i*y+j)
    have he:line F ![t,x,y,0] ![0,0,1,0]=P:=by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
      · intro s
        simp only [id_eq,eval_line]
        have hh:(![t,x,y,0]:Fin 4→K)+s•(![0,0,1,0]:Fin 4→K)=![t,x,y+s,0]:=by
          funext n;fin_cases n <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rw [hh,hM]
        simp [P,cubicLine]
        ring
      · exact max_lt ((line_degree_general F _ _ 3 hF).trans_lt hq) ((cubicLine_degree ..).trans_lt hq)
    rw [he,cubicLine_coeff_one]
  · intro x y
    let P:=cubicLine (a*x^3+b*x^2*y+c*x*y^2+d*y^3) (e*x^2+f*x*y+g*y^2) (h*x+i*y) j
    have he:line F ![t,0,0,0] ![0,x,y,0]=P:=by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
      · intro s
        simp only [id_eq,eval_line]
        have hh:(![t,0,0,0]:Fin 4→K)+s•(![0,x,y,0]:Fin 4→K)=![t,s*x,s*y,0]:=by
          funext n;fin_cases n <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rw [hh,hM]
        simp [P,cubicLine]
        ring
      · exact max_lt ((line_degree_general F _ _ 3 hF).trans_lt hq) ((cubicLine_degree ..).trans_lt hq)
    change eval ![0,x,y,0] (homogeneousComponent 3 F)=_
    rw [←line_coeff_general F ![t,0,0,0] ![0,x,y,0] 3 hF,he,cubicLine_coeff_three]

end CR68N4
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N0 (line eval_line)
open CR68N12 CR68N3 CR68N8
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_binary_projection_affine (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hlin:BinaryProjectionLinear F d)(hq:3 < Fintype.card K)(t:K):
    ∃ a b c:K,(∀ x y:K,eval ![t,x,y,0] (directionalDerivative F d)=a*x+b*y+c) ∧
      (∀ x y:K,(line (directionalDerivative F d) ![t,x,y,0] ![0,1,0,0]).coeff 1=a) ∧
      (∀ x y:K,(line (directionalDerivative F d) ![t,x,y,0] ![0,0,1,0]).coeff 1=b):=by
  let Q:=directionalDerivative F d
  let w:Fin 4→K:=![t,0,0,0]
  let e:Fin 4→K:=![0,1,0,0]
  let f:Fin 4→K:=![0,0,1,0]
  let a:=eval w (pderiv 1 Q)
  let b:=eval w (pderiv 2 Q)
  let c:=eval w Q
  have hdeg (v:Fin 4→K)(hv0:v 0=0)(hv3:v 3=0)(base:Fin 4→K):(line Q base v).natDegree ≤ 1:=by
    have h:=line_degree_general Q base v 2 (directionalDerivative_degree F hF d)
    have hzero: (line Q base v).coeff 2=0:=(projection_coefficient_top_identity F hF d base v).trans (hlin v hv0 hv3)
    by_contra! hn
    have hh:(line Q base v).natDegree=2:=by omega
    have hne:line Q base v≠0:=by intro he;rw [he,Polynomial.natDegree_zero] at hh;omega
    exact leadingCoeff_ne_zero.mpr hne (by rw [←coeff_natDegree,hh,hzero])
  have hM (x y:K):eval ![t,x,y,0] Q=a*x+b*y+c:=by
    let r:Fin 4→K:=![0,x,y,0]
    have hp:=Polynomial.eq_X_add_C_of_natDegree_le_one (hdeg r rfl rfl w)
    have hcf:(line Q w r).coeff 1=a*x+b*y:=by
      rw [line_coeff_one_deriv]
      simp [r,a,b,Fin.sum_univ_succ]
      ring
    have hc: (line Q w r).coeff 0=c:=by
      have hh:=congrArg (fun p:Polynomial K=>p.eval 0) hp
      simp [eval_line,c] at hh
      exact hh.symm
    have hh:=congrArg (fun p:Polynomial K=>p.eval 1) hp
    have he:w+(1:K)•r=![t,x,y,0]:=by
      funext n;fin_cases n <;> simp [w,r,Pi.add_apply]
    rw [eval_line] at hh
    change eval (w+(1:K)•r) Q=_ at hh
    rw [he] at hh
    simpa [hcf,hc] using hh
  refine ⟨a,b,c,hM,?_,?_⟩
  · intro x y
    have he:line Q ![t,x,y,0] e=affine a (a*x+b*y+c):=by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
      · intro s
        simp only [id_eq,eval_line]
        have hh:(![t,x,y,0]:Fin 4→K)+s•e=![t,x+s,y,0]:=by
          funext n;fin_cases n <;> simp [e,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rw [hh,hM]
        simp [affine]
        ring
      · exact max_lt ((hdeg e rfl rfl _).trans_lt (by omega)) ((affine_degree ..).trans_lt (by omega))
    change (line Q ![t,x,y,0] e).coeff 1=a
    rw [he,affine_coeff1]
  · intro x y
    have he:line Q ![t,x,y,0] f=affine b (a*x+b*y+c):=by
      apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
      · intro s
        simp only [id_eq,eval_line]
        have hh:(![t,x,y,0]:Fin 4→K)+s•f=![t,x,y+s,0]:=by
          funext n;fin_cases n <;> simp [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        rw [hh,hM]
        simp [affine]
        ring
      · exact max_lt ((hdeg f rfl rfl _).trans_lt (by omega)) ((affine_degree ..).trans_lt (by omega))
    change (line Q ![t,x,y,0] f).coeff 1=b
    rw [he,affine_coeff1]
end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N0 (line eval_line)
open CR68N12 CR68N3 CR68N8
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def cubicLevelCriticalAnchors (F:MvPolynomial (Fin 4) K)(d:Fin 4→K)(k:K):Finset (Fin 4→K):=by
  classical exact univ.filter fun z=>projectionLeading F d (z 0)≠0 ∧ secantSigned F d z= -k ∧
    cubicMatchLevelGrad F d z k ![0,1,0,0]=0 ∧ cubicMatchLevelGrad F d z k ![0,0,1,0]=0

theorem native_cubic_level_critical_trace_count (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hd:BaseSingular F d)(hlin:BinaryProjectionLinear F d)
    (hq:3 < Fintype.card K)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (han:∀ r:Fin 4→K,r 0=0 → r 3=0 → r≠0 → eval r (part F 3)≠0)
    (k t:K):
    ((cubicLevelCriticalAnchors F d k).filter fun z=>z 0=t).card ≤ 12:=by
  classical
  let E:=(cubicLevelCriticalAnchors F d k).filter fun z=>z 0=t
  by_cases hδ:projectionLeading F d t=0
  · have he:E=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hA,ht⟩:=mem_filter.mp hz
      have hn:projectionLeading F d (z 0)≠0:=(mem_filter.mp hA).2.1
      exact hn (ht ▸ hδ)
    simp [E,he]
  let δ:=projectionLeading F d t
  let L:=2*δ
  have hL:L≠0:=mul_ne_zero h2 hδ
  obtain ⟨a,b,c,D,e,f,g,h,i,j,hM⟩:=trace_binary_cubic_model F hF t
  obtain ⟨hP1,hP2,hP3⟩:=trace_binary_model_line_coeffs F hF hq t a b c D e f g h i j hM
  obtain ⟨u,v,w,hQ,hQ1,hQ2⟩:=cubic_binary_projection_affine F hF d hlin hq t
  have hAn(x y:K)(hne:x≠0∨y≠0):
      (L*a)*x^3+(L*b)*x^2*y+(L*c)*x*y^2+(L*D)*y^3≠0:=by
    have hr:(![0,x,y,0]:Fin 4→K)≠0:=by
      intro he
      rcases hne with hn|hn
      · exact hn (congrFun he 1)
      · exact hn (congrFun he 2)
    have hn:=han ![0,x,y,0] rfl rfl hr
    rw [hP3] at hn
    intro he
    apply mul_ne_zero hL hn
    linear_combination he
  have hD:L*D≠0:=by simpa using hAn 0 1 (Or.inr one_ne_zero)
  let B:Finset (K×K):=univ.filter fun xy=>
    3*(L*a)*xy.1^2+2*(L*b)*xy.1*xy.2+(L*c)*xy.2^2+(2*L*e-u^2)*xy.1+(L*f-u*v)*xy.2+(L*h-u*w)=0 ∧
    (L*b)*xy.1^2+2*(L*c)*xy.1*xy.2+3*(L*D)*xy.2^2+(L*f-v*u)*xy.1+(2*L*g-v^2)*xy.2+(L*i-v*w)=0
  have hBc:B.card ≤ 12:=binary_cubic_critical_count (L*a) (L*b) (L*c) (L*D)
    (2*L*e-u^2) (L*f-u*v) (L*h-u*w) (L*f-v*u) (2*L*g-v^2) (L*i-v*w) h3 hD hAn
  let φ:=fun z:Fin 4→K=>(projectionBase d z 1,projectionBase d z 2)
  have hb(z:Fin 4→K)(ht:z 0=t):projectionBase d z=![t,(φ z).1,(φ z).2,0]:=by
    funext n;fin_cases n
    · simp [projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hd.1,ht]
    · rfl
    · rfl
    · exact (projection_base_identity d z hd.2.1).1
  have hmap:∀ z∈E,φ z∈B:=by
    intro z hz
    obtain ⟨hA,ht⟩:=mem_filter.mp hz
    obtain ⟨_,_,hwz,hGe,hGf⟩:=mem_filter.mp hA
    have hbase:=hb z ht
    unfold cubicMatchLevelGrad at hGe hGf
    rw [ht,hbase,hP1,hQ1] at hGe
    rw [ht,hbase,hP2,hQ2] at hGf
    unfold secantSigned at hwz
    rw [ht,hbase,hQ] at hwz
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · change 3*(L*a)*(φ z).1^2+2*(L*b)*(φ z).1*(φ z).2+(L*c)*(φ z).2^2+
        (2*L*e-u^2)*(φ z).1+(L*f-u*v)*(φ z).2+(L*h-u*w)=0
      dsimp [L,δ]
      linear_combination hGe-u*hwz
    · change (L*b)*(φ z).1^2+2*(L*c)*(φ z).1*(φ z).2+3*(L*D)*(φ z).2^2+
        (L*f-v*u)*(φ z).1+(2*L*g-v^2)*(φ z).2+(L*i-v*w)=0
      dsimp [L,δ]
      linear_combination hGf-v*hwz
  have hinj:Set.InjOn φ (E:Set (Fin 4→K)):=by
    intro z hz z' hz' he
    obtain ⟨hA,ht⟩:=mem_filter.mp hz
    obtain ⟨hA',ht'⟩:=mem_filter.mp hz'
    have hzW:secantSigned F d z= -k:=(mem_filter.mp hA).2.2.1
    have hz'W:secantSigned F d z'= -k:=(mem_filter.mp hA').2.2.1
    have heB:projectionBase d z=projectionBase d z':=by rw [hb z ht,hb z' ht',he]
    unfold secantSigned at hzW hz'W
    rw [ht,heB] at hzW
    rw [ht'] at hz'W
    have heh:L*(z 3-z' 3)=0:=by dsimp [L,δ];linear_combination hzW-hz'W
    have he3:=sub_eq_zero.mp ((mul_eq_zero.mp heh).resolve_left hL)
    rw [(projection_base_identity d z hd.2.1).2,(projection_base_identity d z' hd.2.1).2,heB,he3]
  exact (card_le_card_of_injOn φ hmap hinj).trans hBc

theorem native_cubic_level_critical_count (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hd:BaseSingular F d)(hlin:BinaryProjectionLinear F d)
    (hq:3 < Fintype.card K)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (han:∀ r:Fin 4→K,r 0=0 → r 3=0 → r≠0 → eval r (part F 3)≠0)
    (k:K):(cubicLevelCriticalAnchors F d k).card ≤ 12*Fintype.card K:=by
  classical
  let E:=cubicLevelCriticalAnchors F d k
  have he:E⊆(univ:Finset K).biUnion (fun t=>E.filter fun z=>z 0=t):=by
    intro z hz
    exact mem_biUnion.mpr ⟨z 0,mem_univ _,mem_filter.mpr ⟨hz,rfl⟩⟩
  calc
    _ ≤ _:=card_le_card he
    _ ≤ ∑ t:K,(E.filter fun z=>z 0=t).card:=card_biUnion_le
    _ ≤ ∑ t:K,12:=sum_le_sum fun t _=>native_cubic_level_critical_trace_count F hF d hd hlin hq h2 h3 han k t
    _=12*Fintype.card K:=by simp [mul_comm]
end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_opposite_signed_all_delta_projected_y_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hlin:BinaryProjectionLinear F d)(hv:eval v (part F 3)≠0)
    (h2:(2:K)≠0)
    (k:K) (hk:k≠0) (hw:secantSigned F d z = -k)
    (hη0:eval d (pderiv 0 (part F 3))≠0) (x:K)
    (hr:let b:=projectionBase d z
      let r0:Fin 4→K:=![1,0,0,0]+x•u
      projectionLeading F d (z 0)*(slopeTopQPoly F d r0 v).coeff 1-
        eval d (pderiv 0 (part F 3))*(line (directionalDerivative F d) b v).coeff 1≠0)
    (hg:k*(line (directionalDerivative F d) (projectionBase d z) v).coeff 1+
      2*projectionLeading F d (z 0)*((line F (projectionBase d z) v).coeff 1+
        z 3*(line (directionalDerivative F d) (projectionBase d z) v).coeff 1)≠0):
    (fixedHeightProjectedY F d z u v k x).card ≤ 8:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let η:=eval d (pderiv 0 (part F 3))
  let w:=secantSigned F d z
  let r0:Fin 4→K:=![1,0,0,0]+x•u
  let q:=slopeTopQPoly F d r0 v
  let p:=slopeTopPPoly F r0 v
  let q1:=slopeCoeffOnePoly (directionalDerivative F d) b r0 v
  let p2:=slopeF2Poly F b r0 v
  let p1:=slopeCoeffOnePoly F b r0 v
  let R:=fixedHeightPoly δ η (z 3) w k q p q1 p2 p1
  have hq2:=slopeTopQ_top F d r0 v
  have hzero:q.coeff 2=0:=hq2.coeff.trans (hlin v hv0 hv3)
  have hqdeg:q.natDegree ≤ 1:=by
    by_contra! hh
    have hdeg:q.natDegree=2:=by have h:=hq2.deg;change q.natDegree ≤ 2 at h;omega
    have hn:q≠0:=by intro hh;rw [hh,Polynomial.natDegree_zero] at hdeg;omega
    exact leadingCoeff_ne_zero.mpr hn (by rw [←coeff_natDegree,hdeg,hzero])
  have hpT:=slopeTopP_top F r0 v
  have hpdeg:p.natDegree=3:=natDegree_eq_of_le_of_coeff_ne_zero hpT.deg (hpT.coeff ▸ hv)
  have htwoFour:(4:K)≠0:=by simpa only [show (4:K)=2^2 by ring] using pow_ne_zero 2 h2
  have hR:(R≠0 ∧ R.natDegree ≤ 8):=by
    have hh:=cubic_opposite_signed_top δ η (z 3) k _ _ _ _ _ q p q1 p2 p1
        (TopBound.of_degree hqdeg) hpT (slopeCoeffOne_top _ b r0 v)
        (slopeF2_top F hF b r0 v hq) (slopeCoeffOne_top F b r0 v)
    have he:w= -k:=hw
    have heR:R=fixedHeightPoly δ η (z 3) (-k) k q p q1 p2 p1:=by rw [←he]
    rw [←heR] at hh
    refine ⟨?_,hh.deg⟩
    intro he
    have hc:=hh.coeff
    rw [he,Polynomial.coeff_zero] at hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr htwoFour) hk) hη0) hr) hg) (pow_ne_zero 2 hv) hc.symm
  have hRn:=hR.1
  have hsub:fixedHeightProjectedY F d z u v k x⊆R.roots.toFinset:=by
    intro y hy
    obtain ⟨ν,hν⟩:=(mem_filter.mp hy).2
    let r:=crossTraceRay u v (x,y)
    have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)
    have hη:projectionLeadingSlope F d r=η:=by unfold projectionLeadingSlope;change crossTraceRay u v (x,y) 0*eval d (pderiv 0 (part F 3))=η;rw [hr.1];simp [η]
    obtain ⟨hR',hS',hA⟩:=cross_fixed_level_relations F hF d z r hd hr.2 hq hz k ν hν
    simp only [hη] at hR' hS'
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let a:=Q.coeff 1+2*η*z 3
    let B0:=P.coeff 2+z 3*Q.coeff 2
    let C0:=P.coeff 1+z 3*Q.coeff 1+η*(z 3)^2
    have he:r0+y•v=r:=rfl
    have hh:=res22_common_root (δ*Q.coeff 2-η*a) (2*(δ*P.coeff 3-η*B0)) (a*P.coeff 3-Q.coeff 2*B0)
      (-η*(w+k)) (-k*Q.coeff 2-2*η*C0) ((w-k)*P.coeff 3-Q.coeff 2*C0) ν
      (by dsimp [a,B0,Q,P,b,δ];linear_combination hR') (by dsimp [C0,Q,P,b,w];linear_combination hS')
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hRn,Polynomial.IsRoot.def]
    change R.eval y=0
    simp only [R,fixedHeightPoly,res22,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_neg]
    rw [show q.eval y=Q.coeff 2 from (slopeTopQPoly_eval F hF d b r0 v y).trans (by rw [he]),
      show p.eval y=P.coeff 3 from (slopeTopPPoly_eval F hF b r0 v y).trans (by rw [he]),
      show q1.eval y=Q.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he]),
      show p2.eval y=P.coeff 2 from (slopeF2Poly_eval F hF b r0 v hq y).trans (by rw [he]),
      show p1.eval y=P.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he])]
    simpa [res22,a,B0,C0,mul_assoc] using hh
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hR.2))

end CR68N14
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_opposite_matching_all_delta_directions (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hlin:BinaryProjectionLinear F d)(hu:eval u (part F 3)≠0)(hv:eval v (part F 3)≠0)
    (h2:(2:K)≠0)
    (k:K) (hk:k≠0) (hw:secantSigned F d z = -k)
    (hη0:eval d (pderiv 0 (part F 3))≠0)
    (hr:∀ x:K,let b:=projectionBase d z
      let r0:Fin 4→K:=![1,0,0,0]+x•u
      projectionLeading F d (z 0)*(slopeTopQPoly F d r0 v).coeff 1-
        eval d (pderiv 0 (part F 3))*(line (directionalDerivative F d) b v).coeff 1≠0)
    (hg:k*(line (directionalDerivative F d) (projectionBase d z) v).coeff 1+
      2*projectionLeading F d (z 0)*((line F (projectionBase d z) v).coeff 1+
        z 3*(line (directionalDerivative F d) (projectionBase d z) v).coeff 1)≠0)
    (y0:K)(hres:∀ xy∈oppositeExceptionalRays F d z u v,xy.2=y0):
    (crossFixedHeightDirections F d z u v k).card ≤ 19*Fintype.card K:=by
  classical
  let E:=fun xy:K×K=>fixedHeightRegularDirections F d z (crossTraceRay u v xy) k
  let Y:=fun x:K=>fixedHeightProjectedY F d z u v k x
  let X:=oppositeExceptionalRays F d z u v
  let Good:Finset ((K×K)×K):=(univ:Finset K).biUnion fun x=>
    ((Y x).filter fun y=>(x,y)∉X).biUnion fun y=>(E (x,y)).image fun ν=>((x,y),ν)
  let Bad:Finset ((K×K)×K):=X.biUnion fun xy=>(E xy).image fun ν=>(xy,ν)
  have hsub:crossFixedHeightDirections F d z u v k⊆Good∪Bad:=by
    intro a ha
    obtain ⟨xy,_,ha'⟩:=mem_biUnion.mp ha
    obtain ⟨ν,hν,rfl⟩:=mem_image.mp ha'
    by_cases h:xy∈X
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨xy,h,mem_image.mpr ⟨ν,hν,rfl⟩⟩))
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨xy.1,mem_univ _,mem_biUnion.mpr
        ⟨xy.2,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨ν,hν⟩⟩,h⟩,mem_image.mpr ⟨ν,hν,rfl⟩⟩⟩))
  have hgrow (x:K):(((Y x).filter fun y=>(x,y)∉X).biUnion
      fun y=>(E (x,y)).image fun ν=>((x,y),ν)).card ≤ 16:=by
    calc
      _ ≤ ∑ y∈(Y x).filter (fun y=>(x,y)∉X),((E (x,y)).image fun ν=>((x,y),ν)).card:=card_biUnion_le
      _ ≤ ∑ y∈(Y x).filter (fun y=>(x,y)∉X),2:=by
        apply sum_le_sum
        intro y hy
        apply card_image_le.trans
        have hh:=cubic_opposite_signed_nu_count_or_exception F hF d z (crossTraceRay u v (x,y))
          hd (crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)).2 hq hz k hk hw
        rcases hh with hh|hh
        · exact hh
        · exact False.elim ((mem_filter.mp hy).2 (mem_filter.mpr ⟨mem_univ _,hh⟩))
      _=2*((Y x).filter fun y=>(x,y)∉X).card:=by simp [mul_comm]
      _ ≤ 2*(Y x).card:=Nat.mul_le_mul_left 2 (card_filter_le _ _)
      _ ≤ 16:=Nat.mul_le_mul_left 2 (cubic_opposite_signed_all_delta_projected_y_count F hF d z u v hd hq hz hu0 hu3 hv0 hv3 hlin hv h2 k hk hw hη0 x (hr x) hg)
  have hgood:Good.card ≤ 16*Fintype.card K:=by
    calc
      _ ≤ ∑ x:K,(((Y x).filter fun y=>(x,y)∉X).biUnion fun y=>(E (x,y)).image fun ν=>((x,y),ν)).card:=card_biUnion_le
      _ ≤ ∑ x:K,16:=sum_le_sum fun x _=>hgrow x
      _=16*Fintype.card K:=by simp [mul_comm]
  have h4:(4:K)≠0:=by simpa only [show (4:K)=2^2 by ring] using pow_ne_zero 2 h2
  have hX:X.card ≤ 3:=cubic_opposite_exceptional_rays_card F hF d z u v hq hu0 hu3 hv0 hv3 hlin hu hη0 h4 y0 hres
  have hbad:Bad.card ≤ 3*Fintype.card K:=by
    calc
      _ ≤ ∑ xy∈X,((E xy).image fun ν=>(xy,ν)).card:=card_biUnion_le
      _ ≤ ∑ xy∈X,Fintype.card K:=sum_le_sum fun xy _=>card_image_le.trans (card_le_univ _)
      _=X.card*Fintype.card K:=by simp
      _ ≤ 3*Fintype.card K:=Nat.mul_le_mul_right _ hX
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
end CR68N14

namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_opposite_matching_all_delta_global_pairs (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hdet:u 1*v 2-u 2*v 1≠0)
    (han:∀ r:Fin 4→K,r 0=0 → r 3=0 → r≠0 → eval r (part F 3)≠0)
    (hlin:BinaryProjectionLinear F d)(hu:eval u (part F 3)≠0)(hv:eval v (part F 3)≠0)
    (h2:(2:K)≠0)
    (k:K) (hk:k≠0) (hw:secantSigned F d z = -k)
    (hη0:eval d (pderiv 0 (part F 3))≠0)
    (hr:∀ x:K,let b:=projectionBase d z
      let r0:Fin 4→K:=![1,0,0,0]+x•u
      projectionLeading F d (z 0)*(slopeTopQPoly F d r0 v).coeff 1-
        eval d (pderiv 0 (part F 3))*(line (directionalDerivative F d) b v).coeff 1≠0)
    (hg:k*(line (directionalDerivative F d) (projectionBase d z) v).coeff 1+
      2*projectionLeading F d (z 0)*((line F (projectionBase d z) v).coeff 1+
        z 3*(line (directionalDerivative F d) (projectionBase d z) v).coeff 1)≠0)
    (y0:K)(hres:∀ xy∈oppositeExceptionalRays F d z u v,xy.2=y0)
    (S:Finset (Fin 4→K)) (hSz:∀ x∈S,eval x F=0) (hs:∀ x∈S,¬SingularTrace F (x 0))
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightGlobalPairs F d z S k).card ≤ 43*Fintype.card K:=by
  classical
  have hsub:fixedHeightGlobalPairs F d z S k⊆
      fixedHeightCrossPairs F d z S k∪throughThirdPairs F d z S Eq:=by
    intro xy hxy
    obtain ⟨hxy',hk',hA⟩:=mem_filter.mp hxy
    obtain ⟨hx,hy,hW,e,t,u,he,ht,hu,htu,hx',hy'⟩:=(mem_globalEqualThroughThirdPairs F d z S xy).mp hxy'
    by_cases he0:e 0=0
    · exact mem_union.mpr (Or.inr ((mem_throughThirdPairs F d z S Eq xy).mpr
        ⟨mem_product.mpr ⟨hx,hy⟩,hW,e,t,u,he0,he,ht,hu,htu,hx',hy'⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨(mem_crossThroughThirdPairs F d z S xy).mpr
        ⟨hx,hy,hW,e,t,u,he0,ht,hu,htu,hx',hy'⟩,hk',hA⟩))
  have hD:=cubic_opposite_matching_all_delta_directions F hF d z u v hd hq hz hu0 hu3 hv0 hv3
    hlin hu hv h2 k hk hw hη0 hr hg y0 hres
  have hcross:=fixed_height_cross_pair_packing_of_count F hF d z u v hd hu0 hu3 hv0 hv3 hdet k _ hD S hSz hcap
  have hwithin:=within_trace_third_bound_if_occupied F hF d z hd (by omega) h2 hz han S hSz hs hcap
  apply (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add hcross hwithin).trans ?_))
  omega
end CR68N14

namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
theorem native_cubic_opposite_all_delta_gradient_global_pairs (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K)(hd:BaseSingular F d)(hq:6 < Fintype.card K)
    (hz:eval z F=0)(h2:(2:K)≠0)
    (hlin:BinaryProjectionLinear F d)
    (han:∀ r:Fin 4→K,r 0=0 → r 3=0 → r≠0 → eval r (part F 3)≠0)
    (k:K)(hk:k≠0)(hw:secantSigned F d z = -k)
    (hη:eval d (pderiv 0 (part F 3))≠0)
    (hG:cubicMatchLevelGrad F d z k ![0,1,0,0]≠0 ∨ cubicMatchLevelGrad F d z k ![0,0,1,0]≠0)
    (hR:cubicMatchResidualGrad F d z ![0,1,0,0]≠0 ∨
      cubicMatchResidualGrad F d z ![0,0,1,0]≠0)
    (S:Finset (Fin 4→K))(hSz:∀ x∈S,eval x F=0)(hS:∀ x∈S,¬SingularTrace F (x 0))
    (hcap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightGlobalPairs F d z S k).card ≤ 43*Fintype.card K:=by
  obtain ⟨u,v,hu0,hu3,hv0,hv3,hdet,hru,hrv,hgv⟩:=cubic_match_adapted_basis F d z k hR hG
  have hun:u≠0:=by intro h;apply hdet;simp [h]
  have hvn:v≠0:=by intro h;apply hdet;simp [h]
  obtain ⟨hr,y0,hres⟩:=cubic_match_residual_frame F hF d z u v hlin hu0 hu3 hv0 hv3 hru hrv
  exact cubic_opposite_matching_all_delta_global_pairs F hF d z u v hd (by omega) hz hu0 hu3 hv0 hv3
    hdet han hlin (han u hu0 hu3 hun) (han v hv0 hv3 hvn) h2 k hk hw hη hr hgv y0 hres S hSz hS hcap

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

set_option maxHeartbeats 3000000 in
private def CubicResidualAligned (F:MvPolynomial (Fin 4) K)(d z:Fin 4→K):Prop:=
  cubicMatchResidualGrad F d z ![0,1,0,0]=0 ∧ cubicMatchResidualGrad F d z ![0,0,1,0]=0

set_option maxHeartbeats 3000000 in
theorem delta_zero_residual_level_gradient (F:MvPolynomial (Fin 4) K)(d z:Fin 4→K)
    (hδ:projectionLeading F d (z 0)=0)(k:K)(hk:k≠0)
    (hR:¬CubicResidualAligned F d z):
    cubicMatchLevelGrad F d z k ![0,1,0,0]≠0 ∨ cubicMatchLevelGrad F d z k ![0,0,1,0]≠0:=by
  by_contra! h
  apply hR
  unfold CubicResidualAligned
  unfold cubicMatchLevelGrad at h
  simp only [hδ,mul_zero,zero_mul,add_zero] at h
  unfold cubicMatchResidualGrad
  simp only [hδ,zero_mul,zero_sub]
  rw [(mul_eq_zero.mp h.1).resolve_left hk,(mul_eq_zero.mp h.2).resolve_left hk]
  simp

set_option maxHeartbeats 3000000 in
private noncomputable def cubicResidualMatchingThirds (F:MvPolynomial (Fin 4) K)(d:Fin 4→K)
    (S:Finset (Fin 4→K))(k:K):Finset (Fin 4→K):=by
  classical exact (globalForcedEqualThirds F d S).filter fun z=>k^2=(secantSigned F d z)^2 ∧ CubicResidualAligned F d z

set_option maxHeartbeats 3000000 in
private noncomputable def cubicReducedGoodThirds (F:MvPolynomial (Fin 4) K)(d:Fin 4→K)
    (S:Finset (Fin 4→K))(k:K):Finset (Fin 4→K):=by
  classical exact (globalForcedEqualThirds F d S).filter fun z=>
    z∉cubicDeltaCriticalAnchors F d ∧ z∉cubicLevelCriticalAnchors F d k ∧ z∉cubicResidualMatchingThirds F d S k

set_option maxHeartbeats 3000000 in
theorem cubic_residual_good_pair_bound (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hd:BaseSingular F d)(hq:13 < Fintype.card K)(h2:(2:K)≠0)
    (hQ:BinaryProjectionLinear F d)
    (han:∀ w:Fin 4→K,w 0=0 → w 3=0 → w≠0 → eval w (part F 3)≠0)
    (S:Finset (Fin 4→K))(hSz:∀ x∈S,eval x F=0)
    (hs:∀ x∈S,¬SingularTrace F (x 0))(k:K)(hk:k≠0)
    (z:Fin 4→K)(hz:z∈cubicReducedGoodThirds F d S k)
    (hcap:∀ T⊆S,T.card=3 → ¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightGlobalPairs F d z S k).card ≤ 43*Fintype.card K:=by
  classical
  obtain ⟨hzT,hn,hcrit,hbad⟩:=mem_filter.mp hz
  obtain ⟨_,hzF,_,_⟩:=mem_filter.mp hzT
  by_cases hS:S.Nonempty
  · obtain ⟨x,hx⟩:=hS
    have hnδ:projectionLeading F d (z 0)≠0 ∨ eval d (pderiv 0 (part F 3))≠0:=by
      by_cases hδ:projectionLeading F d (z 0)=0
      · exact Or.inr (delta_zero_eta_ne F d z hδ (x 0) (projection_leading_nonzero F d hd _ (hs x hx)))
      · exact Or.inl hδ
    by_cases hkw:k^2=(secantSigned F d z)^2
    · have hR:¬CubicResidualAligned F d z:=by
        intro hR
        exact hbad (mem_filter.mpr ⟨hzT,hkw,hR⟩)
      have hR':cubicMatchResidualGrad F d z ![0,1,0,0]≠0 ∨ cubicMatchResidualGrad F d z ![0,0,1,0]≠0:=by
        unfold CubicResidualAligned at hR
        by_contra! hh; exact hR hh
      have hsign:secantSigned F d z=k ∨ secantSigned F d z= -k:=by
        have he:(secantSigned F d z-k)*(secantSigned F d z+k)=0:=by linear_combination -hkw
        rcases mul_eq_zero.mp he with h|h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      rcases hsign with hw|hw
      · have hh:=native_cubic_same_sign_all_delta_global_pairs F hF d z hd (by omega) h2 hzF hQ hnδ hR' han S hSz hs hcap
        rw [hw] at hh
        exact hh.trans (Nat.mul_le_mul_right _ (by decide))
      · have hG:cubicMatchLevelGrad F d z k ![0,1,0,0]≠0 ∨ cubicMatchLevelGrad F d z k ![0,0,1,0]≠0:=by
          by_cases hδ:projectionLeading F d (z 0)=0
          · exact delta_zero_residual_level_gradient F d z hδ k hk hR
          · by_contra! hG
            exact hcrit (mem_filter.mpr ⟨mem_univ _,hδ,hw,hG.1,hG.2⟩)
        by_cases hη:eval d (pderiv 0 (part F 3))=0
        · exact (native_cubic_opposite_eta_zero_gradient_global_pairs F hF d z hd (by omega) h2 hzF hQ han k hk hw hη hG S hSz hs hcap).trans (Nat.mul_le_mul_right _ (by decide))
        · exact native_cubic_opposite_all_delta_gradient_global_pairs F hF d z hd (by omega) hzF h2 hQ han k hk hw hη hG hR' S hSz hs hcap
    · by_cases hδ:projectionLeading F d (z 0)=0
      · have hη:=hnδ.resolve_left (not_ne_iff.mpr hδ)
        exact (cubic_noncritical_delta_pair_bound F hF d z hd hδ (by omega) hzF hQ hη h2 hn han k hk hkw S hSz hs hcap).trans (Nat.mul_le_mul_right _ (by decide))
      · exact (cubic_fixed_height_global_pair_bound F hF d z hd hδ (by omega) h2 hzF hQ han k hk hkw S hSz hs hcap).trans (Nat.mul_le_mul_right _ (by decide))
  · have he:S=∅:=not_nonempty_iff_eq_empty.mp hS
    exact (card_le_card (filter_subset _ _)).trans ((global_equal_third_trivial_cap_bound F d z S hcap).trans (by simp [he]))

set_option maxHeartbeats 3000000 in
theorem cubic_residual_fixed_height_expansion (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hd:BaseSingular F d)(hq:13 < Fintype.card K)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (hQ:BinaryProjectionLinear F d)
    (han:∀ w:Fin 4→K,w 0=0 → w 3=0 → w≠0 → eval w (part F 3)≠0)
    (S:Finset (Fin 4→K))(hSz:∀ x∈S,eval x F=0)
    (hs:∀ x∈S,¬SingularTrace F (x 0))(k:K)(hk:k≠0)
    (hw:∀ x∈S,secantSigned F d x=k)
    (hlev:∀ x∈S,¬ProjectionLevelSingular F d (x 0) (projectionDiscriminant F d (projectionBase d x)))
    (hcap:∀ T⊆S,T.card=3 → ¬Collinear K (T:Set (Fin 4→K))):
    let q:=Fintype.card K
    S.card^2 ≤ (48*q+21)*S.card+43*q*(cubicReducedGoodThirds F d S k).card+
      S.card*(cubicResidualMatchingThirds F d S k).card:=by
  classical
  intro q
  let T:=globalForcedEqualThirds F d S
  let Good:=cubicReducedGoodThirds F d S k
  let Bad:=cubicResidualMatchingThirds F d S k
  let Critical:=T.filter fun z=>z∈cubicDeltaCriticalAnchors F d
  let CritLevel:=cubicLevelCriticalAnchors F d k
  let G:=regularEqualHeightPairs F d S
  let L:=fun z=>fixedHeightGlobalPairs F d z S k
  have hsub:G⊆T.biUnion L:=by
    intro xy hxy
    obtain ⟨z,hzF,hzS,hzpair⟩:=regular_pair_distinct_third_global F hF (by omega) d S hSz hcap xy hxy
    obtain ⟨hxa,hya,hW,hne,hA,hB,hC⟩:=(mem_regularEqualHeightPairs F d S xy).mp hxy
    exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hzF,hzS,⟨xy,hzpair⟩⟩,
      mem_filter.mpr ⟨hzpair,hw _ hxa,hA⟩⟩
  have hGood(z:Fin 4→K)(hz:z∈Good):(L z).card ≤ 43*q:=
    cubic_residual_good_pair_bound F hF d hd hq h2 hQ han S hSz hs k hk z hz hcap
  have hBad(z:Fin 4→K):(L z).card ≤ S.card:=
    (card_le_card (filter_subset _ _)).trans (global_equal_third_trivial_cap_bound F d z S hcap)
  have hTG:T.biUnion L⊆Good.biUnion L∪Bad.biUnion L∪Critical.biUnion L∪CritLevel.biUnion L:=by
    intro xy hxy
    obtain ⟨z,hz,hzL⟩:=mem_biUnion.mp hxy
    by_cases hC:z∈cubicDeltaCriticalAnchors F d
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,hC⟩,hzL⟩))))
    by_cases hL:z∈CritLevel
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨z,hL,hzL⟩))
    by_cases hB:z∈Bad
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨z,hB,hzL⟩))))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,hC,hL,hB⟩,hzL⟩))))))
  have hGc:(Good.biUnion L).card ≤ 43*q*Good.card:=by
    exact (card_biUnion_le).trans ((sum_le_sum hGood).trans (by simp [mul_comm]))
  have hBc:(Bad.biUnion L).card ≤ S.card*Bad.card:=by
    exact card_biUnion_le.trans ((sum_le_sum fun z _=>hBad z).trans (by simp [mul_comm]))
  have hCc:(Critical.biUnion L).card ≤ S.card*Critical.card:=by
    exact card_biUnion_le.trans ((sum_le_sum fun z _=>hBad z).trans (by simp [mul_comm]))
  have hLc:(CritLevel.biUnion L).card ≤ S.card*CritLevel.card:=by
    exact card_biUnion_le.trans ((sum_le_sum fun z _=>hBad z).trans (by simp [mul_comm]))
  have hG:G.card ≤ 43*q*Good.card+S.card*Bad.card+S.card*Critical.card+S.card*CritLevel.card:=by
    apply (card_le_card (hsub.trans hTG)).trans
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hGc hBc)) hCc)) hLc)
  have hSC:S.card*Critical.card ≤ q*S.card:=by
    by_cases hS:S.Nonempty
    · obtain ⟨x,hx⟩:=hS
      by_cases hC:Critical.Nonempty
      · obtain ⟨z,hz⟩:=hC
        have hzC: z∈cubicDeltaCriticalAnchors F d:=(mem_filter.mp hz).2
        have hδ:projectionLeading F d (z 0)=0:=(mem_filter.mp hzC).2.1
        have hη:=delta_zero_eta_ne F d z hδ (x 0) (projection_leading_nonzero F d hd _ (hs x hx))
        have hcc:=cubic_delta_critical_count F hF d hd (by omega) h3 hη han
        have hsub:Critical⊆cubicDeltaCriticalAnchors F d:=fun z hz=>(mem_filter.mp hz).2
        have hcard:Critical.card ≤ q:=(card_le_card hsub).trans hcc
        simpa [mul_comm] using Nat.mul_le_mul_left S.card hcard
      · simp [not_nonempty_iff_eq_empty.mp hC]
    · simp [not_nonempty_iff_eq_empty.mp hS]
  have hLC:CritLevel.card ≤ 12*q:=native_cubic_level_critical_count F hF d hd hQ (by omega) h2 h3 han k
  have hLC':S.card*CritLevel.card ≤ 12*q*S.card:=by
    calc
      _ ≤ S.card*(12*q):=Nat.mul_le_mul_left _ hLC
      _=_:=by ring
  have hP:=cubic_global_regular_equal_height_pair_loss F hF d hd hq h2 hQ han S hSz hs
    (fun x hx=>by rw [hw x hx];exact hk) hlev hcap
  have hE:equalHeightPairs F d S=S.product S:=by
    ext xy
    rw [mem_equalHeightPairs]
    constructor
    · intro h;exact mem_product.mpr ⟨h.1,h.2.1⟩
    · intro he
      obtain ⟨hx,hy⟩:=mem_product.mp he
      exact ⟨hx,hy,(hw _ hx).trans (hw _ hy).symm⟩
  have hp:(S.product S).card=S.card*S.card:=card_product _ _
  rw [hE,hp,←pow_two] at hP
  change S.card^2 ≤ G.card+(35*q+21)*S.card at hP
  rw [show (48*q+21)*S.card=(35*q+21)*S.card+q*S.card+12*q*S.card by ring]
  change S.card^2 ≤ (35*q+21)*S.card+q*S.card+12*q*S.card+43*q*Good.card+S.card*Bad.card
  omega
end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N0 (line eval_line)
open CR68N12 CR68N3 CR68N8
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem quadratic_eval_formula (P:Polynomial K)(hP:P.natDegree ≤ 2)(t:K):
    P.eval t=P.coeff 2*t^2+P.coeff 1*t+P.coeff 0:=by
  have he:P=quadratic (P.coeff 2) (P.coeff 1) (P.coeff 0):=by
    ext n
    by_cases hn:n ≤ 2
    · interval_cases n <;> simp [quadratic,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X]
    · have hP0:P.coeff n=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hQ0:(quadratic (P.coeff 2) (P.coeff 1) (P.coeff 0)).coeff n=0:=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((quadratic_degree ..).trans_lt (by omega))
      rw [hP0,hQ0]
  conv_lhs => rw [he]
  simp [quadratic]

theorem line_quadratic_eval_formula (Q:MvPolynomial (Fin 4) K)(hQ:Q.totalDegree ≤ 2)
    (b r:Fin 4→K)(t:K):
    eval (b+t•r) Q=(line Q b r).coeff 2*t^2+(line Q b r).coeff 1*t+eval b Q:=by
  have he:=quadratic_eval_formula (line Q b r) (line_degree_general Q b r 2 hQ) t
  rw [eval_line] at he
  have h0:=quadratic_eval_formula (line Q b r) (line_degree_general Q b r 2 hQ) 0
  simp [eval_line] at h0
  rw [←h0] at he
  exact he

theorem quadratic_mixed_difference (Q:MvPolynomial (Fin 4) K)(hQ:Q.totalDegree ≤ 2)
    (w r:Fin 4→K):
    eval (w+r) Q-eval w Q-eval r Q+eval 0 Q=
      (line (part Q 2) w r).coeff 1:=by
  have hQ2 (v:Fin 4→K):(line Q 0 v).coeff 2=eval v (part Q 2):=
    line_coeff_general Q 0 v 2 hQ
  have hx:=line_quadratic_eval_formula Q hQ 0 (w+r) 1
  have hw:=line_quadratic_eval_formula Q hQ 0 w 1
  have hr:=line_quadratic_eval_formula Q hQ 0 r 1
  simp only [one_smul,zero_add,one_pow,mul_one,hQ2] at hx hw hr
  have hlin:(line Q 0 (w+r)).coeff 1=(line Q 0 w).coeff 1+(line Q 0 r).coeff 1:=by
    simp [line_coeff_one_deriv,Pi.add_apply,add_mul,sum_add_distrib]
  have hpart:=line_quadratic_eval_formula (part Q 2)
    (part_homogeneous Q 2).totalDegree_le w r 1
  have hpart2:(line (part Q 2) w r).coeff 2=eval r (part Q 2):=line_part_top Q w r 2
  simp only [hpart2,one_smul,one_pow,mul_one] at hpart
  linear_combination hx-hw-hr+hpart+ hlin

theorem cubic_projection_mixed_trace (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d r:Fin 4→K)(t:K):
    let w:Fin 4→K:=![1,0,0,0]
    let Q:=directionalDerivative F d
    eval (t•w+r) Q-eval (t•w) Q=
      eval r Q-eval 0 Q+t*(slopeTopQPoly F d w r).coeff 1:=by
  intro w Q
  have hQ:Q.totalDegree ≤ 2:=directionalDerivative_degree F hF d
  have htr:=line_quadratic_eval_formula Q hQ r w t
  have ht:=line_quadratic_eval_formula Q hQ 0 w t
  rw [zero_add] at ht
  have htop:(line Q r w).coeff 2=(line Q 0 w).coeff 2:=by rw [line_coeff_general Q r w 2 hQ,line_coeff_general Q 0 w 2 hQ]
  have hr:=line_quadratic_eval_formula Q hQ r w 1
  have hw:=line_quadratic_eval_formula Q hQ 0 w 1
  simp only [one_smul,zero_add,one_pow,mul_one] at hr hw
  have hmix:=quadratic_mixed_difference Q hQ w r
  have hlin:(line Q r w).coeff 1-(line Q 0 w).coeff 1=(slopeTopQPoly F d w r).coeff 1:=by
    change _=(line (part Q 2) w r).coeff 1
    rw [add_comm w r] at hmix
    linear_combination hmix-hr+hw-htop
  rw [add_comm (t•w) r,htr,ht,htop]
  linear_combination t*hlin

theorem cubic_residual_gradient_invariant (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K)(hd:BaseSingular F d)(hQ:BinaryProjectionLinear F d)
    (hq:3 < Fintype.card K)(hr0:r 0=0)(hr3:r 3=0):
    cubicMatchResidualGrad F d z r=cubicMatchResidualGrad F d 0 r:=by
  let Q:=directionalDerivative F d
  let b:=projectionBase d z
  let t:=z 0
  let w:Fin 4→K:=![1,0,0,0]
  have hb:b=![t,b 1,b 2,0]:=by
    funext n;fin_cases n
    · simp [b,t,projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hd.1]
    · rfl
    · rfl
    · exact (projection_base_identity d z hd.2.1).1
  have hQdeg:Q.totalDegree ≤ 2:=directionalDerivative_degree F hF d
  have hcoef(v:Fin 4→K):(line Q v r).coeff 1=eval (v+r) Q-eval v Q:=by
    have hh:=line_quadratic_eval_formula Q hQdeg v r 1
    have hz:(line Q v r).coeff 2=0:=(projection_coefficient_top_identity F hF d v r).trans (hQ r hr0 hr3)
    simp only [hz,one_smul,one_pow,mul_one,zero_add] at hh
    linear_combination -hh
  obtain ⟨a,b',c,hM,_,_⟩:=cubic_binary_projection_affine F hF d hQ hq t
  have hbadd:b+r=![t,b 1+r 1,b 2+r 2,0]:=by
    funext n;fin_cases n <;> simp [Pi.add_apply,hr0,hr3,show b 0=t from congrFun hb 0,show b 3=0 from congrFun hb 3]
  have hw:t•w=![t,0,0,0]:=by funext n;fin_cases n <;> simp [w,Pi.smul_apply,smul_eq_mul]
  have hwadd:t•w+r=![t,r 1,r 2,0]:=by
    funext n;fin_cases n <;> simp [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hr0,hr3]
  have hB:(line Q b r).coeff 1=eval (t•w+r) Q-eval (t•w) Q:=by
    rw [hcoef,hbadd,hb,hwadd,hw]
    change eval ![t,_,_,0] (directionalDerivative F d)-eval ![t,_,_,0] (directionalDerivative F d)=_
    rw [hM,hM,hM,hM]
    simp
    ring
  have hmix:=cubic_projection_mixed_trace F hF d r t
  change eval (t•w+r) Q-eval (t•w) Q=eval r Q-eval 0 Q+t*(slopeTopQPoly F d w r).coeff 1 at hmix
  have h0:projectionBase d (0:Fin 4→K)=0:=by simp [projectionBase]
  unfold cubicMatchResidualGrad
  rw [h0]
  change projectionLeading F d t*(slopeTopQPoly F d w r).coeff 1-
    eval d (pderiv 0 (part F 3))*(line Q b r).coeff 1=_
  rw [hB,hmix,hcoef 0,zero_add]
  unfold projectionLeading
  simp only [Pi.zero_apply,zero_mul,add_zero]
  ring

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_residual_alignment_constant (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K)(hd:BaseSingular F d)(hQ:BinaryProjectionLinear F d)
    (hq:3 < Fintype.card K):CubicResidualAligned F d z ↔ CubicResidualAligned F d 0:=by
  unfold CubicResidualAligned
  rw [cubic_residual_gradient_invariant F hF d z ![0,1,0,0] hd hQ hq rfl rfl,
      cubic_residual_gradient_invariant F hF d z ![0,0,1,0] hd hQ hq rfl rfl]

theorem cubic_residual_unaligned_fixed_height_expansion (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hd:BaseSingular F d)(hq:13 < Fintype.card K)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (hQ:BinaryProjectionLinear F d)(hR:¬CubicResidualAligned F d 0)
    (han:∀ w:Fin 4→K,w 0=0 → w 3=0 → w≠0 → eval w (part F 3)≠0)
    (S:Finset (Fin 4→K))(hSz:∀ x∈S,eval x F=0)
    (hs:∀ x∈S,¬SingularTrace F (x 0))(k:K)(hk:k≠0)
    (hw:∀ x∈S,secantSigned F d x=k)
    (hlev:∀ x∈S,¬ProjectionLevelSingular F d (x 0) (projectionDiscriminant F d (projectionBase d x)))
    (hcap:∀ T⊆S,T.card=3 → ¬Collinear K (T:Set (Fin 4→K))):
    let q:=Fintype.card K
    S.card^2 ≤ (48*q+21)*S.card+43*q*(cubicReducedGoodThirds F d S k).card:=by
  classical
  have he:cubicResidualMatchingThirds F d S k=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hR ((cubic_residual_alignment_constant F hF d z hd hQ (by omega)).mp (mem_filter.mp hz).2.2)
  have h:=cubic_residual_fixed_height_expansion F hF d hd hq h2 h3 hQ han S hSz hs k hk hw hlev hcap
  simpa [he] using h
end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12 CR68N3 CR68N8 CR68N7

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12 CR68N3 CR68N8 CR68N7

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12 CR68N3 CR68N8 CR68N7

theorem uniform_actual_cubic_unaligned_expansion_trim :
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime],3 < p→
      ∀ (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
        NoAffineSingular F→NoInfinitySingular F→
        (∀ w:Fin 4→ZMod p,w 0=0→ w 3=0→ w≠0→ eval w (part F 3)≠0)→
      ∀ d:Fin 4→ZMod p,BaseSingular F d→BinaryProjectionLinear F d→¬CubicResidualAligned F d 0→
      ∀ A:Finset (Fin 4→ZMod p),∀ m:ℕ,TraceCap p A→
        (∀ x∈A,eval x F=0)→(∀ x∈A,ExtensionSmoothTrace p F (x 0))→
      ∃ B:Finset (Fin 4→ZMod p),B⊆A ∧ TraceCap p B ∧ A.card ≤ B.card+(24*m+C)*p^2 ∧
        (∀ x∈B,ExtensionSmoothTrace p F (x 0) ∧ ¬TwistCoveredTrace B (x 0) ∧
          secantSigned F d x≠0 ∧
          ¬ProjectionLevelSingular F d (x 0) (projectionDiscriminant F d (projectionBase d x))) ∧
        (∀ x∈B,(thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
          (fun y=>projectionDiscriminant F d (projectionBase d y)) B m x).card < (p+1)/2 ∧
          m < (projectionRepertoire F d B (x 0) (projectionBase d x 2)).card) ∧
        (∀ x∈B,m*(p-(p+1)/2+1)+1 ≤ (projectedTrace d B (x 0)).card) ∧
        CubicProjectionBranch F d B ∧
        (∀ k:ZMod p,k≠0→ let S:=B.filter (fun x=>secantSigned F d x=k)
          S.card^2 ≤ (48*p+21)*S.card+43*p*(cubicReducedGoodThirds F d S k).card):=by
  classical
  obtain ⟨C,hC⟩:=critical_and_zero_level_trim
  obtain ⟨T,hT⟩:=uniform_protected_majority_twist_trim
  refine ⟨C+T+169,?_⟩
  intro p _ hp F hF hA hI han d hd hQ hR A m hcap hz hs
  by_cases hp13:13 < p
  · obtain ⟨S,hSA,hScard,hSgood⟩:=hC p (by omega) F hF han d hd A hz (fun x hx=>(hs x hx).1)
    have hScap:TraceCap p S:=fun U hU hc=>hcap U (hU.trans hSA) hc
    obtain ⟨B,hBS,hBcap,hBcard,hBprops,hBmajor,hBrow⟩:=hT p hp F hF hA hI han d hd S m hScap
      (fun x hx=>hz x (hSA hx)) (fun x hx=>hs x (hSA hx))
    have hBA:B⊆A:=hBS.trans hSA
    have hBgood:∀ x∈B,ExtensionSmoothTrace p F (x 0) ∧ ¬TwistCoveredTrace B (x 0) ∧
        secantSigned F d x≠0 ∧
        ¬ProjectionLevelSingular F d (x 0) (projectionDiscriminant F d (projectionBase d x)):=by
      intro x hx
      exact ⟨(hBprops x hx).1,(hBprops x hx).2,(hSgood x (hBS hx)).1,(hSgood x (hBS hx)).2⟩
    have h2:(2:ZMod p)≠0:=by
      intro h
      have hdvd:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp h
      exact (not_le_of_gt (by omega:2 < p)) (Nat.le_of_dvd (by decide:0 < 2) hdvd)
    have h4:(4:ZMod p)≠0:=by simpa only [show (4:ZMod p)=2^2 by ring] using pow_ne_zero 2 h2
    have h3:(3:ZMod p)≠0:=by
      intro h
      have hdvd:p∣3:=(ZMod.natCast_eq_zero_iff 3 p).mp h
      exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide:0 < 3) hdvd)
    have hcubic:CubicProjectionBranch F d B:=cubic_projection_branch_of_linear F hF d hd h4 han B
      (fun x hx=>(hBgood x hx).1.1) hQ
    refine ⟨B,hBA,hBcap,?_ ,hBgood,hBmajor,hBrow,hcubic,?_⟩
    · calc
        A.card ≤ S.card+C*p^2:=hScard
        _ ≤ B.card+(24*m+T)*p^2+C*p^2:=Nat.add_le_add_right hBcard _
        _=B.card+(24*m+(C+T))*p^2:=by ring
        _ ≤ B.card+(24*m+(C+T+169))*p^2:=Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    · intro k hk S
      have hSB:S⊆B:=filter_subset _ _
      have hScap:TraceCap p S:=fun U hU hc=>hBcap U (hU.trans hSB) hc
      have hL:=cubic_residual_unaligned_fixed_height_expansion F hF d hd (by simpa [ZMod.card] using hp13) h2 h3 hQ hR han S
        (fun x hx=>hz x (hBA (hSB hx))) (fun x hx=>(hBgood x (hSB hx)).1.1) k hk
        (fun x hx=>(mem_filter.mp hx).2) (fun x hx=>(hBgood x (hSB hx)).2.2.2) hScap
      simpa [ZMod.card] using hL
  · have hp2:p^2 ≤ 169:=by nlinarith
    have hAcard:A.card ≤ (24*m+(C+T+169))*p^2:=by
      calc
        A.card ≤ Fintype.card (Fin 4→ZMod p):=card_le_univ _
        _=p^4:=by simp [ZMod.card]
        _=p^2*p^2:=by ring
        _ ≤ 169*p^2:=Nat.mul_le_mul_right _ hp2
        _ ≤ (24*m+(C+T+169))*p^2:=Nat.mul_le_mul_right _ (by omega)
    have h4:(4:ZMod p)≠0:=by
      intro hz4
      have hdvd:p∣4:=(ZMod.natCast_eq_zero_iff 4 p).mp hz4
      have hp4:p ≤ 4:=Nat.le_of_dvd (by decide:0 < 4) hdvd
      have he:p=4:=by omega
      exact (by decide:¬Nat.Prime 4) (he ▸ (Fact.out:Nat.Prime p))
    have hcubic:CubicProjectionBranch F d (∅:Finset (Fin 4→ZMod p)):=cubic_projection_branch_of_linear F hF d hd h4 han ∅ (by simp) hQ
    refine ⟨∅,empty_subset _,?_ ,?_ ,?_ ,?_ ,?_ ,hcubic,?_⟩
    · intro S hS hc
      have he:S=∅:=subset_empty.mp hS
      simp [he] at hc
    · simpa using hAcard
    · simp
    · simp
    · simp
    · simp

end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N0 (line eval_line)
open CR68N12 CR68N3 CR68N8
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_residual_aligned_all_binary (F:MvPolynomial (Fin 4) K)(d:Fin 4→K)
    (hR:CubicResidualAligned F d 0)(r:Fin 4→K)(hr0:r 0=0)(hr3:r 3=0):
    cubicMatchResidualGrad F d 0 r=0:=by
  have he:r=r 1•(![0,1,0,0]:Fin 4→K)+r 2•(![0,0,1,0]:Fin 4→K):=by
    funext n;fin_cases n <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hr0,hr3]
  unfold CubicResidualAligned at hR
  conv_lhs => rw [he]
  rw [cubicMatchResidualGrad_add_smul,cubicMatchResidualGrad_smul,hR.1,hR.2]
  ring

theorem cubic_residual_aligned_projection_normal (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hQ:BinaryProjectionLinear F d)(hR:CubicResidualAligned F d 0)
    (hq:3 < Fintype.card K)(t0:K)(hδ0:projectionLeading F d t0≠0):
    ∃ α β:K,∀ t x y:K,
      eval ![t,x,y,0] (directionalDerivative F d)=
      eval ![t,0,0,0] (directionalDerivative F d)+projectionLeading F d t*(α*x+β*y):=by
  let Q:=directionalDerivative F d
  let w:Fin 4→K:=![1,0,0,0]
  let δ:=projectionLeading F d
  obtain ⟨a,b,c,hM,_,_⟩:=cubic_binary_projection_affine F hF d hQ hq t0
  refine ⟨a/δ t0,b/δ t0,?_⟩
  intro t x y
  let r:Fin 4→K:=![0,x,y,0]
  let A:=eval r Q-eval 0 Q
  let B:=(slopeTopQPoly F d w r).coeff 1
  let η:=eval d (pderiv 0 (part F 3))
  have hRr:=cubic_residual_aligned_all_binary F d hR r rfl rfl
  have h1:(line Q (0:Fin 4→K) r).coeff 1=A:=by
    have hh:=line_quadratic_eval_formula Q (directionalDerivative_degree F hF d) 0 r 1
    have hz:(line Q (0:Fin 4→K) r).coeff 2=0:=
      (projection_coefficient_top_identity F hF d 0 r).trans (hQ r rfl rfl)
    simp only [hz,one_smul,zero_add,one_pow,mul_one] at hh
    dsimp [A]
    linear_combination -hh
  have h0:projectionBase d (0:Fin 4→K)=0:=by simp [projectionBase]
  unfold cubicMatchResidualGrad at hRr
  rw [h0,show (line (directionalDerivative F d) 0 r).coeff 1=A from h1] at hRr
  change δ 0*B-η*A=0 at hRr
  have hscale:δ t0*(A+t*B)=δ t*(A+t0*B):=by
    unfold δ projectionLeading at *
    simp only [zero_mul,add_zero] at hRr
    change (eval d (part F 2))*B-η*A=0 at hRr
    change (eval d (part F 2)+t0*η)*(A+t*B)=(eval d (part F 2)+t*η)*(A+t0*B)
    linear_combination (t-t0)*hRr
  have hmix (s:K):eval ![s,x,y,0] Q-eval ![s,0,0,0] Q=A+s*B:=by
    have hh:=cubic_projection_mixed_trace F hF d r s
    change eval (s•w+r) Q-eval (s•w) Q=A+s*B at hh
    have hw:s•w=![s,0,0,0]:=by funext n;fin_cases n <;> simp [w,Pi.smul_apply,smul_eq_mul]
    have hwr:s•w+r=![s,x,y,0]:=by funext n;fin_cases n <;> simp [w,r,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    rw [hwr,hw] at hh
    exact hh
  have ht0:A+t0*B=a*x+b*y:=by
    rw [←hmix t0]
    change eval ![t0,x,y,0] (directionalDerivative F d)-eval ![t0,0,0,0] (directionalDerivative F d)=_
    rw [hM,hM]
    ring
  rw [ht0] at hscale
  change eval ![t,x,y,0] Q=eval ![t,0,0,0] Q+δ t*(a/δ t0*x+b/δ t0*y)
  apply mul_left_cancel₀ hδ0
  have hfactor:δ t0*(a/δ t0*x+b/δ t0*y)=a*x+b*y:=by have hn:δ t0≠0:=hδ0; field_simp [hn]
  rw [mul_add,mul_left_comm (δ t0) (δ t),hfactor]
  linear_combination δ t0*hmix t+hscale

end CR68N14
end

section
open Polynomial
namespace CR68N4
variable {K:Type*} [Field K]

theorem cubic_aligned_opposite_top (δ eta h k qT pT q1T p2T p1T n:K)
    (q p q1 p2 p1:Polynomial K)(hq:TopBound 1 q qT)(hp:TopBound 3 p pT)
    (hq1:TopBound 1 q1 q1T)(hp2:TopBound 2 p2 p2T)(hp1:TopBound 1 p1 p1T)
    (hn:C δ*q-C eta*(q1+C (2*eta*h))=C n)
    (hgrad:δ*qT-eta*q1T=0):
    TopBound 7 (fixedHeightPoly δ eta h (-k) k q p q1 p2 p1)
      (-4*k*eta*n*(k*q1T+2*δ*(p1T+h*q1T))*pT^2):=by
  let a:=q1+C (2*eta*h)
  let B0:=p2+C h*q
  let C0:=p1+C h*q1+C (eta*h^2)
  have ha:TopBound 1 a q1T:=by simpa [a] using hq1.add ((TopBound.const (2*eta*h)).pad (show 0 < 1 by decide))
  have hB:TopBound 2 B0 p2T:=by simpa [B0] using hp2.add ((hq.scale h).pad (show 1 < 2 by decide))
  have hC:TopBound 1 C0 (p1T+h*q1T):=by
    simpa only [C0,add_zero] using (hp1.add (hq1.scale h)).add ((TopBound.const (eta*h^2)).pad (show 0 < 1 by decide))
  have hA:TopBound 0 (C δ*q-C eta*a) n:=by rw [show C δ*q-C eta*a=C n from hn];exact TopBound.const n
  have hD:TopBound 3 (C (2:K)*(C δ*p-C eta*B0)) (2*(δ*pT)):=by simpa using ((hp.scale δ).sub ((hB.scale eta).pad (show 2 < 3 by decide))).scale 2
  have hE:TopBound 4 (a*p-q*B0) (q1T*pT):=by
    simpa using (ha.mul hp).sub ((hq.mul hB).pad (show 3 < 4 by decide))
  have hH:TopBound 1 (-C k*q-C (2*eta)*C0) (-k*qT-2*eta*(p1T+h*q1T)):=by
    simpa [map_neg,neg_mul] using (hq.scale (-k)).sub (hC.scale (2*eta))
  have hI:TopBound 3 (C ((-k)-k)*p-q*C0) (((-k)-k)*pT):=by
    simpa using (hp.scale ((-k)-k)).sub ((hq.mul hC).pad (show 2 < 3 by decide))
  have h1:TopBound 7 ((C δ*q-C eta*a)^2*(C ((-k)-k)*p-q*C0)^2) 0:=
    (hA.sq.mul hI.sq).pad (by decide)
  have h2:=((hA.mul hD).mul hH).mul hI
  have h3:TopBound 7 ((C δ*q-C eta*a)*(a*p-q*B0)*(-C k*q-C (2*eta)*C0)^2) 0:=
    ((hA.mul hE).mul hH.sq).pad (by decide)
  have hh:=(h1.sub h2).add h3
  have he:fixedHeightPoly δ eta h (-k) k q p q1 p2 p1=
      (C δ*q-C eta*a)^2*(C ((-k)-k)*p-q*C0)^2-
      (C δ*q-C eta*a)*(C (2:K)*(C δ*p-C eta*B0))*(-C k*q-C (2*eta)*C0)*(C ((-k)-k)*p-q*C0)+
      (C δ*q-C eta*a)*(a*p-q*B0)*(-C k*q-C (2*eta)*C0)^2:=by simp [fixedHeightPoly,res22,a,B0,C0]
  rw [he]
  refine ⟨hh.deg,?_⟩
  rw [hh.coeff]
  linear_combination -4*k^2*n*pT^2*hgrad
end CR68N4
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N0 (line eval_line)
open CR68N12 CR68N3 CR68N8
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def cubicAlignedConstant (F:MvPolynomial (Fin 4) K)(d:Fin 4→K):K:=
  let Q:=line (directionalDerivative F d) 0 ![1,0,0,0]
  let δ0:=projectionLeading F d 0
  let η:=eval d (pderiv 0 (part F 3))
  δ0^2*Q.coeff 2-η*δ0*Q.coeff 1+η^2*eval 0 (directionalDerivative F d)

private noncomputable def cubicAlignedResidual (F:MvPolynomial (Fin 4) K)(d z:Fin 4→K):K:=
  crossSecantB2 F d z ![1,0,0,0]

theorem cubic_aligned_residual_constant_ray (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z r:Fin 4→K)(hd:BaseSingular F d)(hQ:BinaryProjectionLinear F d)
    (hR:CubicResidualAligned F d 0)(hq:3 < Fintype.card K)(hr0:r 0=1)(hr3:r 3=0):
    crossSecantB2 F d z r=cubicAlignedResidual F d z:=by
  let w:Fin 4→K:=![1,0,0,0]
  let v:=r-w
  have hv0:v 0=0:=by change r 0-1=0;rw [hr0,sub_self]
  have hv3:v 3=0:=by change r 3-0=0;rw [hr3,sub_zero]
  have he:w+v=r:=by dsimp [v];abel
  have hzero:=cubic_residual_gradient_invariant F hF d z v hd hQ hq hv0 hv3
  rw [cubic_residual_aligned_all_binary F d hR v hv0 hv3] at hzero
  have hh:=cubic_residual_affine F hF d z v hQ hv0 hv3
  change _ = _ at hh
  rw [show (![1,0,0,0]:Fin 4→K)+v=r from he,hzero,add_zero] at hh
  unfold cubicAlignedResidual crossSecantB2
  have hηr:projectionLeadingSlope F d r=eval d (pderiv 0 (part F 3)):=by unfold projectionLeadingSlope;rw [hr0,one_mul]
  have hηw:projectionLeadingSlope F d ![1,0,0,0]=eval d (pderiv 0 (part F 3)):=by unfold projectionLeadingSlope;simp
  rw [hηr,hηw]
  exact hh

theorem cubic_aligned_residual_signed_identity (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K)(hd:BaseSingular F d)(hQ:BinaryProjectionLinear F d)
    (hR:CubicResidualAligned F d 0)(hq:3 < Fintype.card K)(t0:K)(hδ0:projectionLeading F d t0≠0):
    projectionLeading F d (z 0)*cubicAlignedResidual F d z=
      cubicAlignedConstant F d-(eval d (pderiv 0 (part F 3)))^2*secantSigned F d z:=by
  let Q:=directionalDerivative F d
  let w:Fin 4→K:=![1,0,0,0]
  let δ:=projectionLeading F d
  let η:=eval d (pderiv 0 (part F 3))
  let t:=z 0
  let b:=projectionBase d z
  let q2:=(line Q 0 w).coeff 2
  let q1:=(line Q 0 w).coeff 1
  let q0:=eval 0 Q
  obtain ⟨a,e,hM⟩:=cubic_residual_aligned_projection_normal F hF d hQ hR hq t0 hδ0
  have hqM(s:K):eval ![s,0,0,0] Q=q2*s^2+q1*s+q0:=by
    have hh:=line_quadratic_eval_formula Q (directionalDerivative_degree F hF d) 0 w s
    have he:(0:Fin 4→K)+s•w=![s,0,0,0]:=by funext n;fin_cases n <;> simp [w,Pi.smul_apply,smul_eq_mul]
    rw [he] at hh
    exact hh
  have hbase:b=![t,b 1,b 2,0]:=by
    funext n;fin_cases n
    · simp [b,t,projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hd.1]
    · rfl
    · rfl
    · exact (projection_base_identity d z hd.2.1).1
  have hbasew:b+w=![t+1,b 1,b 2,0]:=by
    funext n;fin_cases n <;> simp [w,Pi.add_apply,show b 0=t from congrFun hbase 0,show b 3=0 from congrFun hbase 3]
  have hQ0:eval b Q=q2*t^2+q1*t+q0+δ t*(a*b 1+e*b 2):=by
    have hh:eval b Q=eval ![t,0,0,0] Q+δ t*(a*b 1+e*b 2):=
      (congrArg (fun u=>eval u Q) hbase).trans (hM t (b 1) (b 2))
    rw [hh,hqM]
  have hQw:eval (b+w) Q=q2*(t+1)^2+q1*(t+1)+q0+δ (t+1)*(a*b 1+e*b 2):=by
    have hh:eval (b+w) Q=eval ![t+1,0,0,0] Q+δ (t+1)*(a*b 1+e*b 2):=
      (congrArg (fun u=>eval u Q) hbasew).trans (hM (t+1) (b 1) (b 2))
    rw [hh,hqM]
  have htop:(line Q b w).coeff 2=q2:=by
    unfold q2
    rw [line_coeff_general Q b w 2 (directionalDerivative_degree F hF d),line_coeff_general Q 0 w 2 (directionalDerivative_degree F hF d)]
  have hQ1:(line Q b w).coeff 1=2*q2*t+q1+η*(a*b 1+e*b 2):=by
    have hh:=line_quadratic_eval_formula Q (directionalDerivative_degree F hF d) b w 1
    simp only [one_smul,one_pow,mul_one,htop,hQ0,hQw] at hh
    unfold δ projectionLeading at hh
    change _= _
    change _= _ at hh
    dsimp [η]
    linear_combination -hh
  have hW:secantSigned F d z=2*δ t*z 3+q2*t^2+q1*t+q0+δ t*(a*b 1+e*b 2):=by
    unfold secantSigned
    change 2*δ t*z 3+eval b Q=_
    rw [hQ0]
    ring
  unfold cubicAlignedResidual crossSecantB2 cubicAlignedConstant
  have hηw:projectionLeadingSlope F d ![1,0,0,0]=η:=by unfold projectionLeadingSlope;simp [η]
  rw [hηw]
  change δ t*(δ t*(line Q b w).coeff 2-η*((line Q b w).coeff 1+2*η*z 3))=
    (δ 0)^2*q2-η*δ 0*q1+η^2*q0-η^2*secantSigned F d z
  rw [htop,hQ1,hW]
  unfold δ projectionLeading
  dsimp [η]
  ring

theorem cubic_aligned_same_sign_no_cross (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K)(hd:BaseSingular F d)(hQ:BinaryProjectionLinear F d)
    (hR:CubicResidualAligned F d 0)(hq:3 < Fintype.card K)
    (hu0:u 0=0)(hu3:u 3=0)(hv0:v 0=0)(hv3:v 3=0)
    (hn:cubicAlignedResidual F d z≠0):
    crossFixedHeightDirections F d z u v (secantSigned F d z)=∅:=by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨xy,_,h⟩:=mem_biUnion.mp ha
  obtain ⟨ν,hν,rfl⟩:=mem_image.mp h
  let r:=crossTraceRay u v xy
  have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 xy
  obtain ⟨hW,hV⟩:=same_sign_direction_equations F hF d z r hd hr.2 ν hν
  have he:crossSecantB2 F d z r=0:=by
    unfold crossSecantB2
    linear_combination projectionLeading F d (z 0)*hV-projectionLeadingSlope F d r*hW
  exact hn ((cubic_aligned_residual_constant_ray F hF d z r hd hQ hR hq hr.1 hr.2).symm.trans he)
end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_aligned_opposite_projected_y_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0)
    (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hlin:BinaryProjectionLinear F d)(hv:eval v (part F 3)≠0)
    (hδ0:projectionLeading F d (z 0)≠0)(h2:(2:K)≠0)
    (k:K) (hk:k≠0) (hw:secantSigned F d z = -k)
    (hη0:eval d (pderiv 0 (part F 3))≠0) (x:K)
    (hAlign:CubicResidualAligned F d 0)(hn:cubicAlignedResidual F d z≠0)
    (hg:k*(line (directionalDerivative F d) (projectionBase d z) v).coeff 1+
      2*projectionLeading F d (z 0)*((line F (projectionBase d z) v).coeff 1+
        z 3*(line (directionalDerivative F d) (projectionBase d z) v).coeff 1)≠0):
    (fixedHeightProjectedY F d z u v k x).card ≤ 7:=by
  classical
  let b:=projectionBase d z
  let δ:=projectionLeading F d (z 0)
  let η:=eval d (pderiv 0 (part F 3))
  let w:=secantSigned F d z
  let r0:Fin 4→K:=![1,0,0,0]+x•u
  let q:=slopeTopQPoly F d r0 v
  let p:=slopeTopPPoly F r0 v
  let q1:=slopeCoeffOnePoly (directionalDerivative F d) b r0 v
  let p2:=slopeF2Poly F b r0 v
  let p1:=slopeCoeffOnePoly F b r0 v
  let R:=fixedHeightPoly δ η (z 3) w k q p q1 p2 p1
  have hq2:=slopeTopQ_top F d r0 v
  have hzero:q.coeff 2=0:=hq2.coeff.trans (hlin v hv0 hv3)
  have hqdeg:q.natDegree ≤ 1:=by
    by_contra! hh
    have hdeg:q.natDegree=2:=by have h:=hq2.deg;change q.natDegree ≤ 2 at h;omega
    have hn:q≠0:=by intro hh;rw [hh,Polynomial.natDegree_zero] at hdeg;omega
    exact leadingCoeff_ne_zero.mpr hn (by rw [←coeff_natDegree,hdeg,hzero])
  have hpT:=slopeTopP_top F r0 v
  have hpdeg:p.natDegree=3:=natDegree_eq_of_le_of_coeff_ne_zero hpT.deg (hpT.coeff ▸ hv)
  have htwoFour:(4:K)≠0:=by simpa only [show (4:K)=2^2 by ring] using pow_ne_zero 2 h2
  have hA:Polynomial.C δ*q-Polynomial.C η*(q1+Polynomial.C (2*η*z 3))=Polynomial.C (cubicAlignedResidual F d z):=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
    · intro y
      simp only [id_eq,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
      let r:=crossTraceRay u v (x,y)
      have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)
      have hη:projectionLeadingSlope F d r=η:=by unfold projectionLeadingSlope;change crossTraceRay u v (x,y) 0*η=η;rw [hr.1,one_mul]
      have he:r0+y•v=r:=rfl
      have hh:=cubic_aligned_residual_constant_ray F hF d z r hd hlin hAlign (by omega) hr.1 hr.2
      unfold crossSecantB2 at hh
      rw [hη] at hh
      rw [slopeTopQPoly_eval F hF d b r0 v y,slopeCoeffOnePoly_eval _ _ _ _ y,he]
      exact hh
    · have hA:TopBound 1 (Polynomial.C δ*q-Polynomial.C η*(q1+Polynomial.C (2*η*z 3)))
          (δ*q.coeff 1-η*(line (directionalDerivative F d) b v).coeff 1):=by
        simpa [q1] using ((TopBound.of_degree hqdeg).scale δ).sub
          (((slopeCoeffOne_top (directionalDerivative F d) b r0 v).add ((TopBound.const (2*η*z 3)).pad (show 0 < 1 by decide))).scale η)
      exact max_lt (hA.deg.trans_lt (by omega)) (by rw [Polynomial.natDegree_C];omega)
  have hgrad:δ*q.coeff 1-η*(line (directionalDerivative F d) b v).coeff 1=0:=by
    have hA':TopBound 1 (Polynomial.C δ*q-Polynomial.C η*(q1+Polynomial.C (2*η*z 3)))
          (δ*q.coeff 1-η*(line (directionalDerivative F d) b v).coeff 1):=by
        simpa [q1] using ((TopBound.of_degree hqdeg).scale δ).sub
          (((slopeCoeffOne_top (directionalDerivative F d) b r0 v).add ((TopBound.const (2*η*z 3)).pad (show 0 < 1 by decide))).scale η)
    have hh:=hA'.coeff
    rw [hA,Polynomial.coeff_C] at hh
    simpa using hh.symm
  have hR:(R≠0 ∧ R.natDegree ≤ 7):=by
    have hh:=cubic_aligned_opposite_top δ η (z 3) k _ _ _ _ _ (cubicAlignedResidual F d z) q p q1 p2 p1
        (TopBound.of_degree hqdeg) hpT (slopeCoeffOne_top _ b r0 v)
        (slopeF2_top F hF b r0 v hq) (slopeCoeffOne_top F b r0 v) hA hgrad
    have he:w= -k:=hw
    have heR:R=fixedHeightPoly δ η (z 3) (-k) k q p q1 p2 p1:=by rw [←he]
    rw [←heR] at hh
    refine ⟨?_,hh.deg⟩
    intro he
    have hc:=hh.coeff
    rw [he,Polynomial.coeff_zero] at hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr htwoFour) hk) hη0) hn) hg) (pow_ne_zero 2 hv) hc.symm
  have hRn:=hR.1
  have hsub:fixedHeightProjectedY F d z u v k x⊆R.roots.toFinset:=by
    intro y hy
    obtain ⟨ν,hν⟩:=(mem_filter.mp hy).2
    let r:=crossTraceRay u v (x,y)
    have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)
    have hη:projectionLeadingSlope F d r=η:=by unfold projectionLeadingSlope;change crossTraceRay u v (x,y) 0*eval d (pderiv 0 (part F 3))=η;rw [hr.1];simp [η]
    obtain ⟨hR',hS',hA⟩:=cross_fixed_level_relations F hF d z r hd hr.2 hq hz k ν hν
    simp only [hη] at hR' hS'
    let Q:=line (directionalDerivative F d) b r
    let P:=line F b r
    let a:=Q.coeff 1+2*η*z 3
    let B0:=P.coeff 2+z 3*Q.coeff 2
    let C0:=P.coeff 1+z 3*Q.coeff 1+η*(z 3)^2
    have he:r0+y•v=r:=rfl
    have hh:=res22_common_root (δ*Q.coeff 2-η*a) (2*(δ*P.coeff 3-η*B0)) (a*P.coeff 3-Q.coeff 2*B0)
      (-η*(w+k)) (-k*Q.coeff 2-2*η*C0) ((w-k)*P.coeff 3-Q.coeff 2*C0) ν
      (by dsimp [a,B0,Q,P,b,δ];linear_combination hR') (by dsimp [C0,Q,P,b,w];linear_combination hS')
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hRn,Polynomial.IsRoot.def]
    change R.eval y=0
    simp only [R,fixedHeightPoly,res22,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_neg]
    rw [show q.eval y=Q.coeff 2 from (slopeTopQPoly_eval F hF d b r0 v y).trans (by rw [he]),
      show p.eval y=P.coeff 3 from (slopeTopPPoly_eval F hF b r0 v y).trans (by rw [he]),
      show q1.eval y=Q.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he]),
      show p2.eval y=P.coeff 2 from (slopeF2Poly_eval F hF b r0 v hq y).trans (by rw [he]),
      show p1.eval y=P.coeff 1 from (slopeCoeffOnePoly_eval _ _ _ _ y).trans (by rw [he])]
    simpa [res22,a,B0,C0,mul_assoc] using hh
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hR.2))

end CR68N14
end

section
open Finset MvPolynomial Polynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
theorem cubic_aligned_opposite_direction_count (F:MvPolynomial (Fin 4) K) (hF:F.totalDegree ≤ 3)
    (d z u v:Fin 4→K) (hd:BaseSingular F d) (hq:4 < Fintype.card K)
    (hz:eval z F=0) (hu0:u 0=0) (hu3:u 3=0) (hv0:v 0=0) (hv3:v 3=0)
    (hδ:projectionLeading F d (z 0)≠0) (h2:(2:K)≠0)
    (k:K) (hk:k≠0) (hw:secantSigned F d z= -k)
    (hη:eval d (pderiv 0 (part F 3))≠0)(hR:CubicResidualAligned F d 0)(hn:cubicAlignedResidual F d z≠0)
    (hg:cubicMatchLevelGrad F d z k v≠0)
    (hlin:BinaryProjectionLinear F d)(hv:eval v (part F 3)≠0):
    (crossFixedHeightDirections F d z u v k).card ≤ 14*Fintype.card K:=by
  classical
  let E:=fun x y:K=>fixedHeightRegularDirections F d z (crossTraceRay u v (x,y)) k
  let Y:=fun x:K=>fixedHeightProjectedY F d z u v k x
  let L:Finset ((K×K)×K):=(univ:Finset K).biUnion fun x=>(Y x).biUnion fun y=>
    (E x y).image fun ν=>((x,y),ν)
  have hsub:crossFixedHeightDirections F d z u v k⊆L:=by
    intro a ha
    obtain ⟨xy,_,ha'⟩:=mem_biUnion.mp ha
    obtain ⟨ν,hν,rfl⟩:=mem_image.mp ha'
    exact mem_biUnion.mpr ⟨xy.1,mem_univ _,mem_biUnion.mpr
      ⟨xy.2,mem_filter.mpr ⟨mem_univ _,⟨ν,hν⟩⟩,mem_image.mpr ⟨ν,hν,rfl⟩⟩⟩
  have hL(x:K):((Y x).biUnion fun y=>(E x y).image fun ν=>((x,y),ν)).card ≤ 14:=by
    calc
      _ ≤ ∑ y∈Y x,((E x y).image fun ν=>((x,y),ν)).card:=card_biUnion_le
      _ ≤ ∑ y∈Y x,2:=by
        apply sum_le_sum
        intro y hy
        apply card_image_le.trans
        let r:=crossTraceRay u v (x,y)
        have hr:=crossTraceRay_coords u v hu0 hu3 hv0 hv3 (x,y)
        rcases cubic_opposite_signed_nu_count_or_exception F hF d z r hd hr.2 hq hz k hk hw with h|h
        · exact h
        · exfalso
          apply hn
          rw [←cubic_aligned_residual_constant_ray F hF d z r hd hlin hR (by omega) hr.1 hr.2]
          exact h.1
      _=2*(Y x).card:=by simp [mul_comm]
      _ ≤ 14:=Nat.mul_le_mul_left 2 (cubic_aligned_opposite_projected_y_count F hF d z u v hd hq hz hu0 hu3 hv0 hv3 hlin hv hδ h2 k hk hw hη x hR hn hg)
  calc
    _ ≤ L.card:=card_le_card hsub
    _ ≤ ∑ x:K,((Y x).biUnion fun y=>(E x y).image fun ν=>((x,y),ν)).card:=card_biUnion_le
    _ ≤ ∑ x:K,14:=sum_le_sum fun x _=>hL x
    _=14*Fintype.card K:=by simp [mul_comm]

theorem native_cubic_aligned_opposite_global_pairs (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K)(hd:BaseSingular F d)(hq:8 < Fintype.card K)
    (h2:(2:K)≠0)(hz:eval z F=0)(hlin:BinaryProjectionLinear F d)
    (han:∀ r:Fin 4→K,r 0=0 → r 3=0 → r≠0 → eval r (part F 3)≠0)
    (k:K)(hk:k≠0)(hw:secantSigned F d z= -k)
    (hη:eval d (pderiv 0 (part F 3))≠0)(hδ:projectionLeading F d (z 0)≠0)
    (hR:CubicResidualAligned F d 0)(hn:cubicAlignedResidual F d z≠0)
    (hG:cubicMatchLevelGrad F d z k ![0,1,0,0]≠0 ∨ cubicMatchLevelGrad F d z k ![0,0,1,0]≠0)
    (S:Finset (Fin 4→K))(hSz:∀ x∈S,eval x F=0)(hs:∀ x∈S,¬SingularTrace F (x 0))
    (hcap:∀ T⊆S,T.card=3 → ¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightGlobalPairs F d z S k).card ≤ 33*Fintype.card K:=by
  classical
  have hframe:∃ u v:Fin 4→K,u 0=0 ∧ u 3=0 ∧ v 0=0 ∧ v 3=0 ∧
    u 1*v 2-u 2*v 1≠0 ∧ cubicMatchLevelGrad F d z k v≠0:=by
    rcases hG with h|h
    · exact ⟨![0,0,1,0],![0,1,0,0],rfl,rfl,rfl,rfl,by simp,h⟩
    · exact ⟨![0,1,0,0],![0,0,1,0],rfl,rfl,rfl,rfl,by simp,h⟩
  obtain ⟨u,v,hu0,hu3,hv0,hv3,hdet,hgv⟩:=hframe
  have hvn:v≠0:=by intro h;apply hdet;simp [h]
  have hv:=han v hv0 hv3 hvn
  have hsub:fixedHeightGlobalPairs F d z S k⊆
      fixedHeightCrossPairs F d z S k∪throughThirdPairs F d z S Eq:=by
    intro xy hxy
    obtain ⟨hxy',hk',hA⟩:=mem_filter.mp hxy
    obtain ⟨hx,hy,hW,e,t,u,he,ht,hu,htu,hx',hy'⟩:=(mem_globalEqualThroughThirdPairs F d z S xy).mp hxy'
    by_cases he0:e 0=0
    · exact mem_union.mpr (Or.inr ((mem_throughThirdPairs F d z S Eq xy).mpr
        ⟨mem_product.mpr ⟨hx,hy⟩,hW,e,t,u,he0,he,ht,hu,htu,hx',hy'⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨(mem_crossThroughThirdPairs F d z S xy).mpr
        ⟨hx,hy,hW,e,t,u,he0,ht,hu,htu,hx',hy'⟩,hk',hA⟩))
  have hD:=cubic_aligned_opposite_direction_count F hF d z u v hd (by omega) hz hu0 hu3 hv0 hv3 hδ h2 k hk hw hη hR hn hgv hlin hv
  have hcross:=fixed_height_cross_pair_packing_of_count F hF d z u v hd hu0 hu3 hv0 hv3 hdet k _ hD S hSz hcap
  have hwithin:=within_trace_third_bound_if_occupied F hF d z hd (by omega) h2 hz han S hSz hs hcap
  apply (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add hcross hwithin).trans ?_))
  omega

theorem native_cubic_aligned_same_sign_global_pairs (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d z:Fin 4→K)(hd:BaseSingular F d)(hq:8 < Fintype.card K)
    (h2:(2:K)≠0)(hz:eval z F=0)(hlin:BinaryProjectionLinear F d)
    (han:∀ r:Fin 4→K,r 0=0 → r 3=0 → r≠0 → eval r (part F 3)≠0)
    (hR:CubicResidualAligned F d 0)(hn:cubicAlignedResidual F d z≠0)
    (S:Finset (Fin 4→K))(hSz:∀ x∈S,eval x F=0)(hs:∀ x∈S,¬SingularTrace F (x 0))
    (hcap:∀ T⊆S,T.card=3 → ¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightGlobalPairs F d z S (secantSigned F d z)).card ≤ 5*Fintype.card K:=by
  classical
  let u:Fin 4→K:=![0,1,0,0]
  let v:Fin 4→K:=![0,0,1,0]
  have hu0:u 0=0:=rfl
  have hu3:u 3=0:=rfl
  have hv0:v 0=0:=rfl
  have hv3:v 3=0:=rfl
  have hdet:u 1*v 2-u 2*v 1≠0:=by simp [u,v]
  let k:=secantSigned F d z
  have hsub:fixedHeightGlobalPairs F d z S k⊆
      fixedHeightCrossPairs F d z S k∪throughThirdPairs F d z S Eq:=by
    intro xy hxy
    obtain ⟨hxy',hk',hA⟩:=mem_filter.mp hxy
    obtain ⟨hx,hy,hW,e,t,u,he,ht,hu,htu,hx',hy'⟩:=(mem_globalEqualThroughThirdPairs F d z S xy).mp hxy'
    by_cases he0:e 0=0
    · exact mem_union.mpr (Or.inr ((mem_throughThirdPairs F d z S Eq xy).mpr
        ⟨mem_product.mpr ⟨hx,hy⟩,hW,e,t,u,he0,he,ht,hu,htu,hx',hy'⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨(mem_crossThroughThirdPairs F d z S xy).mpr
        ⟨hx,hy,hW,e,t,u,he0,ht,hu,htu,hx',hy'⟩,hk',hA⟩))
  have hD:crossFixedHeightDirections F d z u v k=∅:=cubic_aligned_same_sign_no_cross F hF d z u v hd hlin hR (by omega) hu0 hu3 hv0 hv3 hn
  have hDc:(crossFixedHeightDirections F d z u v k).card ≤ 0:=by simp [hD]
  have hcross:=fixed_height_cross_pair_packing_of_count F hF d z u v hd hu0 hu3 hv0 hv3 hdet k _ hDc S hSz hcap
  have hwithin:=within_trace_third_bound_if_occupied F hF d z hd (by omega) h2 hz han S hSz hs hcap
  apply (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add hcross hwithin).trans ?_))
  omega

end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N0 (line eval_line)
open CR68N4 CR68N11
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

set_option maxHeartbeats 3000000 in
private noncomputable def cubicAlignedGoodThirds (F:MvPolynomial (Fin 4) K)(d:Fin 4→K)
    (S:Finset (Fin 4→K))(k:K):Finset (Fin 4→K):=by
  classical exact (globalForcedEqualThirds F d S).filter fun z=>
    z∉cubicDeltaCriticalAnchors F d ∧ z∉cubicLevelCriticalAnchors F d k

set_option maxHeartbeats 3000000 in
private def CubicAlignedSafeLevel (F:MvPolynomial (Fin 4) K)(d:Fin 4→K)(k:K):Prop:=
  cubicAlignedConstant F d-(eval d (pderiv 0 (part F 3)))^2*k≠0 ∧
  cubicAlignedConstant F d+(eval d (pderiv 0 (part F 3)))^2*k≠0

set_option maxHeartbeats 3000000 in
theorem cubic_aligned_good_pair_bound (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hd:BaseSingular F d)(hq:13 < Fintype.card K)(h2:(2:K)≠0)
    (hQ:BinaryProjectionLinear F d)(hR:CubicResidualAligned F d 0)
    (han:∀ w:Fin 4→K,w 0=0 → w 3=0 → w≠0 → eval w (part F 3)≠0)
    (S:Finset (Fin 4→K))(hSz:∀ x∈S,eval x F=0)
    (hs:∀ x∈S,¬SingularTrace F (x 0))(k:K)(hk:k≠0)
    (hSafe:CubicAlignedSafeLevel F d k)(z:Fin 4→K)(hz:z∈cubicAlignedGoodThirds F d S k)
    (hcap:∀ T⊆S,T.card=3 → ¬Collinear K (T:Set (Fin 4→K))):
    (fixedHeightGlobalPairs F d z S k).card ≤ 43*Fintype.card K:=by
  classical
  obtain ⟨hzT,hn,hcrit⟩:=mem_filter.mp hz
  obtain ⟨_,hzF,_,_⟩:=mem_filter.mp hzT
  by_cases hS:S.Nonempty
  · obtain ⟨x,hx⟩:=hS
    have hnδ:projectionLeading F d (z 0)≠0 ∨ eval d (pderiv 0 (part F 3))≠0:=by
      by_cases hδ:projectionLeading F d (z 0)=0
      · exact Or.inr (delta_zero_eta_ne F d z hδ (x 0) (projection_leading_nonzero F d hd _ (hs x hx)))
      · exact Or.inl hδ
    by_cases hkw:k^2=(secantSigned F d z)^2
    · have hidentity:=cubic_aligned_residual_signed_identity F hF d z hd hQ hR (by omega)
          (x 0) (projection_leading_nonzero F d hd _ (hs x hx))
      have hsign:secantSigned F d z=k ∨ secantSigned F d z= -k:=by
        have he:(secantSigned F d z-k)*(secantSigned F d z+k)=0:=by linear_combination -hkw
        rcases mul_eq_zero.mp he with h|h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      have hnrhs:cubicAlignedConstant F d-(eval d (pderiv 0 (part F 3)))^2*secantSigned F d z≠0:=by
        rcases hsign with hh|hh
        · rw [hh];exact hSafe.1
        · rw [hh,mul_neg,sub_neg_eq_add];exact hSafe.2
      have hprod:projectionLeading F d (z 0)*cubicAlignedResidual F d z≠0:=by rw [hidentity];exact hnrhs
      have hδ:= (mul_ne_zero_iff.mp hprod).1
      have hResidual:= (mul_ne_zero_iff.mp hprod).2
      rcases hsign with hw|hw
      · have hh:=native_cubic_aligned_same_sign_global_pairs F hF d z hd (by omega) h2 hzF hQ han hR hResidual S hSz hs hcap
        rw [hw] at hh
        exact hh.trans (Nat.mul_le_mul_right _ (by decide))
      · have hG:cubicMatchLevelGrad F d z k ![0,1,0,0]≠0 ∨ cubicMatchLevelGrad F d z k ![0,0,1,0]≠0:=by
          by_contra! hG
          exact hcrit (mem_filter.mpr ⟨mem_univ _,hδ,hw,hG.1,hG.2⟩)
        by_cases hη:eval d (pderiv 0 (part F 3))=0
        · exact (native_cubic_opposite_eta_zero_gradient_global_pairs F hF d z hd (by omega) h2 hzF hQ han k hk hw hη hG S hSz hs hcap).trans (Nat.mul_le_mul_right _ (by decide))
        · exact (native_cubic_aligned_opposite_global_pairs F hF d z hd (by omega) h2 hzF hQ han k hk hw hη hδ hR hResidual hG S hSz hs hcap).trans (Nat.mul_le_mul_right _ (by decide))
    · by_cases hδ:projectionLeading F d (z 0)=0
      · have hη:=hnδ.resolve_left (not_ne_iff.mpr hδ)
        exact (cubic_noncritical_delta_pair_bound F hF d z hd hδ (by omega) hzF hQ hη h2 hn han k hk hkw S hSz hs hcap).trans (Nat.mul_le_mul_right _ (by decide))
      · exact (cubic_fixed_height_global_pair_bound F hF d z hd hδ (by omega) h2 hzF hQ han k hk hkw S hSz hs hcap).trans (Nat.mul_le_mul_right _ (by decide))
  · have he:S=∅:=not_nonempty_iff_eq_empty.mp hS
    exact (card_le_card (filter_subset _ _)).trans ((global_equal_third_trivial_cap_bound F d z S hcap).trans (by simp [he]))

set_option maxHeartbeats 3000000 in
theorem cubic_aligned_fixed_height_expansion (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hd:BaseSingular F d)(hq:13 < Fintype.card K)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (hQ:BinaryProjectionLinear F d)(hR:CubicResidualAligned F d 0)
    (han:∀ w:Fin 4→K,w 0=0 → w 3=0 → w≠0 → eval w (part F 3)≠0)
    (S:Finset (Fin 4→K))(hSz:∀ x∈S,eval x F=0)
    (hs:∀ x∈S,¬SingularTrace F (x 0))(k:K)(hk:k≠0)
    (hSafe:CubicAlignedSafeLevel F d k)
    (hw:∀ x∈S,secantSigned F d x=k)
    (hlev:∀ x∈S,¬ProjectionLevelSingular F d (x 0) (projectionDiscriminant F d (projectionBase d x)))
    (hcap:∀ T⊆S,T.card=3 → ¬Collinear K (T:Set (Fin 4→K))):
    let q:=Fintype.card K
    S.card^2 ≤ (48*q+21)*S.card+43*q*(cubicAlignedGoodThirds F d S k).card:=by
  classical
  intro q
  let T:=globalForcedEqualThirds F d S
  let Good:=cubicAlignedGoodThirds F d S k
  let Critical:=T.filter fun z=>z∈cubicDeltaCriticalAnchors F d
  let CritLevel:=cubicLevelCriticalAnchors F d k
  let G:=regularEqualHeightPairs F d S
  let L:=fun z=>fixedHeightGlobalPairs F d z S k
  have hsub:G⊆T.biUnion L:=by
    intro xy hxy
    obtain ⟨z,hzF,hzS,hzpair⟩:=regular_pair_distinct_third_global F hF (by omega) d S hSz hcap xy hxy
    obtain ⟨hxa,hya,hW,hne,hA,hB,hC⟩:=(mem_regularEqualHeightPairs F d S xy).mp hxy
    exact mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hzF,hzS,⟨xy,hzpair⟩⟩,
      mem_filter.mpr ⟨hzpair,hw _ hxa,hA⟩⟩
  have hGood(z:Fin 4→K)(hz:z∈Good):(L z).card ≤ 43*q:=
    cubic_aligned_good_pair_bound F hF d hd hq h2 hQ hR han S hSz hs k hk hSafe z hz hcap
  have hBad(z:Fin 4→K):(L z).card ≤ S.card:=
    (card_le_card (filter_subset _ _)).trans (global_equal_third_trivial_cap_bound F d z S hcap)
  have hTG:T.biUnion L⊆Good.biUnion L∪Critical.biUnion L∪CritLevel.biUnion L:=by
    intro xy hxy
    obtain ⟨z,hz,hzL⟩:=mem_biUnion.mp hxy
    by_cases hC:z∈cubicDeltaCriticalAnchors F d
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,hC⟩,hzL⟩))))
    by_cases hL:z∈CritLevel
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨z,hL,hzL⟩))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,hC,hL⟩,hzL⟩))))
  have hGc:(Good.biUnion L).card ≤ 43*q*Good.card:=by
    exact (card_biUnion_le).trans ((sum_le_sum hGood).trans (by simp [mul_comm]))
  have hCc:(Critical.biUnion L).card ≤ S.card*Critical.card:=by
    exact card_biUnion_le.trans ((sum_le_sum fun z _=>hBad z).trans (by simp [mul_comm]))
  have hLc:(CritLevel.biUnion L).card ≤ S.card*CritLevel.card:=by
    exact card_biUnion_le.trans ((sum_le_sum fun z _=>hBad z).trans (by simp [mul_comm]))
  have hG:G.card ≤ 43*q*Good.card+S.card*Critical.card+S.card*CritLevel.card:=by
    apply (card_le_card (hsub.trans hTG)).trans
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add hGc hCc)) hLc)
  have hSC:S.card*Critical.card ≤ q*S.card:=by
    by_cases hS:S.Nonempty
    · obtain ⟨x,hx⟩:=hS
      by_cases hC:Critical.Nonempty
      · obtain ⟨z,hz⟩:=hC
        have hzC: z∈cubicDeltaCriticalAnchors F d:=(mem_filter.mp hz).2
        have hδ:projectionLeading F d (z 0)=0:=(mem_filter.mp hzC).2.1
        have hη:=delta_zero_eta_ne F d z hδ (x 0) (projection_leading_nonzero F d hd _ (hs x hx))
        have hcc:=cubic_delta_critical_count F hF d hd (by omega) h3 hη han
        have hsub:Critical⊆cubicDeltaCriticalAnchors F d:=fun z hz=>(mem_filter.mp hz).2
        have hcard:Critical.card ≤ q:=(card_le_card hsub).trans hcc
        simpa [mul_comm] using Nat.mul_le_mul_left S.card hcard
      · simp [not_nonempty_iff_eq_empty.mp hC]
    · simp [not_nonempty_iff_eq_empty.mp hS]
  have hLC:CritLevel.card ≤ 12*q:=native_cubic_level_critical_count F hF d hd hQ (by omega) h2 h3 han k
  have hLC':S.card*CritLevel.card ≤ 12*q*S.card:=by
    calc
      _ ≤ S.card*(12*q):=Nat.mul_le_mul_left _ hLC
      _=_:=by ring
  have hP:=cubic_global_regular_equal_height_pair_loss F hF d hd hq h2 hQ han S hSz hs
    (fun x hx=>by rw [hw x hx];exact hk) hlev hcap
  have hE:equalHeightPairs F d S=S.product S:=by
    ext xy
    rw [mem_equalHeightPairs]
    constructor
    · intro h;exact mem_product.mpr ⟨h.1,h.2.1⟩
    · intro he
      obtain ⟨hx,hy⟩:=mem_product.mp he
      exact ⟨hx,hy,(hw _ hx).trans (hw _ hy).symm⟩
  have hp:(S.product S).card=S.card*S.card:=card_product _ _
  rw [hE,hp,←pow_two] at hP
  change S.card^2 ≤ G.card+(35*q+21)*S.card at hP
  rw [show (48*q+21)*S.card=(35*q+21)*S.card+q*S.card+12*q*S.card by ring]
  change S.card^2 ≤ (35*q+21)*S.card+q*S.card+12*q*S.card+43*q*Good.card
  omega
end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N12 CR68N3 CR68N8
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_aligned_safe_level_trim (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hd:BaseSingular F d)(hq:4 < Fintype.card K)(h4:(4:K)≠0)
    (han:∀ r:Fin 4→K,r 0=0 → r 3=0 → r≠0 → eval r (part F 3)≠0)
    (hn:eval d (pderiv 0 (part F 3))≠0 ∨ cubicAlignedConstant F d≠0)
    (A:Finset (Fin 4→K))(hAz:∀ x∈A,eval x F=0)(hAs:∀ x∈A,¬SingularTrace F (x 0)):
    ∃ B⊆A,A.card ≤ B.card+8*(Fintype.card K)^2 ∧
      (∀ x∈B,CubicAlignedSafeLevel F d (secantSigned F d x)):=by
  classical
  let B:=A.filter fun x=>CubicAlignedSafeLevel F d (secantSigned F d x)
  let C:=A.filter fun x=>¬CubicAlignedSafeLevel F d (secantSigned F d x)
  have hU:B∪C=A:=by
    ext x
    simp only [B,C,mem_union,mem_filter]
    tauto
  have hD:Disjoint B C:=disjoint_left.mpr (fun x hx hy=>(mem_filter.mp hy).2 (mem_filter.mp hx).2)
  have hBC:B.card+C.card=A.card:=by rw [←card_union_of_disjoint hD,hU]
  have hC:C.card ≤ 8*(Fintype.card K)^2:=by
    let η:=eval d (pderiv 0 (part F 3))
    by_cases hη:η=0
    · have hnK:=hn.resolve_left (not_ne_iff.mpr hη)
      have he:C=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        apply (mem_filter.mp hx).2
        unfold CubicAlignedSafeLevel
        change cubicAlignedConstant F d-η^2*secantSigned F d x≠0 ∧
          cubicAlignedConstant F d+η^2*secantSigned F d x≠0
        simp [hη,hnK]
      simp [he]
    · let k:=cubicAlignedConstant F d/η^2
      have hlev(x:Fin 4→K)(hx:x∈C):projectionDiscriminant F d (projectionBase d x)=k^2:=by
        have hbad:¬CubicAlignedSafeLevel F d (secantSigned F d x):=(mem_filter.mp hx).2
        unfold CubicAlignedSafeLevel at hbad
        have hs:secantSigned F d x=k ∨ secantSigned F d x= -k:=by
          by_cases h:cubicAlignedConstant F d-η^2*secantSigned F d x=0
          · left
            change cubicAlignedConstant F d-η^2*secantSigned F d x=0 at h
            apply (eq_div_iff (pow_ne_zero 2 hη)).mpr
            linear_combination -h
          · right
            have hplus:cubicAlignedConstant F d+η^2*secantSigned F d x=0:=by by_contra hn;exact hbad ⟨h,hn⟩
            have he:secantSigned F d x= -cubicAlignedConstant F d/η^2:=by
              apply (eq_div_iff (pow_ne_zero 2 hη)).mpr
              linear_combination hplus
            simpa [k,neg_div] using he
        rw [←signed_height_square_discriminant F hF d x hd hq (hAz x (mem_filter.mp hx).1)]
        rcases hs with hs|hs
        · rw [hs]
        · rw [hs,neg_sq]
      have h:=projection_discriminant_repertoire_bound F hF d hd hq h4
        (han ![0,1,0,0] rfl rfl (by intro hh;have hh':(1:K)=0:=congrFun hh 1;exact one_ne_zero hh'))
        C (fun _=>{k^2}) 1 (by simp)
        (fun x hx=>mem_singleton.mpr (hlev x hx))
        (fun x hx=>hAz x (mem_filter.mp hx).1) (fun x hx=>hAs x (mem_filter.mp hx).1)
      simpa using h
  exact ⟨B,filter_subset _ _,by omega,fun x hx=>(mem_filter.mp hx).2⟩
end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12 CR68N3 CR68N8 CR68N7

theorem uniform_actual_cubic_aligned_safe_expansion_trim :
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime],3 < p→
      ∀ (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
        NoAffineSingular F→NoInfinitySingular F→
        (∀ w:Fin 4→ZMod p,w 0=0→ w 3=0→ w≠0→ eval w (part F 3)≠0)→
      ∀ d:Fin 4→ZMod p,BaseSingular F d→BinaryProjectionLinear F d→CubicResidualAligned F d 0→
      (eval d (pderiv 0 (part F 3))≠0 ∨ cubicAlignedConstant F d≠0)→
      ∀ A:Finset (Fin 4→ZMod p),∀ m:ℕ,TraceCap p A→
        (∀ x∈A,eval x F=0)→(∀ x∈A,ExtensionSmoothTrace p F (x 0))→
      ∃ B:Finset (Fin 4→ZMod p),B⊆A ∧ TraceCap p B ∧ A.card ≤ B.card+(24*m+C)*p^2 ∧
        (∀ x∈B,ExtensionSmoothTrace p F (x 0) ∧ ¬TwistCoveredTrace B (x 0) ∧
          secantSigned F d x≠0 ∧
          ¬ProjectionLevelSingular F d (x 0) (projectionDiscriminant F d (projectionBase d x))) ∧
        (∀ x∈B,(thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
          (fun y=>projectionDiscriminant F d (projectionBase d y)) B m x).card < (p+1)/2 ∧
          m < (projectionRepertoire F d B (x 0) (projectionBase d x 2)).card) ∧
        (∀ x∈B,m*(p-(p+1)/2+1)+1 ≤ (projectedTrace d B (x 0)).card) ∧
        CubicProjectionBranch F d B ∧
        (∀ k:ZMod p,k≠0→ let S:=B.filter (fun x=>secantSigned F d x=k)
          S.card^2 ≤ (48*p+21)*S.card+43*p*(cubicAlignedGoodThirds F d S k).card):=by
  classical
  obtain ⟨C,hC⟩:=critical_and_zero_level_trim
  obtain ⟨T,hT⟩:=uniform_protected_majority_twist_trim
  refine ⟨C+T+177,?_⟩
  intro p _ hp F hF hA hI han d hd hQ hR hN A m hcap hz hs
  by_cases hp13:13 < p
  ·
    have h2:(2:ZMod p)≠0:=by
      intro h
      have hdvd:p∣2:=(ZMod.natCast_eq_zero_iff 2 p).mp h
      exact (not_le_of_gt (by omega:2 < p)) (Nat.le_of_dvd (by decide:0 < 2) hdvd)
    have h4:(4:ZMod p)≠0:=by simpa only [show (4:ZMod p)=2^2 by ring] using pow_ne_zero 2 h2
    obtain ⟨A0,hA0A,hA0card,hA0safe⟩:=cubic_aligned_safe_level_trim F hF d hd (by simpa [ZMod.card] using (show 4 < p by omega)) h4 han hN A hz (fun x hx=>(hs x hx).1)
    obtain ⟨S,hSA0,hScard,hSgood⟩:=hC p (by omega) F hF han d hd A0
      (fun x hx=>hz x (hA0A hx)) (fun x hx=>(hs x (hA0A hx)).1)
    have hSA:S⊆A:=hSA0.trans hA0A
    have hScap:TraceCap p S:=fun U hU hc=>hcap U (hU.trans hSA) hc
    obtain ⟨B,hBS,hBcap,hBcard,hBprops,hBmajor,hBrow⟩:=hT p hp F hF hA hI han d hd S m hScap
      (fun x hx=>hz x (hSA hx)) (fun x hx=>hs x (hSA hx))
    have hBA:B⊆A:=hBS.trans hSA
    have hBgood:∀ x∈B,ExtensionSmoothTrace p F (x 0) ∧ ¬TwistCoveredTrace B (x 0) ∧
        secantSigned F d x≠0 ∧
        ¬ProjectionLevelSingular F d (x 0) (projectionDiscriminant F d (projectionBase d x)):=by
      intro x hx
      exact ⟨(hBprops x hx).1,(hBprops x hx).2,(hSgood x (hBS hx)).1,(hSgood x (hBS hx)).2⟩
    have h3:(3:ZMod p)≠0:=by
      intro h
      have hdvd:p∣3:=(ZMod.natCast_eq_zero_iff 3 p).mp h
      exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide:0 < 3) hdvd)
    have hcubic:CubicProjectionBranch F d B:=cubic_projection_branch_of_linear F hF d hd h4 han B
      (fun x hx=>(hBgood x hx).1.1) hQ
    refine ⟨B,hBA,hBcap,?_ ,hBgood,hBmajor,hBrow,hcubic,?_⟩
    · calc
        A.card ≤ A0.card+8*p^2:=by simpa [ZMod.card] using hA0card
        _ ≤ S.card+C*p^2+8*p^2:=Nat.add_le_add_right hScard _
        _ ≤ B.card+(24*m+T)*p^2+C*p^2+8*p^2:=Nat.add_le_add_right (Nat.add_le_add_right hBcard _) _
        _=B.card+(24*m+(C+T+8))*p^2:=by ring
        _ ≤ B.card+(24*m+(C+T+177))*p^2:=Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    · intro k hk S
      have hSB:S⊆B:=filter_subset _ _
      have hScap:TraceCap p S:=fun U hU hc=>hBcap U (hU.trans hSB) hc
      by_cases hSN:S.Nonempty
      · obtain ⟨x,hx⟩:=hSN
        have hSafe:=hA0safe x (hSA0 (hBS (hSB hx)))
        rw [(mem_filter.mp hx).2] at hSafe
        have hL:=cubic_aligned_fixed_height_expansion F hF d hd (by simpa [ZMod.card] using hp13) h2 h3 hQ hR han S
          (fun x hx=>hz x (hBA (hSB hx))) (fun x hx=>(hBgood x (hSB hx)).1.1) k hk hSafe
          (fun x hx=>(mem_filter.mp hx).2) (fun x hx=>(hBgood x (hSB hx)).2.2.2) hScap
        simpa [ZMod.card] using hL
      · simp [not_nonempty_iff_eq_empty.mp hSN]
  · have hp2:p^2 ≤ 169:=by nlinarith
    have hAcard:A.card ≤ (24*m+(C+T+177))*p^2:=by
      calc
        A.card ≤ Fintype.card (Fin 4→ZMod p):=card_le_univ _
        _=p^4:=by simp [ZMod.card]
        _=p^2*p^2:=by ring
        _ ≤ 169*p^2:=Nat.mul_le_mul_right _ hp2
        _ ≤ (24*m+(C+T+177))*p^2:=Nat.mul_le_mul_right _ (by omega)
    have h4:(4:ZMod p)≠0:=by
      intro hz4
      have hdvd:p∣4:=(ZMod.natCast_eq_zero_iff 4 p).mp hz4
      have hp4:p ≤ 4:=Nat.le_of_dvd (by decide:0 < 4) hdvd
      have he:p=4:=by omega
      exact (by decide:¬Nat.Prime 4) (he ▸ (Fact.out:Nat.Prime p))
    have hcubic:CubicProjectionBranch F d (∅:Finset (Fin 4→ZMod p)):=cubic_projection_branch_of_linear F hF d hd h4 han ∅ (by simp) hQ
    refine ⟨∅,empty_subset _,?_ ,?_ ,?_ ,?_ ,?_ ,hcubic,?_⟩
    · intro S hS hc
      have he:S=∅:=subset_empty.mp hS
      simp [he] at hc
    · simpa using hAcard
    · simp
    · simp
    · simp
    · simp

end CR68N14
end

section

open Finset MvPolynomial
namespace CR68N14
open CR68N9 CR68N12 CR68N3 CR68N8 CR68N7

theorem uniform_actual_cubic_nondegenerate_expansion_trim :
    ∃ C:ℕ,∀ (p:ℕ) [Fact p.Prime],3 < p→
      ∀ (F:MvPolynomial (Fin 4) (ZMod p)),F.totalDegree ≤ 3→
        NoAffineSingular F→NoInfinitySingular F→
        (∀ w:Fin 4→ZMod p,w 0=0→ w 3=0→ w≠0→ eval w (part F 3)≠0)→
      ∀ d:Fin 4→ZMod p,BaseSingular F d→BinaryProjectionLinear F d→(¬CubicResidualAligned F d 0 ∨ eval d (pderiv 0 (part F 3))≠0 ∨ cubicAlignedConstant F d≠0)→
      ∀ A:Finset (Fin 4→ZMod p),∀ m:ℕ,TraceCap p A→
        (∀ x∈A,eval x F=0)→(∀ x∈A,ExtensionSmoothTrace p F (x 0))→
      ∃ B:Finset (Fin 4→ZMod p),B⊆A ∧ TraceCap p B ∧ A.card ≤ B.card+(24*m+C)*p^2 ∧
        (∀ x∈B,ExtensionSmoothTrace p F (x 0) ∧ ¬TwistCoveredTrace B (x 0) ∧
          secantSigned F d x≠0 ∧
          ¬ProjectionLevelSingular F d (x 0) (projectionDiscriminant F d (projectionBase d x))) ∧
        (∀ x∈B,(thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
          (fun y=>projectionDiscriminant F d (projectionBase d y)) B m x).card < (p+1)/2 ∧
          m < (projectionRepertoire F d B (x 0) (projectionBase d x 2)).card) ∧
        (∀ x∈B,m*(p-(p+1)/2+1)+1 ≤ (projectedTrace d B (x 0)).card) ∧
        CubicProjectionBranch F d B ∧
        (∀ k:ZMod p,k≠0→ let S:=B.filter (fun x=>secantSigned F d x=k)
          S.card^2 ≤ (48*p+21)*S.card+43*p*(globalForcedEqualThirds F d S).card):=by
  classical
  obtain ⟨C1,h1⟩:=uniform_actual_cubic_unaligned_expansion_trim
  obtain ⟨C2,h2⟩:=uniform_actual_cubic_aligned_safe_expansion_trim
  refine ⟨max C1 C2,?_⟩
  intro p _ hp F hF hA hI han d hd hQ hN A m hcap hz hs
  by_cases hR:CubicResidualAligned F d 0
  · have hN':eval d (pderiv 0 (part F 3))≠0 ∨ cubicAlignedConstant F d≠0:=hN.resolve_left (not_not.mpr hR)
    obtain ⟨B,hBA,hBcap,hBcard,hBgood,hBmajor,hBrow,hBbranch,hBmass⟩:=
      h2 p hp F hF hA hI han d hd hQ hR hN' A m hcap hz hs
    refine ⟨B,hBA,hBcap,hBcard.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left (le_max_right C1 C2) _)) _),
      hBgood,hBmajor,hBrow,hBbranch,?_⟩
    intro k hk S
    have hh:=hBmass k hk
    change S.card^2 ≤ (48*p+21)*S.card+43*p*(cubicAlignedGoodThirds F d S k).card at hh
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))) _)
  · obtain ⟨B,hBA,hBcap,hBcard,hBgood,hBmajor,hBrow,hBbranch,hBmass⟩:=
      h1 p hp F hF hA hI han d hd hQ hR A m hcap hz hs
    refine ⟨B,hBA,hBcap,hBcard.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left (le_max_left C1 C2) _)) _),
      hBgood,hBmajor,hBrow,hBbranch,?_⟩
    intro k hk S
    have hh:=hBmass k hk
    change S.card^2 ≤ (48*p+21)*S.card+43*p*(cubicReducedGoodThirds F d S k).card at hh
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))) _)
end CR68N14
end

section
open Finset MvPolynomial
namespace CR68N14
open CR68N0 (line eval_line)
open CR68N12 CR68N3 CR68N8
open CR68N4
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem cubic_exceptional_affine_projection (F:MvPolynomial (Fin 4) K)(hF:F.totalDegree ≤ 3)
    (d:Fin 4→K)(hd:BaseSingular F d)(hQ:BinaryProjectionLinear F d)
    (hR:CubicResidualAligned F d 0)(hq:3 < Fintype.card K)
    (hη:eval d (pderiv 0 (part F 3))=0)(hC:cubicAlignedConstant F d=0)
    (t0:K)(hδ:projectionLeading F d t0≠0):
    ∃ a b c e:K,(∀ t x y:K,eval ![t,x,y,0] (directionalDerivative F d)=a*t+b*x+c*y+e) ∧
      (∀ z:Fin 4→K,secantSigned F d z=a*z 0+b*projectionBase d z 1+c*projectionBase d z 2+e+
        2*projectionLeading F d 0*z 3):=by
  let Q:=directionalDerivative F d
  let w:Fin 4→K:=![1,0,0,0]
  let δ:=projectionLeading F d 0
  let q2:=(line Q 0 w).coeff 2
  let q1:=(line Q 0 w).coeff 1
  let q0:=eval 0 Q
  have hdconst(t:K):projectionLeading F d t=δ:=by unfold δ projectionLeading;rw [hη];ring
  have hδ0:δ≠0:=by simpa [hdconst] using hδ
  have hq2:q2=0:=by
    unfold cubicAlignedConstant at hC
    change δ^2*q2-(eval d (pderiv 0 (part F 3)))*δ*q1+(eval d (pderiv 0 (part F 3)))^2*q0=0 at hC
    rw [hη] at hC
    simp only [zero_mul,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at hC
    exact (mul_eq_zero.mp hC).resolve_left (pow_ne_zero 2 hδ0)
  have hqM(t:K):eval ![t,0,0,0] Q=q1*t+q0:=by
    have h:=line_quadratic_eval_formula Q (directionalDerivative_degree F hF d) 0 w t
    change eval (0+t•w) Q=q2*t^2+q1*t+q0 at h
    have he:(0:Fin 4→K)+t•w=![t,0,0,0]:=by funext n;fin_cases n <;> simp [w,Pi.smul_apply,smul_eq_mul]
    rw [he,hq2,zero_mul,zero_add] at h
    exact h
  obtain ⟨α,β,hM⟩:=cubic_residual_aligned_projection_normal F hF d hQ hR hq t0 hδ
  refine ⟨q1,δ*α,δ*β,q0,?_,?_⟩
  · intro t x y
    rw [hM,hdconst]
    change eval ![t,0,0,0] Q+δ*(α*x+β*y)=_
    rw [hqM]
    ring
  · intro z
    let b:=projectionBase d z
    have hb:b=![z 0,b 1,b 2,0]:=by
      funext n;fin_cases n
      · simp [b,projectionBase,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hd.1]
      · rfl
      · rfl
      · exact (projection_base_identity d z hd.2.1).1
    have he:eval b Q=eval ![z 0,0,0,0] Q+projectionLeading F d (z 0)*(α*b 1+β*b 2):=
      (congrArg (fun u=>eval u Q) hb).trans (hM (z 0) (b 1) (b 2))
    unfold secantSigned
    change 2*projectionLeading F d (z 0)*z 3+eval b Q=_
    rw [he,hdconst,hqM]
    change _=q1*z 0+δ*α*b 1+δ*β*b 2+q0+2*δ*z 3
    ring
end CR68N14
end

section

namespace CR68N14
open Finset MvPolynomial
private def CubicNoDegree23Singular (p:ℕ) [Fact p.Prime] (F:MvPolynomial (Fin 4) (ZMod p)):Prop :=
  (let G : MvPolynomial (Fin 5) (ZMod p) :=
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^3*rename Fin.succ (homogeneousComponent 0 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))^2*rename Fin.succ (homogeneousComponent 1 F) +
         (X (0:Fin 5) : MvPolynomial (Fin 5) (ZMod p))*rename Fin.succ (homogeneousComponent 2 F) +
         rename Fin.succ (homogeneousComponent 3 F);
       ¬∃ (E:Type) (hE:Field E) (hEfin:Fintype E),
        letI : Field E := hE
        letI : Fintype E := hEfin
        ∃ (_:CharP E p) (i:ZMod p →+*E), (Fintype.card E=p^2 ∨ Fintype.card E=p^3) ∧
          ∃ v:Fin 5 → E,v≠0 ∧ eval₂ i v G=0 ∧ ∀ j,eval₂ i v (pderiv j G)=0)
end CR68N14

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
open Finset MvPolynomial
open CR68N3 CR68N7 CR68N12 CR68N14 CR68N8

set_option maxHeartbeats 5000000 in
def H1 : Prop :=
  ∀ ε:ℝ,0 < ε → ∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3 < p →
    ∀ B:Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    ∀ F:MvPolynomial (Fin 4) (ZMod p),Irreducible F → F.totalDegree=3 →
      (¬∃ a:Fin 4 → ZMod p,eval a F=0 ∧ ∀ j,eval a (pderiv j F)=0) →
      (¬∃ v:Fin 4 → ZMod p,v≠0 ∧ eval v (homogeneousComponent 3 F)=0 ∧
        (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧
        eval v (homogeneousComponent 2 F)=0) →
      CubicNoDegree23Singular p F →
      (∀ x∈B,eval x F=0) →
      (∀ w:Fin 4 → ZMod p,w 0=0 → w 3=0 → w≠0 → eval w (homogeneousComponent 3 F)≠0) →
      (∀ x∈B,x 0∉CR68N3.criticalTraceSet F) →
      (∀ x∈B,¬CR68N7.TwistCoveredTrace B (x 0)) →
      (∀ x∈B,ExtensionSmoothTrace p F (x 0)) →
      ∀ d:Fin 4 → ZMod p,BaseSingular F d →
      (∀ x∈B,⌊(p:ℝ)^ε⌋₊ < (projectionRepertoire F d B (x 0) (projectionBase d x 2)).card) →
      (∀ x∈B,(CR68N9.thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
        (fun y=>projectionDiscriminant F d (projectionBase d y)) B ⌊(p:ℝ)^ε⌋₊ x).card < (p+1)/2) →
      (∀ x∈B,⌊(p:ℝ)^ε⌋₊*(p-(p+1)/2+1)+1 ≤ (projectedTrace d B (x 0)).card) →
      CubicProjectionBranch F d B →
      (¬CubicResidualAligned F d 0 ∨ eval d (pderiv 0 (part F 3))≠0 ∨ cubicAlignedConstant F d≠0) →
      (∀ x∈B,secantSigned F d x≠0 ∧
        ¬ProjectionLevelSingular F d (x 0) (projectionDiscriminant F d (projectionBase d x))) →
      (∀ k:ZMod p,k≠0 → let S:=B.filter (fun x=>secantSigned F d x=k)
        S.card^2 ≤ (48*p+21)*S.card+43*p*(globalForcedEqualThirds F d S).card) →
      (B.card:ℝ) ≤ C*(p:ℝ)^(2+ε)

set_option maxHeartbeats 5000000 in
def H2 : Prop :=
  ∀ ε:ℝ,0 < ε → ∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3 < p →
    ∀ B:Finset (Fin 4 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
    ∀ F:MvPolynomial (Fin 4) (ZMod p),Irreducible F → F.totalDegree=3 →
      (¬∃ a:Fin 4 → ZMod p,eval a F=0 ∧ ∀ j,eval a (pderiv j F)=0) →
      (¬∃ v:Fin 4 → ZMod p,v≠0 ∧ eval v (homogeneousComponent 3 F)=0 ∧
        (∀ j,eval v (pderiv j (homogeneousComponent 3 F))=0) ∧
        eval v (homogeneousComponent 2 F)=0) →
      CubicNoDegree23Singular p F →
      (∀ x∈B,eval x F=0) →
      (∀ w:Fin 4 → ZMod p,w 0=0 → w 3=0 → w≠0 → eval w (homogeneousComponent 3 F)≠0) →
      (∀ x∈B,x 0∉CR68N3.criticalTraceSet F) →
      (∀ x∈B,¬CR68N7.TwistCoveredTrace B (x 0)) →
      (∀ x∈B,ExtensionSmoothTrace p F (x 0)) →
      ∀ d:Fin 4 → ZMod p,BaseSingular F d →
      (∀ x∈B,⌊(p:ℝ)^ε⌋₊ < (projectionRepertoire F d B (x 0) (projectionBase d x 2)).card) →
      (∀ x∈B,(CR68N9.thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
        (fun y=>projectionDiscriminant F d (projectionBase d y)) B ⌊(p:ℝ)^ε⌋₊ x).card < (p+1)/2) →
      (∀ x∈B,⌊(p:ℝ)^ε⌋₊*(p-(p+1)/2+1)+1 ≤ (projectedTrace d B (x 0)).card) →
      CubicProjectionBranch F d B →
      CubicResidualAligned F d 0 → eval d (pderiv 0 (part F 3))=0 →
      cubicAlignedConstant F d=0 →
      (∃ a b c e:ZMod p,
        (∀ t x y:ZMod p,eval ![t,x,y,0] (directionalDerivative F d)=a*t+b*x+c*y+e) ∧
        (∀ z:Fin 4→ZMod p,secantSigned F d z=
          a*z 0+b*projectionBase d z 1+c*projectionBase d z 2+e+
          2*projectionLeading F d 0*z 3)) →
      (B.card:ℝ) ≤ C*(p:ℝ)^(2+ε)

set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 ε hε
  obtain ⟨C1,hC1⟩:=h1 ε hε
  obtain ⟨C2,hC2⟩:=h2 ε hε
  obtain ⟨C,hC⟩:=uniform_actual_cubic_nondegenerate_expansion_trim
  refine ⟨max 0 (max C1 C2)+(C:ℝ)+24,?_⟩
  intro p _ hp A hcap F hf hF hA hI hExt hz han hcrit htw hgood d hd hthick hmajor hrow hQ
  have hQ':CubicProjectionBranch F d A:=hQ
  have hA':NoAffineSingular F:=by intro x hx;exact hA ⟨x,hx⟩
  have hI':NoInfinitySingular F:=by intro v hv hs;exact hI ⟨v,hv,hs⟩
  let m:=⌊(p:ℝ)^ε⌋₊
  have hp1:(1:ℝ) ≤ (p:ℝ):=by exact_mod_cast (show 1 ≤ p by omega)
  have hp0:0 < (p:ℝ):=by positivity
  have hpow:(p:ℝ)^2 ≤ (p:ℝ)^(2+ε):=by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num;linarith)
  have hpow0:0 ≤ (p:ℝ)^(2+ε):=Real.rpow_nonneg (by positivity) _
  by_cases hN:¬CubicResidualAligned F d 0 ∨ eval d (pderiv 0 (part F 3))≠0 ∨ cubicAlignedConstant F d≠0
  · obtain ⟨B,hBA,hBcap,hBcard,hBprops,hBmajor,hBrow,hBbranch,hBmass⟩:=
      hC p hp F hF.le hA' hI' han d hd hQ'.1 hN A m hcap hz hgood
    have hBz:∀ b∈B,eval b F=0:=fun b hb=>hz b (hBA hb)
    have hBcrit:∀ b∈B,b 0∉criticalTraceSet F:=fun b hb=>hcrit b (hBA hb)
    have hBgood:∀ b∈B,ExtensionSmoothTrace p F (b 0):=fun b hb=>(hBprops b hb).1
    have hBtw:∀ b∈B,¬TwistCoveredTrace B (b 0):=fun b hb=>(hBprops b hb).2.1
    have hBthick:∀ b∈B,m < (projectionRepertoire F d B (b 0) (projectionBase d b 2)).card:=
      fun b hb=>(hBmajor b hb).2
    have hBmaj:∀ b∈B,(CR68N9.thinDirections (fun j=>baseDirectionLabel d (slopeDirection j))
      (fun y=>projectionDiscriminant F d (projectionBase d y)) B m b).card < (p+1)/2:=
      fun b hb=>(hBmajor b hb).1
    have hBheight:∀ b∈B,secantSigned F d b≠0 ∧ ¬ProjectionLevelSingular F d (b 0) (projectionDiscriminant F d (projectionBase d b)):=
      fun b hb=>(hBprops b hb).2.2
    have hbound:=hC1 p hp B hBcap F hf hF hA hI hExt hBz han hBcrit hBtw hBgood d hd hBthick hBmaj hBrow hBbranch hN hBheight hBmass
    have hBcardR:(A.card:ℝ) ≤ (B.card:ℝ)+(24*(m:ℝ)+(C:ℝ))*(p:ℝ)^2:=by exact_mod_cast hBcard
    have hCpow:(C:ℝ)*(p:ℝ)^2 ≤ (C:ℝ)*(p:ℝ)^(2+ε):=mul_le_mul_of_nonneg_left hpow (by positivity)
    have hm:(m:ℝ) ≤ (p:ℝ)^ε:=Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    have hmProd:24*(m:ℝ)*(p:ℝ)^2 ≤ 24*(p:ℝ)^(2+ε):=by
      calc
        _ ≤ 24*(p:ℝ)^ε*(p:ℝ)^2:=by gcongr
        _=24*(p:ℝ)^(2+ε):=by
          rw [←Real.rpow_two]
          rw [show (24:ℝ)*(p:ℝ)^ε*(p:ℝ)^(2:ℝ)=24*((p:ℝ)^(2:ℝ)*(p:ℝ)^ε) by ring,←Real.rpow_add hp0]
    have hmax:=mul_le_mul_of_nonneg_right ((le_max_left C1 C2).trans (le_max_right 0 _)) hpow0
    linarith
  · have hR:CubicResidualAligned F d 0:=by by_contra hh;exact hN (Or.inl hh)
    have hη:eval d (pderiv 0 (part F 3))=0:=by by_contra hh;exact hN (Or.inr (Or.inl hh))
    have hK:cubicAlignedConstant F d=0:=by by_contra hh;exact hN (Or.inr (Or.inr hh))
    by_cases hS:A.Nonempty
    · obtain ⟨x,hx⟩:=hS
      have hδ:=projection_leading_nonzero F d hd (x 0) (hgood x hx).1
      have hAffine:=cubic_exceptional_affine_projection F hF.le d hd hQ'.1 hR (by simpa [ZMod.card] using hp) hη hK (x 0) hδ
      have hbound:=hC2 p hp A hcap F hf hF hA hI hExt hz han hcrit htw hgood d hd hthick hmajor hrow hQ' hR hη hK hAffine
      have hmax:=mul_le_mul_of_nonneg_right ((le_max_right C1 C2).trans (le_max_right 0 _)) hpow0
      have hplus:0 ≤ ((C:ℝ)+24)*(p:ℝ)^(2+ε):=by positivity
      linarith
    · have he:A=∅:=not_nonempty_iff_eq_empty.mp hS
      rw [he]
      simp only [card_empty,Nat.cast_zero]
      positivity

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
end
