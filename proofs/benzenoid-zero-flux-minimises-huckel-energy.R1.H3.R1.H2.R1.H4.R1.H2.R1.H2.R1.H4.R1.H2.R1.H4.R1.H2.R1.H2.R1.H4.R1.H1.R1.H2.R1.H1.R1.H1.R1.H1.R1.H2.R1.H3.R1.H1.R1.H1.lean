import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib
/-! Original exact Straight normalized radial projection / physical witness. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/

section
namespace Astra2.BenzenoidFormalPhaseLaurent
open scoped BigOperators
abbrev PhaseLaurent (m:ℕ) := AddMonoidAlgebra ℂ (Fin m→ℤ)
noncomputable def phasePair {m:ℕ}(θ:Fin m→ℝ)(a:Fin m→ℤ):ℝ := ∑ j,(a j:ℝ)*θ j
lemma phasePair_add {m:ℕ}(θ:Fin m→ℝ)(a b:Fin m→ℤ):
    phasePair θ (a+b)=phasePair θ a+phasePair θ b := by
  simp only [phasePair,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]
lemma phasePair_single {m:ℕ}(θ:Fin m→ℝ)(j:Fin m)(s:ℤ):
    phasePair θ (fun k=>if k=j then s else 0)= (s:ℝ)*θ j := by
  classical
  unfold phasePair
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [h]
  · simp
noncomputable def phaseChar {m:ℕ}(θ:Fin m→ℝ) : Multiplicative (Fin m→ℤ) →* ℂ where
  toFun a := Complex.exp ((phasePair θ a.toAdd:ℂ)*Complex.I)
  map_one' := by
    change Complex.exp ((phasePair θ (0:Fin m→ℤ):ℂ)*Complex.I)=1
    simp [phasePair]
  map_mul' a b := by
    change Complex.exp ((phasePair θ (a.toAdd+b.toAdd):ℂ)*Complex.I)=_
    rw [phasePair_add,Complex.ofReal_add,add_mul,Complex.exp_add] <;> rfl
noncomputable def phaseEval {m:ℕ}(θ:Fin m→ℝ):PhaseLaurent m→ₐ[ℂ]ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin m→ℤ) (phaseChar θ)
@[simp] theorem phaseEval_single {m:ℕ}(θ:Fin m→ℝ)(a:Fin m→ℤ)(c:ℂ):
    phaseEval θ (AddMonoidAlgebra.single a c)=c*Complex.exp ((phasePair θ a:ℂ)*Complex.I) := by
  rw [phaseEval,AddMonoidAlgebra.lift_single] <;> rfl
theorem phaseEval_coeff_sum {m:ℕ}(θ:Fin m→ℝ)(p:PhaseLaurent m):
    phaseEval θ p=∑ a∈p.coeff.support,p.coeff a*Complex.exp ((phasePair θ a:ℂ)*Complex.I) := by
  rw [phaseEval,AddMonoidAlgebra.lift_apply'] <;> rfl
theorem phaseEval_real_gap {m:ℕ}(θ:Fin m→ℝ)(p:PhaseLaurent m):
    (phaseEval 0 p-phaseEval θ p).re=
      ∑ a∈p.coeff.support, ((p.coeff a).re*(1-Real.cos (phasePair θ a))+
        (p.coeff a).im*Real.sin (phasePair θ a)) := by
  rw [phaseEval_coeff_sum,phaseEval_coeff_sum,Complex.sub_re,Complex.re_sum,Complex.re_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have E:phasePair (0:Fin m→ℝ) a=0 := by simp [phasePair]
  rw [E,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring
end Astra2.BenzenoidFormalPhaseLaurent
end

section
namespace Astra2.BenzenoidFormalPhaseLaurent
open MvPolynomial
open scoped BigOperators
noncomputable def phasePolyGap {n m:ℕ}(P:MvPolynomial (Fin n) (PhaseLaurent m))(θ:Fin m→ℝ): MvPolynomial (Fin n) ℂ :=
  MvPolynomial.map (phaseEval (0:Fin m→ℝ)).toRingHom P -
    MvPolynomial.map (phaseEval θ).toRingHom P
lemma phasePolyGap_coeff {n m:ℕ}(P:MvPolynomial (Fin n) (PhaseLaurent m))(θ:Fin m→ℝ)(e:Fin n→₀ℕ):
    (phasePolyGap P θ).coeff e=phaseEval 0 (P.coeff e)-phaseEval θ (P.coeff e) := by
  simp only [phasePolyGap,MvPolynomial.coeff_sub,MvPolynomial.coeff_map] <;> rfl
lemma phasePolyGap_support_subset {n m:ℕ}(P:MvPolynomial (Fin n) (PhaseLaurent m))(θ:Fin m→ℝ):
    (phasePolyGap P θ).support⊆P.support := by
  intro e he
  by_contra h
  have E:P.coeff e=0 := MvPolynomial.notMem_support_iff.mp h
  exact (MvPolynomial.mem_support_iff.mp he) (by simp [phasePolyGap_coeff,E])
theorem arbitrary_weighted_phase_poly_gap {n m:ℕ}(P:MvPolynomial (Fin n) (PhaseLaurent m))
    (W:(Fin n→₀ℕ)→ℝ)(θ:Fin m→ℝ):
    (∑ e∈(phasePolyGap P θ).support, ((phasePolyGap P θ).coeff e).re*W e)=
      ∑ e∈P.support, W e*(∑ a∈(P.coeff e).coeff.support,
        (((P.coeff e).coeff a).re*(1-Real.cos (phasePair θ a))+
         ((P.coeff e).coeff a).im*Real.sin (phasePair θ a))) := by
  calc
    _=∑ e∈P.support, ((phasePolyGap P θ).coeff e).re*W e := by
      apply Finset.sum_subset (phasePolyGap_support_subset P θ)
      intro e he h
      simp [MvPolynomial.notMem_support_iff.mp h]
    _=_ := by
      apply Finset.sum_congr rfl
      intro e he
      rw [phasePolyGap_coeff,phaseEval_real_gap]
      exact mul_comm _ _
end Astra2.BenzenoidFormalPhaseLaurent
end

section
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Matrix MvPolynomial Astra2.BenzenoidFormalPhaseLaurent
open scoped BigOperators
theorem h1_literal : H1 := by
  intro P W φ E hE
  have EE (θ:Fin 6→ℝ) : E θ=(phaseEval θ).toRingHom := by
    apply RingHom.ext
    intro p
    change E θ p = phaseEval θ p
    rw [hE,phaseEval_coeff_sum]
    rfl
  simp only [EE]
  simpa only [phasePolyGap,phasePair] using arbitrary_weighted_phase_poly_gap P W φ
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
def take (e:Fin 17→₀ ℕ)(i:Fin 17):ℕ:=if i=1∨i=2 then min (e 1) (e 2) else if i=12∨i=13 then min (e 12) (e 13) else 0
noncomputable def normWeight (v:Fin 17→ℝ)(e:Fin 17→₀ ℕ):ℝ:=((∏ i,v i^(e i-take e i))*(v 15+(v 3)^2)^(min (e 1) (e 2))*(v 16+(v 14)^2)^(min (e 12) (e 13)))
lemma take_le (e : Fin 17→₀ ℕ)(i:Fin 17):take e i≤e i := by
  fin_cases i <;> simp [take,min_le_left,min_le_right]
lemma normWeight_eq (v:Fin 17→ℝ)(e:Fin 17→₀ ℕ)
    (h0:v 1*v 2=v 15+(v 3)^2) (h1:v 12*v 13=v 16+(v 14)^2) : (∏ i,v i^(e i))=normWeight v e := by
  have P : (∏ i,v i^(e i))=(∏ i,v i^(e i-take e i))*(∏ i,v i^(take e i)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [←pow_add,Nat.sub_add_cancel (take_le e i)]
  have Q : (∏ i,v i^(take e i))=(v 1*v 2)^(min (e 1) (e 2))*(v 12*v 13)^(min (e 12) (e 13)) := by
    simp [Fin.prod_univ_succ,take,mul_pow,mul_assoc]
  rw [P,Q,h0,h1,normWeight]
  ring
theorem normalized_eval_eq (p:MvPolynomial (Fin 17) ℂ)(v:Fin 17→ℝ)
    (h0:v 1*v 2=v 15+(v 3)^2) (h1:v 12*v 13=v 16+(v 14)^2) :
    (MvPolynomial.eval (fun i=>(v i:ℂ)) p).re=∑ e∈p.support,(p.coeff e).re*normWeight v e := by
  classical
  rw [MvPolynomial.eval_eq',Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e he
  have H : (∏ i,(v i:ℂ)^e i)=((∏ i,v i^e i:ℝ):ℂ) := by
    push_cast
    rfl
  rw [H,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [normWeight_eq v e h0 h1]
end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open scoped BigOperators
lemma prod_single_power (v:Fin 17→ℝ) (j:Fin 17) :
    (∏ i, v i^(Finsupp.single j (1:ℕ) i))=v j := by
  rw [←Finsupp.prod_fintype (Finsupp.single j (1:ℕ)) (fun i n=>v i^n) (fun _=>pow_zero _)]
  simp

lemma take_add_free (e:Fin 17→₀ ℕ) (j i:Fin 17)
    (h1:j≠1) (h2:j≠2) (h5:j≠12) (h6:j≠13) :
    take (e+Finsupp.single j 1) i=take e i := by
  simp [take,Finsupp.add_apply,Finsupp.single_apply,h1,h2,h5,h6,
    Ne.symm h1,Ne.symm h2,Ne.symm h5,Ne.symm h6]

theorem normWeight_mul_free (v:Fin 17→ℝ) (e:Fin 17→₀ ℕ) (j:Fin 17)
    (h1:j≠1) (h2:j≠2) (h5:j≠12) (h6:j≠13) :
    normWeight v (e+Finsupp.single j 1)=normWeight v e*v j := by
  let f : Fin 17→₀ℕ := e+Finsupp.single j 1
  have A (i:Fin 17) : f i-take f i=
      e i-take e i+Finsupp.single j 1 i := by
    dsimp only [f]
    rw [Finsupp.add_apply,take_add_free e j i h1 h2 h5 h6]
    have h := take_le e i
    omega
  have P : (∏ i,v i^(f i-take f i))=
      (∏ i,v i^(e i-take e i))*v j := by
    simp_rw [A,pow_add]
    rw [Finset.prod_mul_distrib,prod_single_power]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  simp only [f,Finsupp.add_apply,Finsupp.single_apply,h1,h2,h5,h6,
    Ne.symm h1,Ne.symm h2,Ne.symm h5,Ne.symm h6,if_false,add_zero]
  ring

/-- Adding the actual pair of physical PSD variables multiplies the normalized
weight by its substituted polynomial, with no PSD equality assumption. -/
theorem normWeight_mul_pair_1_2 (v:Fin 17→ℝ) (e:Fin 17→₀ ℕ) :
    normWeight v (e+Finsupp.single 1 1+Finsupp.single 2 1)=
      normWeight v e*(v 15+(v 3)^2) := by
  let f := e+Finsupp.single 1 (1:ℕ)+Finsupp.single 2 (1:ℕ)
  have A (i:Fin 17) : f i-take f i=e i-take e i := by
    fin_cases i <;> simp [f,take,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  have P : (∏ i,v i^(f i-take f i))=∏ i,v i^(e i-take e i) := by
    simp_rw [A]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  have M : min (f 1) (f 2)=min (e 1) (e 2)+1 := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  rw [M,pow_succ]
  have M5 : min (f 12) (f 13)=min (e 12) (e 13) := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply]
  rw [M5]
  ring

/-- Adding the actual pair of physical PSD variables multiplies the normalized
weight by its substituted polynomial, with no PSD equality assumption. -/
theorem normWeight_mul_pair_12_13 (v:Fin 17→ℝ) (e:Fin 17→₀ ℕ) :
    normWeight v (e+Finsupp.single 12 1+Finsupp.single 13 1)=
      normWeight v e*(v 16+(v 14)^2) := by
  let f := e+Finsupp.single 12 (1:ℕ)+Finsupp.single 13 (1:ℕ)
  have A (i:Fin 17) : f i-take f i=e i-take e i := by
    fin_cases i <;> simp [f,take,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  have P : (∏ i,v i^(f i-take f i))=∏ i,v i^(e i-take e i) := by
    simp_rw [A]
  change normWeight v f=_
  unfold normWeight
  rw [P]
  have M : min (f 12) (f 13)=min (e 12) (e 13)+1 := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply] <;> omega
  rw [M,pow_succ]
  have M1 : min (f 1) (f 2)=min (e 1) (e 2) := by
    simp [f,Finsupp.add_apply,Finsupp.single_apply]
  rw [M1]
  ring

end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open MvPolynomial
open scoped BigOperators
noncomputable def normLinear (v:Fin 17→ℝ) : MvPolynomial (Fin 17) ℝ →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (normWeight v)).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

lemma normLinear_apply (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ) :
    normLinear v P=∑ e∈P.support,P.coeff e*normWeight v e := by
  change Finsupp.linearCombination ℝ (normWeight v) (AddMonoidAlgebra.coeff P)=_
  rw [Finsupp.linearCombination_apply]
  rfl
lemma normLinear_monomial (v:Fin 17→ℝ) (e:Fin 17→₀ℕ) (c:ℝ) :
    normLinear v (monomial e c)=c*normWeight v e := by
  change Finsupp.linearCombination ℝ (normWeight v) (Finsupp.single e c)=_
  rw [Finsupp.linearCombination_single]
  rfl

lemma normLinear_mul_monomial (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ)
    (e:Fin 17→₀ℕ) (c a:ℝ) (h:∀ k,normWeight v (k+e)=normWeight v k*a) :
    normLinear v (P*monomial e c)=normLinear v P*c*a := by
  conv_lhs=>rw [P.as_sum]
  simp only [Finset.sum_mul,map_sum,monomial_mul,normLinear_monomial]
  rw [normLinear_apply,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [h]
  ring

theorem normLinear_mul_free (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ) (j:Fin 17)
    (h1:j≠1) (h2:j≠2) (h5:j≠12) (h6:j≠13) :
    normLinear v (P*X j)=normLinear v P*v j := by
  unfold X
  have E := normLinear_mul_monomial v P (Finsupp.single j 1) 1 (v j)
    (fun k=>normWeight_mul_free v k j h1 h2 h5 h6)
  simpa only [mul_one] using E

lemma normLinear_mul_pair_1_2 (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ):
    normLinear v (P*X 1*X 2)=normLinear v P*(v 15+(v 3)^2) := by
  rw [mul_assoc]
  unfold X
  rw [monomial_mul,mul_one]
  have E := normLinear_mul_monomial v P (Finsupp.single 1 1+Finsupp.single 2 1) 1 (v 15+(v 3)^2)
    (fun k=>by simpa only [add_assoc] using normWeight_mul_pair_1_2 v k)
  simpa only [mul_one] using E

lemma normLinear_mul_pair_12_13 (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ):
    normLinear v (P*X 12*X 13)=normLinear v P*(v 16+(v 14)^2) := by
  rw [mul_assoc]
  unfold X
  rw [monomial_mul,mul_one]
  have E := normLinear_mul_monomial v P (Finsupp.single 12 1+Finsupp.single 13 1) 1 (v 16+(v 14)^2)
    (fun k=>by simpa only [add_assoc] using normWeight_mul_pair_12_13 v k)
  simpa only [mul_one] using E

/-- Original two-sector substitution, preserving the normalized linear
functional despite not preserving ordinary evaluation on arbitrary magnitudes. -/
noncomputable def psdSub (i:Fin 17):MvPolynomial (Fin 17) ℝ :=
  if i=15 then X 1*X 2-X 3^2 else if i=16 then X 12*X 13-X 14^2 else X i
noncomputable def psdSpecialize : MvPolynomial (Fin 17) ℝ →+* MvPolynomial (Fin 17) ℝ :=
  MvPolynomial.eval₂Hom C psdSub

lemma normLinear_mul_sub (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ) (i:Fin 17) :
    normLinear v (P*psdSub i)=normLinear v (P*X i) := by
  by_cases h15:i=15
  · subst i
    unfold psdSub
    rw [if_pos rfl,mul_sub,map_sub,pow_two,←mul_assoc,←mul_assoc]
    rw [normLinear_mul_pair_1_2,
      normLinear_mul_free v (P*X 3) 3 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 3 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 15 (by decide) (by decide) (by decide) (by decide)]
    ring
  by_cases h16:i=16
  · subst i
    unfold psdSub
    rw [if_neg h15,if_pos rfl,mul_sub,map_sub,pow_two,←mul_assoc,←mul_assoc]
    rw [normLinear_mul_pair_12_13,
      normLinear_mul_free v (P*X 14) 14 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 14 (by decide) (by decide) (by decide) (by decide),
      normLinear_mul_free v P 16 (by decide) (by decide) (by decide) (by decide)]
    ring
  simp [psdSub,h15,h16]

lemma normLinear_pow_sub (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ) (i:Fin 17) (n:ℕ) :
    normLinear v (P*(psdSub i)^n)=normLinear v (P*(X i)^n) := by
  induction n generalizing P with
  | zero=>simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    calc
      _=normLinear v ((P*psdSub i)*(psdSub i)^n) := by congr 1;ac_rfl
      _=normLinear v ((P*psdSub i)*(X i)^n) := ih _
      _=normLinear v ((P*(X i)^n)*psdSub i) := by congr 1;ac_rfl
      _=normLinear v ((P*(X i)^n)*X i) := normLinear_mul_sub v _ i
      _=_ := by rw [mul_assoc]

lemma normLinear_prod_sub (v:Fin 17→ℝ) (S:Finset (Fin 17)) (e:Fin 17→ℕ)
    (P:MvPolynomial (Fin 17) ℝ) :
    normLinear v (P*∏ i∈S,(psdSub i)^e i)=normLinear v (P*∏ i∈S,(X i)^e i) := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty=>simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    calc
      _=normLinear v ((P*(psdSub i)^e i)*∏ j∈S,(psdSub j)^e j) := by congr 1;ac_rfl
      _=normLinear v ((P*(psdSub i)^e i)*∏ j∈S,(X j)^e j) := ih _
      _=normLinear v ((P*∏ j∈S,(X j)^e j)*(psdSub i)^e i) := by congr 1;ac_rfl
      _=normLinear v ((P*∏ j∈S,(X j)^e j)*(X i)^e i) := normLinear_pow_sub v _ i (e i)
      _=_ := by congr 1;ac_rfl

theorem normLinear_psdSpecialize (v:Fin 17→ℝ) (P:MvPolynomial (Fin 17) ℝ) :
    normLinear v (psdSpecialize P)=normLinear v P := by
  conv_lhs=>rw [P.as_sum]
  conv_rhs=>rw [P.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro e he
  change normLinear v (MvPolynomial.eval₂ C psdSub (monomial e (P.coeff e)))=_
  rw [MvPolynomial.eval₂_monomial,monomial_eq]
  rw [Finsupp.prod_fintype e (fun i n=>(psdSub i)^n) (fun _=>pow_zero _),
      Finsupp.prod_fintype e (fun i n=>(X i: MvPolynomial (Fin 17) ℝ)^n) (fun _=>pow_zero _)]
  exact normLinear_prod_sub v Finset.univ e (C (P.coeff e))
end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1
open Matrix
open scoped Matrix ComplexOrder BigOperators
noncomputable def oldMatrix (v:Fin 17→ℝ)(θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) ℂ:=
  let P (l:List (Fin 17)):= l.foldr (fun i r => v i*r) 1;let A (θ:Fin 6 → ℝ) (l:List (Fin 6 × ℤ)):= l.foldr (fun (i,j) r => (j:ℝ)*θ i+r) 0;let E (u:ℝ):ℂ:= Complex.exp ((u:ℂ)*Complex.I); ( let I:= Complex.I;let F (c:ℂ) (l:List (Fin 17)) (k:List (Fin 6×ℤ)):= c*(P l:ℂ)*E (A θ k);let u:= F 1 [] [];let x:= I*(F 1 [0] []);let d i:= F 1 [0,0,i] [];let p i j s:= F 1 [0,0,i] [(j,s)];let n i j s:= F (-1) [0,0,i] [(j,s)];!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
noncomputable def compactMatrix (v:Fin 17→ℝ)(θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) ℂ:=
  (let I:=Complex.I;let u:ℂ:=1;let x:=I*(v 0:ℂ);let d i:ℂ:=(v 0:ℂ)^2*v i;let e j (s:ℤ):=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
end Astra2.ForkAWeightedNativeBaseStraightCompactMatrixV1
end

section
namespace Astra2.BenzenoidScalarCertificate
open scoped BigOperators

/-- Monomials represented by genuine finite exponent vectors, avoiding
the repeated long factor lists of earlier finite four-core certificates. -/
noncomputable def expMono {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ) : ℝ :=
  ∏ i, v i^(k i)

def expSingle {n : ℕ} (i : Fin n) (d : ℕ) : Fin n→ℕ := fun j=>if j=i then d else 0

lemma expMono_nonneg {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ)
    (h : ∀ i,0≤v i) : 0≤expMono v k :=
  Finset.prod_nonneg (fun i _=>pow_nonneg (h i) _)

lemma expMono_add {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ) :
    expMono v (fun i=>k i+l i)=expMono v k*expMono v l := by
  simp [expMono,pow_add,Finset.prod_mul_distrib]

lemma expMono_single {n : ℕ} (v : Fin n→ℝ) (i : Fin n) (d : ℕ) :
    expMono v (expSingle i d)=v i^d := by
  classical
  unfold expMono expSingle
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji; simp [hji]
  · simp

/-- Replace only the excess donor power at a diagonal by twice its
power at the phase modulus, using the true local m²≤a inequality. -/
def expLowerStep {n : ℕ} (k l : Fin n→ℕ) (a m : Fin n) : Fin n→ℕ :=
  let d := l a-k a
  fun i=>l i-expSingle a d i+expSingle m (2*d) i

lemma expLowerStep_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ) (a m : Fin n)
    (hn : ∀ i,0≤v i) (h : (v m)^2≤v a) :
    expMono v (expLowerStep k l a m)≤expMono v l := by
  let d := l a-k a
  let base : Fin n→ℕ := fun i=>l i-expSingle a d i
  have he : l=(fun i=>base i+expSingle a d i) := by
    funext i
    by_cases hi : i=a
    · subst i
      simp [base,expSingle,d]
    · simp [base,expSingle,hi]
  change expMono v (fun i=>base i+expSingle m (2*d) i)≤_
  calc
    _ = expMono v base*(v m)^(2*d) := by rw [expMono_add,expMono_single]
    _ = expMono v base*((v m)^2)^d := by rw [pow_mul]
    _ ≤ expMono v base*(v a)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h _) (expMono_nonneg v _ hn)
    _ = expMono v l := by rw [he,expMono_add,expMono_single]

def expLowerAll {n : ℕ} (k : Fin n→ℕ) : List (Fin n×Fin n)→(Fin n→ℕ)→Fin n→ℕ
  | [],l=>l
  | p::ps,l=>expLowerAll k ps (expLowerStep k l p.1 p.2)

lemma expLowerAll_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ)
    (R : List (Fin n×Fin n)) (hn : ∀ i,0≤v i)
    (h : ∀ p∈R,(v p.2)^2≤v p.1) :
    expMono v (expLowerAll k R l)≤expMono v l := by
  induction R generalizing l with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact (ih (expLowerStep k l p.1 p.2) (fun q hq=>h q (List.mem_cons_of_mem _ hq))).trans
      (expLowerStep_bound v k l p.1 p.2 hn (h p (by simp)))

/-- Universal exact normalized exponent-ratio certificate. The finite
arithmetic checks are dominance of transformed donor exponents and the
rational product of the unused unit/half factors. No division by a
possibly zero physical variable occurs. -/
theorem expRatio_bound {n : ℕ} (v : Fin n→ℝ) (k l : Fin n→ℕ)
    (R : List (Fin n×Fin n)) (cap : Fin n→ℚ)
    (hn : ∀ i,0≤v i) (hR : ∀ p∈R,(v p.2)^2≤v p.1)
    (hdom : ∀ i,expLowerAll k R l i≤k i)
    (hcap : ∀ i,k i-expLowerAll k R l i≠0→v i≤(cap i:ℝ)) :
    expMono v k≤((∏ i,cap i^(k i-expLowerAll k R l i):ℚ):ℝ)*expMono v l := by
  let m := expLowerAll k R l
  let extra : Fin n→ℕ := fun i=>k i-m i
  have hm : expMono v m≤expMono v l := expLowerAll_bound v k l R hn hR
  have he : k=(fun i=>m i+extra i) := by
    funext i
    change k i=m i+(k i-m i)
    exact (Nat.add_sub_of_le (hdom i)).symm
  have hx : expMono v extra≤((∏ i,cap i^(extra i):ℚ):ℝ) := by
    unfold expMono
    push_cast
    apply Finset.prod_le_prod
    · intro i hi; exact pow_nonneg (hn i) _
    · intro i hi
      by_cases h0 : extra i=0
      · simp [h0]
      · exact pow_le_pow_left₀ (hn i) (hcap i h0) _
  change expMono v k≤((∏ i,cap i^(extra i):ℚ):ℝ)*expMono v l
  calc
    _ = expMono v m*expMono v extra := by rw [he,expMono_add]
    _ ≤ expMono v m*((∏ i,cap i^(extra i):ℚ):ℝ) :=
      mul_le_mul_of_nonneg_left hx (expMono_nonneg v m hn)
    _ ≤ expMono v l*((∏ i,cap i^(extra i):ℚ):ℝ) :=
      mul_le_mul_of_nonneg_right hm ((expMono_nonneg v extra hn).trans hx)
    _ = _ := mul_comm _ _

end Astra2.BenzenoidScalarCertificate
end

section
/-! Sparse determinant engine adapted to five phase coordinates from @yhay81,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

abbrev Exp5 := ℤ × ℤ × ℤ × ℤ × ℤ
abbrev LPoly := List (ℤ × Exp5)
abbrev UPoly := List (ℕ × LPoly)

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp5)
  deriving DecidableEq

def dotVec (v : Exp5) (φ : Fin 5 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2.1 : ℝ) * φ 3 + (v.2.2.2.2 : ℝ) * φ 4

def addVec (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

def negVec (a : Exp5) : Exp5 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2)

def ltVec (a b : Exp5) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 != b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1
  else a.2.2.2.2 < b.2.2.2.2

def insertLP (c : ℤ) (v : Exp5) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

def addLP (p q : LPoly) : LPoly :=
  p.foldl (fun acc x => insertLP x.1 x.2 acc) q

def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

def addUP (p q : UPoly) : UPoly :=
  p.foldl (fun acc x => insertUP x.1 x.2 acc) q

def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

noncomputable def evalLP (φ : Fin 5 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

noncomputable def evalUP (φ : Fin 5 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

noncomputable def evalEntryOff (φ : Fin 5 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

noncomputable def evalEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma dotVec_add (a b : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

lemma dotVec_neg (a : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

lemma dotVec_zero (φ : Fin 5 → ℝ) : dotVec (0, 0, 0, 0, 0) φ = 0 := by
  simp [dotVec]

lemma evalLP_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

lemma evalLP_addLP (φ : Fin 5 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q := by
  unfold addLP
  induction p generalizing q with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalLP_insertLP, evalLP]
    ring

lemma evalUP_insertUP (φ : Fin 5 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

lemma evalUP_addUP (φ : Fin 5 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q := by
  unfold addUP
  induction p generalizing q with
  | nil => simp [evalUP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalUP_insertUP, evalUP]
    ring

lemma evalLP_neg (φ : Fin 5 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

lemma evalUP_negUP (φ : Fin 5 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

lemma evalLP_shiftScale (φ : Fin 5 → ℝ) (sc : ℤ) (e : Exp5) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

lemma evalUP_shiftScaleUP (φ : Fin 5 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0, 0, 0, 0, 0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

lemma evalUP_mulEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0, 0, 0, 0, 0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows

lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 5 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

noncomputable def evalLPR (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

noncomputable def evalUPR (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

lemma evalLP_re (φ : Fin 5 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma evalUP_re (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

lemma evalUPR_le_of_rows (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)


end Astra2.BenzenoidFive
end

section
namespace Astra2.BenzenoidFive

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]



def zeroVec : Exp5 := (0,0,0,0,0)

noncomputable def gap (φ : Fin 5 → ℝ) (v : Exp5) : ℝ :=
  1 - Real.cos (dotVec v φ)

lemma gap_nonneg (φ : Fin 5 → ℝ) (v : Exp5) : 0 ≤ gap φ v :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma gap_zero (φ : Fin 5 → ℝ) : gap φ zeroVec = 0 := by
  simp [gap,zeroVec,dotVec_zero]

lemma gap_neg (φ : Fin 5 → ℝ) (v : Exp5) : gap φ (negVec v) = gap φ v := by
  simp [gap,dotVec_neg,Real.cos_neg]

lemma gap_add (φ : Fin 5 → ℝ) (a b : Exp5) :
    gap φ (addVec a b) ≤ 2*gap φ a + 2*gap φ b := by
  simpa [gap,dotVec_add] using one_sub_cos_add_le_narrow (dotVec a φ) (dotVec b φ)

noncomputable def evalGap (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c,v)::tl => (c:ℝ)*gap φ v + evalGap φ tl

lemma evalGap_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalGap φ (insertLP c v p) = (c:ℝ)*gap φ v + evalGap φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c=0
    · simp [hc,evalGap]
    · simp [hc,evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c',v'⟩
    unfold insertLP
    by_cases hv : v=v'
    · subst hv
      by_cases hs : c+c'=0
      · simp [hs,evalGap]
        have H : (c:ℝ)+(c':ℝ)=0 := by exact_mod_cast hs
        linear_combination -H * gap φ v
      · simp [hs,evalGap];push_cast;ring
    · by_cases hlt : ltVec v v'=true
      · by_cases hc : c=0
        · simp [hv,hlt,hc,evalGap]
        · simp [hv,hlt,hc,evalGap]
      · simp [hv,hlt,evalGap,ih];ring

def gapCanon (v : Exp5) : Exp5 :=
  if ltVec v zeroVec then negVec v else v

lemma gapCanon_eq (φ : Fin 5 → ℝ) (v : Exp5) :
    gap φ (gapCanon v)=gap φ v := by
  unfold gapCanon
  split_ifs
  · exact gap_neg _ _
  · rfl

def normGapLP : LPoly → LPoly
  | [] => []
  | (c,v)::tl =>
    if v=zeroVec then normGapLP tl else insertLP c (gapCanon v) (normGapLP tl)

lemma evalGap_norm (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ (normGapLP p)=evalGap φ p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    by_cases hv : v=zeroVec
    · simp [normGapLP,hv,evalGap,gap_zero,ih]
    · simp [normGapLP,hv,evalGap_insertLP,gapCanon_eq,evalGap,ih]

lemma evalGap_eq (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ p=evalLPR (fun _ => 0) p-evalLPR φ p := by
  induction p with
  | nil => simp [evalGap,evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp [evalGap,evalLPR,gap,dotVec,ih]
    ring

abbrev CompList := List (ℕ × Exp5 × Exp5)
abbrev Residual := List (ℕ × Exp5)
abbrev CertRow := CompList × Residual

def compLP : CompList → Residual → LPoly
  | [], R => R.map fun (c,v) => ((c:ℤ),v)
  | (c,a,b)::cs, R =>
    (2*(c:ℤ),a)::(2*(c:ℤ),b)::(-(c:ℤ),addVec a b)::compLP cs R

lemma evalGap_residual (φ : Fin 5 → ℝ) (R : Residual) :
    0 ≤ evalGap φ (R.map fun (c,v) => ((c:ℤ),v)) := by
  induction R with
  | nil => simp [evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp only [List.map_cons,evalGap,Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _ _)) ih

lemma compLP_nonneg (φ : Fin 5 → ℝ) (C : CompList) (R : Residual) :
    0 ≤ evalGap φ (compLP C R) := by
  induction C with
  | nil => exact evalGap_residual φ R
  | cons hd tl ih =>
    rcases hd with ⟨c,a,b⟩
    simp only [compLP,evalGap,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast]
    have H := mul_le_mul_of_nonneg_left (gap_add φ a b) (Nat.cast_nonneg c : (0:ℝ)≤c)
    nlinarith [ih]

lemma evalLPR_le_cert (φ : Fin 5 → ℝ) (p : LPoly) (C : CertRow)
    (h : normGapLP p=normGapLP (compLP C.1 C.2)) :
    evalLPR φ p ≤ evalLPR (fun _=>0) p := by
  have H := congrArg (evalGap φ) h
  rw [evalGap_norm,evalGap_norm] at H
  have G := compLP_nonneg φ C.1 C.2
  rw [← H,evalGap_eq] at G
  linarith

def normUP (p : UPoly) : List LPoly := p.map fun r => normGapLP r.2

def normCert (C : List CertRow) : List LPoly :=
  C.map fun r => normGapLP (compLP r.1 r.2)

lemma evalUPR_le_cert (φ : Fin 5 → ℝ) (p : UPoly) (C : List CertRow) (x : ℝ) (hx : 0≤x)
    (h : normUP p=normCert C) :
    evalUPR φ p x ≤ evalUPR (fun _=>0) p x := by
  induction p generalizing C with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    cases C with
    | nil => simp [normUP,normCert] at h
    | cons cd ct =>
      have H : normGapLP hd.2::normUP tl = normGapLP (compLP cd.1 cd.2)::normCert ct := h
      obtain ⟨hp, ht⟩ := List.cons.inj H
      simp only [evalUPR]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalLPR_le_cert φ hd.2 cd hp) (pow_nonneg hx _))
        (ih ct ht)

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable def phaseEntry (φ : Fin 5 → ℝ) (v : Exp5) : ℂ :=
  Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma phaseEntry_mul_star (φ : Fin 5 → ℝ) (v w : Exp5) :
    phaseEntry φ v * star (phaseEntry φ w) = phaseEntry φ (addVec v (negVec w)) := by
  simp only [phaseEntry,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp [dotVec_add,dotVec_neg]
  ring

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

noncomputable def codedB {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => if adj i j=true then phaseEntry φ (vec i j) else 0

lemma BBH_sum {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k =
      ∑ j ∈ common adj i k, phaseEntry φ (addVec (vec i j) (negVec (vec k j))) := by
  classical
  rw [Matrix.mul_apply,common,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [codedB,Matrix.conjTranspose_apply]
  by_cases hi : adj i j=true <;> by_cases hk : adj k j=true <;> simp [hi,hk]
  exact phaseEntry_mul_star φ (vec i j) (vec k j)

lemma BBH_eq {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (M : Fin m → Fin m → Entry)
    (hd : ∀ i, M i i=Entry.diag ((common adj i i).card : ℤ))
    (hoff : ∀ i k, i≠k →
      (common adj i k=∅ ∧ M i k=Entry.zero) ∨
      ∃ j : Fin n, common adj i k={j} ∧ M i k=Entry.off (addVec (vec i j) (negVec (vec k j))))
    (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k = evalEntryOff φ (M i k) := by
  rw [BBH_sum]
  by_cases h : i=k
  · subst k
    rw [hd]
    simp only [evalEntryOff]
    have E (j : Fin n) : phaseEntry φ (addVec (vec i j) (negVec (vec i j)))=1 := by
      simp only [phaseEntry,dotVec_add,dotVec_neg,add_neg_cancel,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    simp only [E,Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · rcases hoff i k h with ⟨he,hM⟩|⟨j,hj,hM⟩
    · simp [he,hM,evalEntryOff]
    · simp [hj,hM,evalEntryOff,phaseEntry]

end Astra2.BenzenoidFive
end

section
namespace Astra2.BenzenoidOneInterior

open Astra2.BenzenoidFive

noncomputable def rgap (φ : ℝ) : ℝ := 1 - Real.cos φ

lemma rgap_nonneg (φ : ℝ) : 0 ≤ rgap φ := by
  exact sub_nonneg.mpr (Real.cos_le_one _)

lemma rgap_add (a b : ℝ) : rgap (a + b) ≤ 2 * rgap a + 2 * rgap b := by
  simpa [rgap] using one_sub_cos_add_le_narrow a b

noncomputable def coreDet
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) : ℝ :=
  d₁ * d₂ * d₃ -
    d₃ * (x^2 + b₁^2 - 2*x*b₁*Real.cos φ₁) -
    d₁ * (x^2 + b₂^2 - 2*x*b₂*Real.cos φ₂) -
    d₂ * (x^2 + b₃^2 - 2*x*b₃*Real.cos φ₃) +
  2 * (x^3 - x^2 * (b₁*Real.cos φ₁ + b₂*Real.cos φ₂ + b₃*Real.cos φ₃) +
    x * (b₁*b₂*Real.cos (φ₁+φ₂) + b₂*b₃*Real.cos (φ₂+φ₃) +
         b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)))

/-- Actual expanded three-sector determinant difference, with quantitative
    strict residuals of the inner one-vertex compensation. -/
lemma core_align_quantitative
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
      x*b₃*(d₂-x)*rgap φ₃) ≤
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 -
      coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  have hB : 0 ≤ b₁*b₂*b₃ := by positivity
  have h1 : 0 ≤ x*b₁*(d₃-x) - 2*b₁*b₂*b₃ - x*b₁ := by
    calc
      0 ≤ x*(d₃-x)*b₁ - (x+2*b₂*b₃)*b₁ :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcomp hb₁)
      _ = _ := by ring
  have h23 : 0 ≤ x*b₂*b₃ - 2*b₁*b₂*b₃ := by
    calc
      0 ≤ x*(b₂*b₃) - (2*b₁)*(b₂*b₃) :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hhalf (mul_nonneg hb₂ hb₃))
      _ = _ := by ring
  have ha := mul_nonneg h1 (rgap_nonneg φ₁)
  have hc := mul_nonneg h23 (rgap_nonneg (φ₂+φ₃))
  have hd := mul_nonneg (mul_nonneg (mul_nonneg hx hb₁) hb₂) (rgap_nonneg (φ₁+φ₂))
  have he := mul_nonneg (mul_nonneg (mul_nonneg hx hb₃) hb₁) (rgap_nonneg (φ₃+φ₁))
  have hf := mul_nonneg hB (sub_nonneg.mpr (rgap_add φ₁ (φ₂+φ₃)))
  let R := (x*b₁*(d₃-x)-2*b₁*b₂*b₃-x*b₁)*rgap φ₁ +
      (x*b₂*b₃-2*b₁*b₂*b₃)*rgap (φ₂+φ₃) +
      (x*b₁*b₂)*rgap (φ₁+φ₂) + (x*b₃*b₁)*rgap (φ₃+φ₁) +
      (b₁*b₂*b₃)*(2*rgap φ₁+2*rgap (φ₂+φ₃)-rgap (φ₁+(φ₂+φ₃)))
  have hR : 0 ≤ R := add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hc) hd) he) hf
  calc
    _ ≤ 2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
        x*b₃*(d₂-x)*rgap φ₃) + 2*R :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hR)
    _ = _ := by
      unfold R coreDet rgap
      simp only [add_zero, Real.cos_zero]
      ring

/-- Actual real three-terminal Schur determinant after effective alignment. -/
lemma core_glue_det
    (x da db dc p q u v b : ℝ) :
    Matrix.det (!![da+u,x-b,p; x-b,db+v,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ) =
     Matrix.det (!![da,x,p; x,db,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ)
       + (db*dc-q^2)*u + (da*dc-p^2)*v + dc*(u*v-b^2) + 2*(x*dc-p*q)*b := by
  simp [Matrix.det_fin_three]
  ring

lemma core_glue_nonnegative_coefficient
    (x dc p q : ℝ) (hx : 0 ≤ x) (hd : x ≤ dc)
    (hp : 0 ≤ p) (hpp : p ≤ x) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ x*dc-p*q := by
  have h₁ := mul_le_mul_of_nonneg_right hpp hq
  have h₂ := mul_le_mul_of_nonneg_left hqq hx
  have h₃ := mul_le_mul_of_nonneg_left hd hx
  linarith


end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidTwoAdjacent

open Astra2.BenzenoidOneInterior

lemma rgap_neg (φ : ℝ) : rgap (-φ)=rgap φ := by simp [rgap]

lemma weighted_square_le (k l A B : ℝ) (hk : 1<k) (hl : (k-1)*(l-1)=1) :
    (A+B)^2≤k*A^2+l*B^2 := by
  have hh : 0≤(k-1)*(k*A^2+l*B^2-(A+B)^2) := by
    calc
      _ = ((k-1)*A-B)^2 + ((k-1)*(l-1)-1)*B^2 := by ring
      _ ≥ 0 := by rw [hl,sub_self,zero_mul,add_zero]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))

lemma rgap_weighted_add (k l u v : ℝ) (hk : 1<k) (hl : 1<l)
    (hrel : (k-1)*(l-1)=1) :
    rgap (u+v)≤k*rgap u+l*rgap v := by
  have h (x : ℝ) : rgap x=2*Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul (x/2)
    have hs := Real.sin_sq_add_cos_sq (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    unfold rgap
    linarith
  rw [h,h,h,show (u+v)/2=u/2+v/2 by ring,Real.sin_add]
  have hw := weighted_square_le k l
      (Real.sin (u/2)*Real.cos (v/2)) (Real.cos (u/2)*Real.sin (v/2)) hk hrel
  have h₁ : (Real.sin (u/2)*Real.cos (v/2))^2≤Real.sin (u/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (v/2)) (sq_nonneg (Real.sin (u/2)))
  have h₂ : (Real.cos (u/2)*Real.sin (v/2))^2≤Real.sin (v/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (u/2)) (sq_nonneg (Real.sin (v/2)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0≤l)
  linarith

noncomputable def centerA (x : ℝ) : ℝ := x/(1+x)
noncomputable def weightK (x : ℝ) : ℝ := max 2 (1+4/(1+x))
noncomputable def weightL (x : ℝ) : ℝ := weightK x/(weightK x-1)

lemma pair_budget_corner (x a l b e : ℝ) (hx : 0<x) (ha : 0≤a) (hl : 0≤l)
    (hl2 : l≤2) (hcorner : l*a*x≤a*x+x^2/4)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2) :
    l*a*(b+e)≤a*x+b*e := by
  let G (u v : ℝ) := a*x-l*a*(u+v)+u*v
  have g00 : 0≤G 0 0 := by unfold G; simp; positivity
  have g10 : 0≤G (x/2) 0 := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g01 : 0≤G 0 (x/2) := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g11 : 0≤G (x/2) (x/2) := by unfold G; nlinarith only [hcorner]
  have hform : (x/2)^2*G b e =
      (x/2-b)*(x/2-e)*G 0 0 + b*(x/2-e)*G (x/2) 0 +
      (x/2-b)*e*G 0 (x/2) + b*e*G (x/2) (x/2) := by unfold G; ring
  have hh : 0≤(x/2)^2*G b e := by
    rw [hform]
    have h₁ := sub_nonneg.mpr hbb
    have h₂ := sub_nonneg.mpr hee
    positivity
  have hg := nonneg_of_mul_nonneg_right hh (by positivity : 0<(x/2)^2)
  unfold G at hg
  linarith

theorem weight_properties (x : ℝ) (hx : 0<x) :
    1<weightK x ∧ 1<weightL x ∧ weightL x≤2 ∧
    (weightK x-1)*(weightL x-1)=1 ∧ centerA x*weightK x≤2 ∧
    weightL x*centerA x*x≤centerA x*x+x^2/4 := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  have hden : 0<1+x := by linarith
  have hk2 : 2≤k := le_max_left _ _
  have hk : 1<k := by linarith
  have hkm : 0<k-1 := by linarith
  have hrel : (k-1)*(l-1)=1 := by
    change (k-1)*(k/(k-1)-1)=1
    field_simp [ne_of_gt hkm] <;> ring
  have hl : 1<l := by
    unfold l weightL
    exact (lt_div_iff₀ hkm).mpr (by linarith)
  have hl2 : l≤2 := by
    unfold l weightL
    exact (div_le_iff₀ hkm).mpr (by linarith)
  have ha0 : 0≤a := div_nonneg hx.le hden.le
  have ha1 : a≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hak : a*k≤2 := by
    by_cases h : 1+4/(1+x)≤2
    · have h' : k=2 := max_eq_left h
      rw [h']; linarith
    · have h' : k=1+4/(1+x) := max_eq_right (le_of_not_ge h)
      rw [h']; unfold a centerA
      -- Clear the positive denominator after combining fractions.
      field_simp [ne_of_gt hden]
      nlinarith only [sq_nonneg (x-1/2)]
  have hc : l*a*x≤a*x+x^2/4 := by
    by_cases h : 3≤x
    · have hk' : k=2 := by
        unfold k weightK
        apply max_eq_left
        have hh : 4/(1+x)≤1 := (div_le_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=2 := by unfold l weightL; rw [show weightK x=2 from hk']; norm_num
      rw [hl']
      have hax : a≤x/4 := by
        unfold a centerA
        apply (div_le_iff₀ hden).mpr
        have hp := mul_nonneg hx.le (sub_nonneg.mpr h)
        nlinarith only [hp]
      have hmul := mul_le_mul_of_nonneg_right hax hx.le
      linarith
    · have hk' : k=1+4/(1+x) := by
        unfold k weightK
        apply max_eq_right
        have hh : 1≤4/(1+x) := (le_div_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=(5+x)/4 := by
        unfold l weightL
        rw [show weightK x=1+4/(1+x) from hk']
        field_simp [ne_of_gt hden]
        ring
      rw [hl']
      unfold a centerA
      field_simp [ne_of_gt hden]
      ring_nf
      linarith
  exact ⟨hk,hl,hl2,hrel,hak,hc⟩

/-- Entire compensation budget with exactly the two negative Fourier pairs.
The balanced rerouting produces the same single-angle coefficients on both
terminal pairs, independent of how much phase difference is reallocated. -/
theorem adjacent_negative_budget (x b e f g φ ψ η ξ : ℝ)
    (hx : 0<x) (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hf : 0≤f) (hg : 0≤g) :
    centerA x*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ + 2*e*f*g*rgap ψ +
      centerA x*x*f*g*rgap (η-ξ) + b*e*f*g*rgap (φ-ψ-η+ξ) := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  let δ := η-ξ
  let ε := φ-ψ-δ
  obtain ⟨hk,hl,hl2,hrel,hak,hcorner⟩ := weight_properties x hx
  have ha : 0≤a := div_nonneg hx.le (by linarith)
  have hl0 : 0<l := by linarith
  have hcapacity := pair_budget_corner x a l b e hx ha hl0.le hl2 hcorner hb hbb he hee
  let h := max 0 (b+e-x/l)
  have hh0 : 0≤h := le_max_left _ _
  have hxl : x/2≤x/l := by
    apply (le_div_iff₀ hl0).mpr
    have hh := mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤x/2)
    linarith
  have hhb : h≤b := max_le hb (by linarith)
  have hhe : h≤e := max_le he (by linarith)
  have hδ : l*(b+e-h)≤x := by
    have hh : b+e-h≤x/l := by have := le_max_right 0 (b+e-x/l); linarith
    have h' := (le_div_iff₀ hl0).mp hh
    simpa [mul_comm] using h'
  have hε : l*a*h≤b*e := by
    by_cases hz : b+e-x/l≤0
    · have hz' : h=0 := max_eq_left hz
      rw [hz',mul_zero]; positivity
    · have hz' : h=b+e-x/l := max_eq_right (le_of_not_ge hz)
      rw [hz']
      have hh : l*a*(b+e-x/l)=l*a*(b+e)-a*x := by
        field_simp [ne_of_gt hl0]
      rw [hh]
      linarith only [hcapacity]
  have haδ : rgap (φ-η+ξ)≤k*rgap φ+l*rgap δ := by
    rw [show φ-η+ξ=φ+(-δ) by unfold δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-δ) hk hl hrel
  have heδ : rgap (ψ+η-ξ)≤k*rgap ψ+l*rgap δ := by
    rw [show ψ+η-ξ=ψ+δ by unfold δ; ring]
    exact rgap_weighted_add k l ψ δ hk hl hrel
  have haε : rgap (φ-η+ξ)≤k*rgap ψ+l*rgap ε := by
    rw [show φ-η+ξ=ψ+ε by unfold ε δ; ring]
    exact rgap_weighted_add k l ψ ε hk hl hrel
  have heε : rgap (ψ+η-ξ)≤k*rgap φ+l*rgap ε := by
    rw [show ψ+η-ξ=φ+(-ε) by unfold ε δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-ε) hk hl hrel
  have ha₁ := mul_le_mul_of_nonneg_left haδ (show 0≤b-h/2 by linarith)
  have he₁ := mul_le_mul_of_nonneg_left heδ (show 0≤e-h/2 by linarith)
  have ha₂ := mul_le_mul_of_nonneg_left haε (show 0≤h/2 by linarith)
  have he₂ := mul_le_mul_of_nonneg_left heε (show 0≤h/2 by linarith)
  have hcombined : b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ) ≤
      k*(b*rgap φ+e*rgap ψ)+l*(b+e-h)*rgap δ+l*h*rgap ε := by
    linarith only [ha₁,he₁,ha₂,he₂]
  have hh := mul_le_mul_of_nonneg_left hcombined (mul_nonneg (mul_nonneg ha hf) hg)
  have hpφ := rgap_nonneg φ
  have hpψ := rgap_nonneg ψ
  have hpδ := rgap_nonneg δ
  have hpε := rgap_nonneg ε
  have hφ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤b*f*g*rgap φ)
  have hψ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤e*f*g*rgap ψ)
  have hδ' := mul_le_mul_of_nonneg_right hδ (by positivity : 0≤a*f*g*rgap δ)
  have hε' := mul_le_mul_of_nonneg_right hε (by positivity : 0≤f*g*rgap ε)
  change a*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ+2*e*f*g*rgap ψ+a*x*f*g*rgap (η-ξ)+b*e*f*g*rgap (φ-ψ-η+ξ)
  rw [show η-ξ=δ from rfl,show φ-ψ-η+ξ=ε by unfold ε δ; ring]
  linarith only [hh,hφ,hψ,hδ',hε']


end Astra2.BenzenoidTwoAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Weighted angular triangle bound; the exact coefficient is the sum
of positive weights divided by the particular weight. -/
lemma star_gap_two (a b u v : ℝ) (ha : 0<a) (hb : 0<b) :
    rgap (u+v)≤((a+b)/a)*rgap u+((a+b)/b)*rgap v := by
  apply rgap_weighted_add
  · exact (lt_div_iff₀ ha).mpr (by linarith)
  · exact (lt_div_iff₀ hb).mpr (by linarith)
  · field_simp [ha.ne', hb.ne'] <;> ring

/-- Genuine signed three-angle compensation uses the same weighted
Cauchy inequality, not an unweighted replacement. -/
lemma star_gap_three (a b c u v w : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    rgap (u+v+w)≤((a+b+c)/a)*rgap u+((a+b+c)/b)*rgap v+((a+b+c)/c)*rgap w := by
  have H := star_gap_two (a+b) c (u+v) w (by positivity) hc
  have G := star_gap_two a b u v ha hb
  have hp : 0≤(a+b+c)/(a+b) := by positivity
  calc
    _ ≤ _ := H
    _ ≤ ((a+b+c)/(a+b))*(((a+b)/a)*rgap u+((a+b)/b)*rgap v)+((a+b+c)/c)*rgap w :=
      add_le_add (mul_le_mul_of_nonneg_left G hp) le_rfl
    _ = _ := by
      have hab : a+b ≠ 0 := by positivity
      field_simp [ha.ne',hb.ne',hc.ne',hab] <;> ring

/-- Scale a donor with an exact real capacity and nonnegative gap. -/
lemma star_scaled_charge (n p c w z : ℝ) (hn : 0≤n) (hp : 0≤p) (hc : 0≤c)
    (hw : 0≤w) (h : n≤c*p) :
    w*n*rgap z ≤ (w*c)*p*rgap z := by
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) (rgap_nonneg z)
  simpa [mul_assoc] using g

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
open scoped BigOperators

noncomputable def expAngle {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ) : ℝ :=
  ∑ i,(q i:ℝ)*θ i

lemma expAngle_add {n : ℕ} (θ : Fin n→ℝ) (q r : Fin n→ℤ) :
    expAngle θ (fun i=>q i+r i)=expAngle θ q+expAngle θ r := by
  simp [expAngle,Int.cast_add,add_mul,Finset.sum_add_distrib]

lemma expAngle_neg {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ) :
    expAngle θ (fun i=> -q i)= -expAngle θ q := by
  simp [expAngle,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

lemma expAngle_scale_sign {n : ℕ} (θ : Fin n→ℝ) (q : Fin n→ℤ)
    (s : ℤ) (hs : s=1 ∨ s= -1) :
    rgap (expAngle θ (fun i=>s*q i))=rgap (expAngle θ q) := by
  rcases hs with rfl|rfl
  · simp
  · simp [expAngle_neg,rgap]

theorem expAngle_gap_two {n : ℕ} (θ : Fin n→ℝ) (q p r : Fin n→ℤ)
    (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (h : ∀ i,q i=s*p i+t*r i) :
    rgap (expAngle θ q)≤2*rgap (expAngle θ p)+2*rgap (expAngle θ r) := by
  have he : q=(fun i=>s*p i+t*r i) := funext h
  rw [he,expAngle_add]
  have H := star_gap_two 1 1 (expAngle θ (fun i=>s*p i)) (expAngle θ (fun i=>t*r i)) (by norm_num) (by norm_num)
  rw [expAngle_scale_sign θ p s hs,expAngle_scale_sign θ r t ht] at H
  norm_num at H
  exact H

theorem expAngle_gap_three {n : ℕ} (θ : Fin n→ℝ) (q p r u : Fin n→ℤ)
    (s t w : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hw : w=1 ∨ w= -1)
    (h : ∀ i,q i=s*p i+t*r i+w*u i) :
    rgap (expAngle θ q)≤3*rgap (expAngle θ p)+3*rgap (expAngle θ r)+3*rgap (expAngle θ u) := by
  have he : q=(fun i=>s*p i+t*r i+w*u i) := funext h
  rw [he,expAngle_add,expAngle_add]
  have H := star_gap_three 1 1 1 (expAngle θ (fun i=>s*p i)) (expAngle θ (fun i=>t*r i)) (expAngle θ (fun i=>w*u i)) (by norm_num) (by norm_num) (by norm_num)
  rw [expAngle_scale_sign θ p s hs,expAngle_scale_sign θ r t ht,expAngle_scale_sign θ u w hw] at H
  norm_num at H
  exact H

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Precisely the normalized physical scalar cone for the straight
four-center path. T is unbounded, all other diagonal/mass/gap loads
are in [0,1], distinct endpoint moduli have the half bound, and the
four actual two-port contractions lower-bound both diagonal loads. -/
structure StraightScalarData where
  v : Fin 17 → ℝ
  nonneg : ∀ i,0≤v i
  unitBound : ∀ i, i≠0 → v i≤1
  hs0 : v 3≤1/2
  hs5 : v 14≤1/2
  h0a : (v 3)^2≤v 1
  h0b : (v 3)^2≤v 2
  h2a : (v 7)^2≤v 5
  h2b : (v 7)^2≤v 6
  h3a : (v 10)^2≤v 8
  h3b : (v 10)^2≤v 9
  h5a : (v 14)^2≤v 12
  h5b : (v 14)^2≤v 13

noncomputable def straightProd (v : Fin 17 → ℝ) : List (Fin 17) → ℝ
  | [] => 1
  | i::l => v i*straightProd v l

lemma straightProd_nonneg (d : StraightScalarData) (l : List (Fin 17)) : 0≤ straightProd d.v l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def straightCap (d : StraightScalarData) (i : Fin 17) : ℝ :=
  if i=3 ∨ i=14 then 1/2 else if i=0 then d.v i else 1

lemma straightCap_bound (d : StraightScalarData) (i : Fin 17) : d.v i≤ straightCap d i := by
  by_cases h : i=3 ∨ i=14
  · rw [straightCap,if_pos h]
    rcases h with rfl|rfl
    · exact d.hs0
    · exact d.hs5
  · rw [straightCap,if_neg h]
    split
    · exact le_rfl
    · exact d.unitBound i ‹i≠0›

lemma straightCap_nonneg (d : StraightScalarData) (i : Fin 17) : 0≤ straightCap d i :=
  (d.nonneg i).trans (straightCap_bound d i)

lemma straightProd_cap (d : StraightScalarData) (l : List (Fin 17)) :
    straightProd d.v l≤ straightProd (straightCap d) l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih =>
    exact mul_le_mul (straightCap_bound d i) ih (straightProd_nonneg d l) (straightCap_nonneg d i)

lemma straightProduct_drop (d : StraightScalarData) (l q e : List (Fin 17)) (c : ℝ)
    (h : straightProd d.v l=straightProd d.v q*straightProd d.v e)
    (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((straightProd_cap d e).trans hc) (straightProd_nonneg d q)

/-- Replacing one actual diagonal with the square of its physical
cross modulus preserves a lower bound on the donor monomial. -/
lemma straightProduct_lower_replace (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : straightProd d.v l=d.v a*straightProd d.v c)
    (hk : straightProd d.v k=(d.v m)^2*straightProd d.v c) :
    straightProd d.v k≤ straightProd d.v l := by
  rw [hl,hk]
  exact mul_le_mul_of_nonneg_right h (straightProd_nonneg d c)

/-- Exact weighted AM-GM scalar capacity used by the straight-path
angular certificate; the two donors carry the same physical angle.
It permits different T degrees and the true cross-contraction factors. -/
theorem straightAMGM_capacity (n p q r w : ℝ) (hn : 0≤n) (hp : 0≤p) (hq : 0≤q)
    (hr : 0≤r) (hw : 0<w) (h : n^2≤r*p*q) :
    n≤(w/2)*p+(r/(2*w))*q := by
  let A := (w/2)*p
  let B := (r/(2*w))*q
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  have hAB : 4*A*B=r*p*q := by
    unfold A B
    field_simp [hw.ne'] <;> ring
  have hsq : n^2≤(A+B)^2 := by
    nlinarith only [h,hAB,sq_nonneg (A-B)]
  by_contra hn'
  have hlt : A+B<n := lt_of_not_ge hn'
  have hpos := mul_pos (sub_pos.mpr hlt) (show 0<n+(A+B) by linarith)
  nlinarith only [hsq,hpos]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Exact normalized variables: X,a0,b0,a1,b1,a2,b2,s0,s1,s2,m0,m1,m2,p0,p1,p2.
p_i are nonnegative PSD gaps. Algebraic relation to a_i b_i-s_i² is
not required for this angular certificate; it is used separately. -/
structure StarScalarData where
  v : Fin 16 → ℝ
  nonneg : ∀ i, 0≤v i
  hs0 : v 7 ≤ 1/2
  hs1 : v 8 ≤ 1/2
  hs2 : v 9 ≤ 1/2
  hm0 : v 10 ≤ 1
  hm1 : v 11 ≤ 1
  hm2 : v 12 ≤ 1

noncomputable def starProd (v : Fin 16 → ℝ) : List (Fin 16) → ℝ
  | [] => 1
  | i::l => v i * starProd v l

lemma starProd_nonneg (d : StarScalarData) (l : List (Fin 16)) : 0≤ starProd d.v l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def starCap (d : StarScalarData) (i : Fin 16) : ℝ :=
  if 7 ≤ i.val ∧ i.val < 10 then 1/2 else if 10 ≤ i.val ∧ i.val < 13 then 1 else d.v i

lemma starCap_bound (d : StarScalarData) (i : Fin 16) : d.v i ≤ starCap d i := by
  fin_cases i <;> norm_num [starCap]
  all_goals first | exact d.hs0 | exact d.hs1 | exact d.hs2 | exact d.hm0 | exact d.hm1 | exact d.hm2

lemma starCap_nonneg (d : StarScalarData) (i : Fin 16) : 0≤ starCap d i :=
  (d.nonneg i).trans (starCap_bound d i)

lemma starProd_cap (d : StarScalarData) (l : List (Fin 16)) :
    starProd d.v l ≤ starProd (starCap d) l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih =>
    exact mul_le_mul (starCap_bound d i) ih (starProd_nonneg d l) (starCap_nonneg d i)

noncomputable def starAngle (θ : Fin 6 → ℝ) : List (Fin 6 × ℤ) → ℝ
  | [] => 0
  | (i,j)::l => (j:ℝ)*θ i + starAngle θ l

noncomputable def starTerm (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : ℝ :=
  starProd d.v l * rgap (starAngle θ q)

lemma starTerm_nonneg (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : 0≤ starTerm d θ l q :=
  mul_nonneg (starProd_nonneg d l) (rgap_nonneg _)

lemma starProduct_drop (d : StarScalarData) (l q e : List (Fin 16)) (c : ℝ)
    (h : starProd d.v l = starProd d.v q * starProd d.v e)
    (hc : starProd (starCap d) e ≤ c) :
    starProd d.v l ≤ c*starProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((starProd_cap d e).trans hc) (starProd_nonneg d q)

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

lemma straightProd_append (v : Fin 17 → ℝ) (l r : List (Fin 17)) :
    straightProd v (l++r)=straightProd v l*straightProd v r := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => simp [straightProd,ih,mul_assoc]

lemma straightProd_perm (v : Fin 17 → ℝ) {l r : List (Fin 17)} (h : l.Perm r) :
    straightProd v l=straightProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [straightProd,ih]
  | swap i j l => simp [straightProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

lemma straightProd_lower_perms (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : l.Perm (a::c)) (hk : k.Perm (m::m::c)) :
    straightProd d.v k≤ straightProd d.v l := by
  apply straightProduct_lower_replace d l k c a m h
  · simpa [straightProd] using straightProd_perm d.v hl
  · calc
      _ = straightProd d.v (m::m::c) := straightProd_perm d.v hk
      _ = _ := by simp [straightProd] <;> ring

lemma straightProd_drop_perm (d : StraightScalarData) (l q e : List (Fin 17))
    (c : ℝ) (h : l.Perm (q++e)) (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  exact straightProduct_drop d l q e c
    ((straightProd_perm _ h).trans (straightProd_append _ _ _)) hc

lemma straightProd_pair_perm (v : Fin 17 → ℝ) (p q r : List (Fin 17))
    (h : (p++q).Perm r) :
    straightProd v p*straightProd v q=straightProd v r := by
  rw [←straightProd_append,straightProd_perm _ h]

noncomputable def straightTerm (d : StraightScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 17)) (q : List (Fin 6 × ℤ)) : ℝ :=
  straightProd d.v l*rgap (starAngle θ q)

lemma straightTerm_nonneg (d : StraightScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 17)) (q : List (Fin 6 × ℤ)) : 0≤ straightTerm d θ l q :=
  mul_nonneg (straightProd_nonneg d l) (rgap_nonneg _)

lemma straight_scaled_AMGM_charge (n p q r u w z : ℝ)
    (hn : 0≤n) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (hu : 0<u) (hw : 0≤w)
    (h : n^2≤r*p*q) :
    w*n*rgap z≤(w*(u/2))*p*rgap z+(w*(r/(2*u)))*q*rgap z := by
  calc
    _ ≤ w*((u/2)*p+(r/(2*u))*q)*rgap z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (straightAMGM_capacity n p q r u hn hp hq hr hu h) hw)
        (rgap_nonneg z)
    _ = _ := by ring
end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent
open scoped BigOperators

structure ExpTerm (n m : ℕ) where
  power : Fin n→ℕ
  phase : Fin m→ℤ

noncomputable def expTermValue {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (p : ExpTerm n m) : ℝ := expMono v p.power*rgap (expAngle θ p.phase)

lemma expTermValue_nonneg {n m : ℕ} (v : Fin n→ℝ) (θ : Fin m→ℝ)
    (hn : ∀ i,0≤v i) (p : ExpTerm n m) : 0≤expTermValue v θ p :=
  mul_nonneg (expMono_nonneg v _ hn) (rgap_nonneg _)

lemma expMono_double {n : ℕ} (v : Fin n→ℝ) (k : Fin n→ℕ) :
    expMono v (fun i=>2*k i)=(expMono v k)^2 := by
  have he : (fun i=>2*k i)=(fun i=>k i+k i) := by
    funext i; omega
  rw [he,expMono_add,pow_two]

/-- The rational limits apply to all bounded coordinates; one explicitly
unbounded coordinate (the physical imaginary spectral parameter) can
never have an unpaid residual exponent. -/
structure ExpCone (n : ℕ) where
  v : Fin n→ℝ
  lower : List (Fin n×Fin n)
  cap : Fin n→ℚ
  unbounded : Fin n
  nonnegative : ∀ i,0≤v i
  lower_valid : ∀ p∈lower,(v p.2)^2≤v p.1
  cap_valid : ∀ i,i≠unbounded→v i≤(cap i:ℝ)

def expRatioValid {n : ℕ} (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n)
    (k l : Fin n→ℕ) (r : ℚ) : Prop :=
  (∀ i,expLowerAll k R l i≤k i) ∧ k u=expLowerAll k R l u ∧
  (∏ i,c i^(k i-expLowerAll k R l i))≤r

instance {n : ℕ} (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n)
    (k l : Fin n→ℕ) (r : ℚ) : Decidable (expRatioValid R c u k l r) := by
  unfold expRatioValid
  infer_instance

lemma expRatioValid_bound {n : ℕ} (d : ExpCone n) (k l : Fin n→ℕ) (r : ℚ)
    (h : expRatioValid d.lower d.cap d.unbounded k l r) :
    expMono d.v k≤(r:ℝ)*expMono d.v l := by
  rcases h with ⟨hd,hu,hc⟩
  apply (expRatio_bound d.v k l d.lower d.cap d.nonnegative d.lower_valid hd ?_).trans
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (expMono_nonneg d.v _ d.nonnegative)
  · intro i hi
    apply d.cap_valid i
    intro he; subst i
    exact hi (by rw [hu,Nat.sub_self])

lemma expDirectPayment {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (k : Fin n→ℕ) (p : ExpTerm n m) (r w : ℚ)
    (hw : 0≤w) (h : expRatioValid d.lower d.cap d.unbounded k p.power r) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ p.phase)≤
      ((w*r:ℚ):ℝ)*expTermValue d.v θ p := by
  have H := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (expRatioValid_bound d k p.power r h) (show (0:ℝ)≤(w:ℝ) by exact_mod_cast hw))
    (rgap_nonneg (expAngle θ p.phase))
  push_cast
  unfold expTermValue
  calc
    _ ≤ _ := H
    _ = _ := by ring

lemma expAMGMPayment {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (k : Fin n→ℕ) (p q : ExpTerm n m) (r u w : ℚ)
    (hr : 0≤r) (hu : 0<u) (hw : 0≤w)
    (h : expRatioValid d.lower d.cap d.unbounded (fun i=>2*k i) (fun i=>p.power i+q.power i) r)
    (hphase : q.phase=p.phase) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ p.phase)≤
      ((w*(u/2):ℚ):ℝ)*expTermValue d.v θ p+
      ((w*(r/(2*u)):ℚ):ℝ)*expTermValue d.v θ q := by
  have H := expRatioValid_bound d (fun i=>2*k i) (fun i=>p.power i+q.power i) r h
  rw [expMono_double,expMono_add] at H
  have G := straight_scaled_AMGM_charge (expMono d.v k) (expMono d.v p.power) (expMono d.v q.power)
    (r:ℝ) (u:ℝ) (w:ℝ) (expAngle θ p.phase)
    (expMono_nonneg d.v _ d.nonnegative) (expMono_nonneg d.v _ d.nonnegative)
    (expMono_nonneg d.v _ d.nonnegative) (by exact_mod_cast hr) (by exact_mod_cast hu)
    (by exact_mod_cast hw) (by simpa [mul_assoc] using H)
  unfold expTermValue
  rw [hphase]
  push_cast
  calc
    _ ≤ _ := G
    _ = _ := by ring

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.BenzenoidScalarCertificate
open Astra2.BenzenoidOneInterior Astra2.BenzenoidFourAdjacent

/-- Finite receipts name either one donor or two literal AMGM donors. -/
inductive ExpRep where
  | direct (i : ℕ) (ratio : ℚ)
  | amgm (i j : ℕ) (ratio scale : ℚ)
  deriving DecidableEq

def expRepPhase {n m : ℕ} (p : ℕ→ExpTerm n m) (r : ExpRep) : Fin m→ℤ :=
  match r with
  | .direct i _ => (p i).phase
  | .amgm i _ _ _ => (p i).phase

def expRepValid {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : Fin n→ℕ)
    (r : ExpRep) : Prop :=
  match r with
  | .direct i a => 0≤a ∧ expRatioValid R c u k (p i).power a
  | .amgm i j a b => 0≤a ∧ 0<b ∧ (∀ t,(p j).phase t=(p i).phase t) ∧
    expRatioValid R c u (fun t=>2*k t) (fun t=>(p i).power t+(p j).power t) a

instance {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : Fin n→ℕ)
    (r : ExpRep) : Decidable (expRepValid p R c u k r) := by
  cases r <;> unfold expRepValid <;> infer_instance

abbrev ExpCosts := List (ℕ×ℚ)

def expRepCosts (w : ℚ) (r : ExpRep) : ExpCosts :=
  match r with
  | .direct i a => [(i,w*a)]
  | .amgm i j a b => [(i,w*(b/2)),(j,w*(a/(2*b)))]

noncomputable def expCostsValue (v : ℕ→ℝ) (r : ExpCosts) : ℝ :=
  (r.map (fun p=>(p.2:ℝ)*v p.1)).sum

lemma expCostsValue_nil (v : ℕ→ℝ) : expCostsValue v []=0 := rfl
lemma expCostsValue_cons (v : ℕ→ℝ) (p : ℕ×ℚ) (r : ExpCosts) :
    expCostsValue v (p::r)=(p.2:ℝ)*v p.1+expCostsValue v r := rfl
lemma expCostsValue_append (v : ℕ→ℝ) (p r : ExpCosts) :
    expCostsValue v (p++r)=expCostsValue v p+expCostsValue v r := by
  simp [expCostsValue]

lemma expCostsValue_nonneg (v : ℕ→ℝ) (r : ExpCosts) (hv : ∀ i,0≤v i)
    (hr : ∀ p∈r,0≤p.2) : 0≤expCostsValue v r := by
  induction r with
  | nil => simp [expCostsValue]
  | cons p r ih =>
    rw [expCostsValue_cons]
    exact add_nonneg (mul_nonneg (by exact_mod_cast hr p (by simp)) (hv p.1))
      (ih (fun q hq=>hr q (List.mem_cons_of_mem _ hq)))

theorem expRepValid_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : Fin n→ℕ) (r : ExpRep) (w : ℚ)
    (hw : 0≤w) (h : expRepValid p d.lower d.cap d.unbounded k r) :
    (w:ℝ)*expMono d.v k*rgap (expAngle θ (expRepPhase p r))≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (expRepCosts w r) := by
  cases r with
  | direct i a =>
    rcases h with ⟨ha,h⟩
    simpa [expRepPhase,expRepCosts,expCostsValue] using expDirectPayment d θ k (p i) a w hw h
  | amgm i j a b =>
    rcases h with ⟨ha,hb,hp,h⟩
    simpa [expRepPhase,expRepCosts,expCostsValue] using
      expAMGMPayment d θ k (p i) (p j) a b w ha hb hw h (funext hp)

inductive ExpCharge where
  | two (amount : ℚ) (s t : ℤ) (p q : ExpRep)
  | three (amount : ℚ) (s t u : ℤ) (p q r : ExpRep)
  deriving DecidableEq

def expChargeAmount : ExpCharge→ℚ
  | .two a _ _ _ _=>a
  | .three a _ _ _ _ _ _=>a

def expChargeCosts : ExpCharge→ExpCosts
  | .two a _ _ p q=>expRepCosts (2*a) p++expRepCosts (2*a) q
  | .three a _ _ _ p q r=>expRepCosts (3*a) p++expRepCosts (3*a) q++expRepCosts (3*a) r

def expChargeValid {n m : ℕ} (p : ℕ→ExpTerm n m)
    (R : List (Fin n×Fin n)) (c : Fin n→ℚ) (u : Fin n) (k : ExpTerm n m) :
    ExpCharge→Prop
  | .two a s t x y=>0≤a ∧ (s=1∨s= -1) ∧ (t=1∨t= -1) ∧
     (∀ i,k.phase i=s*expRepPhase p x i+t*expRepPhase p y i) ∧
     expRepValid p R c u k.power x ∧ expRepValid p R c u k.power y
  | .three a s t z x y w=>0≤a ∧ (s=1∨s= -1) ∧ (t=1∨t= -1) ∧ (z=1∨z= -1) ∧
     (∀ i,k.phase i=s*expRepPhase p x i+t*expRepPhase p y i+z*expRepPhase p w i) ∧
     expRepValid p R c u k.power x ∧ expRepValid p R c u k.power y ∧
     expRepValid p R c u k.power w

instance {n m : ℕ} (p : ℕ→ExpTerm n m) (R : List (Fin n×Fin n))
    (c : Fin n→ℚ) (u : Fin n) (k : ExpTerm n m) (a : ExpCharge) :
    Decidable (expChargeValid p R c u k a) := by
  cases a <;> unfold expChargeValid <;> infer_instance

theorem expChargeValid_sound {n m : ℕ} (d : ExpCone n) (θ : Fin m→ℝ)
    (p : ℕ→ExpTerm n m) (k : ExpTerm n m) (a : ExpCharge)
    (h : expChargeValid p d.lower d.cap d.unbounded k a) :
    (expChargeAmount a:ℝ)*expTermValue d.v θ k≤
      expCostsValue (fun i=>expTermValue d.v θ (p i)) (expChargeCosts a) := by
  cases a with
  | two a s t x y =>
    rcases h with ⟨ha,hs,ht,hphase,hx,hy⟩
    have H := expAngle_gap_two θ k.phase (expRepPhase p x) (expRepPhase p y) s t hs ht hphase
    have ha0 : (0:ℝ)≤a := by exact_mod_cast ha
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg ha0 (expMono_nonneg d.v k.power d.nonnegative))
    have Gx := expRepValid_sound d θ p k.power x (2*a) (by positivity) hx
    have Gy := expRepValid_sound d θ p k.power y (2*a) (by positivity) hy
    simp only [expChargeAmount,expChargeCosts,expCostsValue_append]
    change (a:ℝ)*(expMono d.v k.power*rgap (expAngle θ k.phase))≤_
    push_cast at Gx Gy
    nlinarith only [H',Gx,Gy]
  | three a s t z x y w =>
    rcases h with ⟨ha,hs,ht,hz,hphase,hx,hy,hw⟩
    have H := expAngle_gap_three θ k.phase (expRepPhase p x) (expRepPhase p y) (expRepPhase p w) s t z hs ht hz hphase
    have ha0 : (0:ℝ)≤a := by exact_mod_cast ha
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg ha0 (expMono_nonneg d.v k.power d.nonnegative))
    have Gx := expRepValid_sound d θ p k.power x (3*a) (by positivity) hx
    have Gy := expRepValid_sound d θ p k.power y (3*a) (by positivity) hy
    have Gw := expRepValid_sound d θ p k.power w (3*a) (by positivity) hw
    simp only [expChargeAmount,expChargeCosts,expCostsValue_append]
    change (a:ℝ)*(expMono d.v k.power*rgap (expAngle θ k.phase))≤_
    push_cast at Gx Gy Gw
    nlinarith only [H',Gx,Gy,Gw]

end Astra2.BenzenoidScalarCertificate
end

section
namespace Astra2.FourStraightNormalizedPolynomialV1
open Matrix MvPolynomial Astra2.BenzenoidScalarCertificate Astra2.BenzenoidOneInterior
open scoped BigOperators
noncomputable def polyRealPart (P:MvPolynomial (Fin 17) ℂ):MvPolynomial (Fin 17) ℝ :=
  ∑ e∈P.support,monomial e (P.coeff e).re
theorem eval_polyRealPart (v:Fin 17→ℝ)(P:MvPolynomial (Fin 17) ℂ):
    MvPolynomial.eval v (polyRealPart P)=(MvPolynomial.eval (fun i=>(v i:ℂ)) P).re := by
  classical
  rw [polyRealPart,map_sum,MvPolynomial.eval_eq' (fun i=>(v i:ℂ)) P,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [eval_monomial,Finsupp.prod_fintype e (fun i n=>v i^n) (fun _=>pow_zero _)]
  have H : (∏ i,(v i:ℂ)^e i)=((∏ i,v i^e i:ℝ):ℂ) := by
    push_cast
    rfl
  rw [Complex.mul_re,H]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
lemma polyRealPart_add (P Q:MvPolynomial (Fin 17) ℂ):
    polyRealPart (P+Q)=polyRealPart P+polyRealPart Q := by
  apply MvPolynomial.funext
  intro v
  rw [map_add,eval_polyRealPart,eval_polyRealPart,eval_polyRealPart,map_add,Complex.add_re]
lemma polyRealPart_sub (P Q:MvPolynomial (Fin 17) ℂ):
    polyRealPart (P-Q)=polyRealPart P-polyRealPart Q := by
  apply MvPolynomial.funext
  intro v
  rw [map_sub,eval_polyRealPart,eval_polyRealPart,eval_polyRealPart,map_sub,Complex.sub_re]
lemma polyRealPart_mul_X (P:MvPolynomial (Fin 17) ℂ)(i:Fin 17):
    polyRealPart (P*X i)=polyRealPart P*X i := by
  apply MvPolynomial.funext
  intro v
  rw [map_mul,eval_polyRealPart,eval_polyRealPart,map_mul,MvPolynomial.eval_X,
    MvPolynomial.eval_X,Complex.mul_re]
  simp
lemma polyRealPart_mul_Xpow (P:MvPolynomial (Fin 17) ℂ)(i:Fin 17)(n:ℕ):
    polyRealPart (P*(X i)^n)=polyRealPart P*(X i)^n := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,←mul_assoc,polyRealPart_mul_X,ih,mul_assoc,pow_succ]

noncomputable def polyMatrix (θ:Fin 6→ℝ):Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) ℂ):=(let I:=C Complex.I;let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e j (s:ℤ):=C (Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
noncomputable def gap (θ:Fin 6→ℝ):MvPolynomial (Fin 17) ℂ:=(polyMatrix 0).det-(polyMatrix θ).det
noncomputable def realGap (θ:Fin 6→ℝ):MvPolynomial (Fin 17) ℝ := polyRealPart (gap θ)
end Astra2.FourStraightNormalizedPolynomialV1
end

section
namespace Astra2.BenzenoidFormalPhaseLaurent
open Matrix MvPolynomial
open scoped BigOperators
lemma phaseEval_I (θ:Fin 6→ℝ): phaseEval θ (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I := by
  simp [phaseEval_single,phasePair]
lemma phaseEval_unit_phase (θ:Fin 6→ℝ)(j:Fin 6)(s:ℤ):
    phaseEval θ (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I) := by
  simp [phaseEval_single,phasePair_single]
noncomputable def straightFormalMatrix : Matrix (Fin 10) (Fin 10) (MvPolynomial (Fin 17) (PhaseLaurent 6)) :=
  (let I:=C (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I);let u:=1;let x:=I*X (0:Fin 17);let d i:=X (0:Fin 17)^2*X i;let e (j:Fin 6) (s:ℤ):=C (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ));let p i j s:=d i*e j s;let n i j s:= -p i j s;!![u,x,0,x,0,0,0,0,x,0;x,u,0,0,x,0,x,0,0,0;0,0,u,x,0,0,0,x,0,x;x,0,x,u,0,x,0,0,0,0;0,x,0,0,u+d 1+d 4,p 4 1 1,n 3 0 1,0,0,0;0,0,0,x,p 4 1 (-1),u+d 4+d 5,0,I*(n 7 2 1),0,0;0,x,0,0,n 3 0 (-1),0,u+d 2+d 8,0,I*(n 10 3 1),0;0,0,x,0,0,I*(n 7 2 (-1)),0,u+d 6+d 12,0,n 14 5 1;x,0,0,0,0,0,I*(n 10 3 (-1)),0,u+d 9+d 11,p 11 4 1;0,0,x,0,0,0,0,n 14 5 (-1),p 11 4 (-1),u+d 11+d 13])
end Astra2.BenzenoidFormalPhaseLaurent
end

section
namespace Astra2.BenzenoidFormalPhaseLaurent
open Matrix MvPolynomial
open scoped BigOperators
lemma straightFormalMatrix_map_row0 (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ)
    (hI:E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I)
    (hPhase:∀ (j:Fin 6)(s:ℤ), E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I))
    (j:Fin 10):
    (straightFormalMatrix.map (MvPolynomial.map E)) 0 j=
      Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ 0 j := by
  fin_cases j <;> simp [straightFormalMatrix,Astra2.FourStraightNormalizedPolynomialV1.polyMatrix,Matrix.of_apply,hI,hPhase]
lemma straightFormalMatrix_map_row1 (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ)
    (hI:E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I)
    (hPhase:∀ (j:Fin 6)(s:ℤ), E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I))
    (j:Fin 10):
    (straightFormalMatrix.map (MvPolynomial.map E)) 1 j=
      Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ 1 j := by
  fin_cases j <;> simp [straightFormalMatrix,Astra2.FourStraightNormalizedPolynomialV1.polyMatrix,Matrix.of_apply,hI,hPhase]
lemma straightFormalMatrix_map_row2 (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ)
    (hI:E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I)
    (hPhase:∀ (j:Fin 6)(s:ℤ), E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I))
    (j:Fin 10):
    (straightFormalMatrix.map (MvPolynomial.map E)) 2 j=
      Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ 2 j := by
  fin_cases j <;> simp [straightFormalMatrix,Astra2.FourStraightNormalizedPolynomialV1.polyMatrix,Matrix.of_apply,hI,hPhase]
end Astra2.BenzenoidFormalPhaseLaurent
end

section
namespace Astra2.BenzenoidFormalPhaseLaurent
open Matrix MvPolynomial
open scoped BigOperators
lemma straightFormalMatrix_map_row3 (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ)
    (hI:E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I)
    (hPhase:∀ (j:Fin 6)(s:ℤ), E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I))
    (j:Fin 10):
    (straightFormalMatrix.map (MvPolynomial.map E)) 3 j=
      Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ 3 j := by
  fin_cases j <;> simp [straightFormalMatrix,Astra2.FourStraightNormalizedPolynomialV1.polyMatrix,Matrix.of_apply,hI,hPhase]
lemma straightFormalMatrix_map_row4 (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ)
    (hI:E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I)
    (hPhase:∀ (j:Fin 6)(s:ℤ), E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I))
    (j:Fin 10):
    (straightFormalMatrix.map (MvPolynomial.map E)) 4 j=
      Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ 4 j := by
  fin_cases j <;> simp [straightFormalMatrix,Astra2.FourStraightNormalizedPolynomialV1.polyMatrix,Matrix.of_apply,hI,hPhase]
lemma straightFormalMatrix_map_row5 (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ)
    (hI:E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I)
    (hPhase:∀ (j:Fin 6)(s:ℤ), E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I))
    (j:Fin 10):
    (straightFormalMatrix.map (MvPolynomial.map E)) 5 j=
      Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ 5 j := by
  fin_cases j <;> simp [straightFormalMatrix,Astra2.FourStraightNormalizedPolynomialV1.polyMatrix,Matrix.of_apply,hI,hPhase]
end Astra2.BenzenoidFormalPhaseLaurent
end

section
namespace Astra2.BenzenoidFormalPhaseLaurent
open Matrix MvPolynomial
open scoped BigOperators
lemma straightFormalMatrix_map_row6 (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ)
    (hI:E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I)
    (hPhase:∀ (j:Fin 6)(s:ℤ), E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I))
    (j:Fin 10):
    (straightFormalMatrix.map (MvPolynomial.map E)) 6 j=
      Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ 6 j := by
  fin_cases j <;> simp [straightFormalMatrix,Astra2.FourStraightNormalizedPolynomialV1.polyMatrix,Matrix.of_apply,hI,hPhase]
lemma straightFormalMatrix_map_row7 (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ)
    (hI:E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I)
    (hPhase:∀ (j:Fin 6)(s:ℤ), E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I))
    (j:Fin 10):
    (straightFormalMatrix.map (MvPolynomial.map E)) 7 j=
      Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ 7 j := by
  fin_cases j <;> simp [straightFormalMatrix,Astra2.FourStraightNormalizedPolynomialV1.polyMatrix,Matrix.of_apply,hI,hPhase]
lemma straightFormalMatrix_map_row8 (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ)
    (hI:E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I)
    (hPhase:∀ (j:Fin 6)(s:ℤ), E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I))
    (j:Fin 10):
    (straightFormalMatrix.map (MvPolynomial.map E)) 8 j=
      Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ 8 j := by
  fin_cases j <;> simp [straightFormalMatrix,Astra2.FourStraightNormalizedPolynomialV1.polyMatrix,Matrix.of_apply,hI,hPhase]
end Astra2.BenzenoidFormalPhaseLaurent
end

section
namespace Astra2.BenzenoidFormalPhaseLaurent
open Matrix MvPolynomial
open scoped BigOperators
lemma straightFormalMatrix_map_row9 (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ)
    (hI:E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I)
    (hPhase:∀ (j:Fin 6)(s:ℤ), E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I))
    (j:Fin 10):
    (straightFormalMatrix.map (MvPolynomial.map E)) 9 j=
      Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ 9 j := by
  fin_cases j <;> simp [straightFormalMatrix,Astra2.FourStraightNormalizedPolynomialV1.polyMatrix,Matrix.of_apply,hI,hPhase]
end Astra2.BenzenoidFormalPhaseLaurent
end

section
namespace Astra2.BenzenoidFormalPhaseLaurent
open Matrix MvPolynomial
open scoped BigOperators
theorem straightFormalMatrix_map (θ:Fin 6→ℝ)(E:(AddMonoidAlgebra ℂ (Fin 6→ℤ))→+*ℂ)
    (hI:E (AddMonoidAlgebra.single (0:Fin 6→ℤ) Complex.I)=Complex.I)
    (hPhase:∀ (j:Fin 6)(s:ℤ), E (AddMonoidAlgebra.single (fun k=>if k=j then s else 0) (1:ℂ))=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*Complex.I)) :
    straightFormalMatrix.map (MvPolynomial.map E)=Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact straightFormalMatrix_map_row0 θ E hI hPhase j
  · exact straightFormalMatrix_map_row1 θ E hI hPhase j
  · exact straightFormalMatrix_map_row2 θ E hI hPhase j
  · exact straightFormalMatrix_map_row3 θ E hI hPhase j
  · exact straightFormalMatrix_map_row4 θ E hI hPhase j
  · exact straightFormalMatrix_map_row5 θ E hI hPhase j
  · exact straightFormalMatrix_map_row6 θ E hI hPhase j
  · exact straightFormalMatrix_map_row7 θ E hI hPhase j
  · exact straightFormalMatrix_map_row8 θ E hI hPhase j
  · exact straightFormalMatrix_map_row9 θ E hI hPhase j
theorem straightFormalMatrix_eval (θ:Fin 6→ℝ):
    straightFormalMatrix.map (MvPolynomial.map (phaseEval θ).toRingHom)=
      Astra2.FourStraightNormalizedPolynomialV1.polyMatrix θ :=
    straightFormalMatrix_map θ _ (phaseEval_I θ) (phaseEval_unit_phase θ)
theorem straightFormalMatrix_gap (θ:Fin 6→ℝ):
    phasePolyGap straightFormalMatrix.det θ=Astra2.FourStraightNormalizedPolynomialV1.gap θ := by
  rw [phasePolyGap,Astra2.FourStraightNormalizedPolynomialV1.gap,RingHom.map_det,RingHom.map_det]
  change (straightFormalMatrix.map (MvPolynomial.map (phaseEval 0).toRingHom)).det -
    (straightFormalMatrix.map (MvPolynomial.map (phaseEval θ).toRingHom)).det=_
  rw [straightFormalMatrix_eval,straightFormalMatrix_eval]
end Astra2.BenzenoidFormalPhaseLaurent
end

section
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
open Matrix MvPolynomial Astra2.BenzenoidFormalPhaseLaurent
open scoped BigOperators
open Astra2.FourStraightNormalizedPolynomialV1
theorem h1_projection : H1 := by
  intro φ Q W hQ
  have EQ : Q=straightFormalMatrix := hQ
  let E (θ:Fin 6→ℝ) : PhaseLaurent 6→+*ℂ := (phaseEval θ).toRingHom
  have hE (θ:Fin 6→ℝ)(p:PhaseLaurent 6):E θ p=
      ∑ a∈p.coeff.support,p.coeff a*Complex.exp ((((∑ j,(a j:ℝ)*θ j):ℝ):ℂ)*Complex.I) := by
    change phaseEval θ p=_
    rw [phaseEval_coeff_sum]
    rfl
  have V:=OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.h1_literal Q.det W φ E hE
  dsimp only at V
  have QGap : MvPolynomial.map (E 0) Q.det - MvPolynomial.map (E φ) Q.det=gap φ := by
    rw [EQ]
    exact straightFormalMatrix_gap φ
  dsimp only at V ⊢
  rw [←V,QGap]
  rfl
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.h1_projection
