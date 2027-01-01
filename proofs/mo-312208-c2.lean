import OMAStatements.S_mo_312208_c2

open NumberField Module Polynomial OMA.S_mo_312208_c2
open scoped nonZeroDivisors

namespace Quartic225
variable {K : Type} [Field K] [NumberField K]

private theorem integralQuad (s : K) (a : ℤ) (h : s^2 = s + a) :
    IsIntegral ℤ s := by
  refine ⟨X^2 - (X + C a), monic_X_pow_sub ?_, ?_⟩
  · exact lt_of_le_of_lt (degree_add_le _ _) (by simpa only [max_lt_iff,degree_X] using And.intro (show (1 : WithBot ℕ) < ↑(2 : ℕ) by decide) (lt_of_le_of_lt (degree_C_le (a := a)) (by decide)))
  · simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_add,eval₂_C,h]
    exact sub_self (s + (a : K))

private theorem rationalBasis (r s t : K) (d : Basis (Fin 4) ℚ K)
    (hd : ⇑d = ![1,r,r^2,r^3]) (h : r = s+t-s*t)
    (hs : s*s = s+1) (ht : t*t = t-1) :
    ∃ b : Basis (Fin 4) ℚ K, ⇑b = ![1,s,t,s*t] := by
  let v : Fin 4 → K := ![1,s,t,s*t]
  let S := Submodule.span ℚ (Set.range v)
  have a : (1 : K) ∈ S := Submodule.subset_span ⟨0,rfl⟩
  have b : s ∈ S := Submodule.subset_span ⟨1,rfl⟩
  have c : t ∈ S := Submodule.subset_span ⟨2,rfl⟩
  have e : s*t ∈ S := Submodule.subset_span ⟨3,rfl⟩
  have h2 : r^2 = s+s-1-s*t := by
    rw [h]
    linear_combination (1-t)^2 * hs + (2-s) * ht
  have h3 : r^3 = 1+s-(t+t+t) := by
    rw [pow_succ,h2,h]
    linear_combination (2-t)*(1-t) * hs + ht
  have sp : ⊤ ≤ S := by
    rw [← d.span_eq, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [hd]
    fin_cases i
    · exact a
    · exact h.symm ▸ S.sub_mem (S.add_mem b c) e
    · change r^2 ∈ S
      rw [h2]
      exact S.sub_mem (S.sub_mem (S.add_mem b b) a) e
    · change r^3 ∈ S
      rw [h3]
      exact S.sub_mem (S.add_mem a b) (S.add_mem (S.add_mem c c) c)
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v sp (finrank_eq_card_basis d).symm,
    coe_basisOfTopLeSpanOfCardEqFinrank _ _ _⟩

private theorem products {R : Type} [CommRing R] (s t : R)
    (hs : s*s = s+1) (ht : t*t = t-1) :
    s*(s*t) = s*t+t ∧ t*(s*t) = s*t-s ∧ (s*t)*(s*t) = s*t+t-s-1 := by
  constructor
  · linear_combination t*hs
  constructor
  · linear_combination s*ht
  · linear_combination t^2*hs + (s+1)*ht

private theorem traces (s t : K) (b : Basis (Fin 4) ℚ K)
    (hb : ⇑b = ![1,s,t,s*t]) (hs : s*s = s+1) (ht : t*t = t-1) :
    Algebra.trace ℚ K 1 = 4 ∧ Algebra.trace ℚ K s = 2 ∧
    Algebra.trace ℚ K t = 2 ∧ Algebra.trace ℚ K (s*t) = 1 := by
  obtain ⟨p,q,f⟩ := products s t hs ht
  have r0 := b.repr_self 0
  have r1 := b.repr_self 1
  have r2 := b.repr_self 2
  have r3 := b.repr_self 3
  rw [hb] at r0 r1 r2 r3
  change b.repr 1 = _ at r0
  change b.repr s = _ at r1
  change b.repr t = _ at r2
  change b.repr (s*t) = _ at r3
  have p' : s*t*s = s*t+t := (mul_comm _ s).trans p
  have q' : s*t*t = s*t-s := (mul_comm _ t).trans q
  have l : t*s = s*t := mul_comm _ _
  simp only [Algebra.trace_eq_matrix_trace b, Matrix.trace, Fin.sum_univ_four,
    Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  have a2 : ![(1 : K),s,t,s*t] (2 : Fin 4) = t := rfl
  have a3 : ![(1 : K),s,t,s*t] (3 : Fin 4) = s*t := rfl
  norm_num [a2,a3,hs,ht,p,q,f,p',q',l,r0,r1,r2,r3,Finsupp.single_apply]
  norm_num [show (3 : Fin 4) ≠ 2 by decide,
    show (2 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide,
    show (0 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide,
    show (1 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide]

private theorem disc (s t : 𝓞 K) (hs : s*s = s+1) (ht : t*t = t-1)
    (b : Basis (Fin 4) ℚ K) (hb : ⇑b = ![1,(s : K),(t : K),(s : K)*(t : K)]) :
    Algebra.discr ℤ ![1,s,t,s*t] = 225 := by
  let ι := algebraMap (𝓞 K) K
  obtain ⟨a,c,d,e⟩ := traces (ι s) (ι t) b hb
    (by rw [← map_mul,hs,map_add,map_one]) (by rw [← map_mul,ht,map_sub,map_one])
  have loc (x : 𝓞 K) : Algebra.trace ℚ K (ι x) = (Algebra.trace ℤ (𝓞 K) x : ℚ) :=
    Algebra.trace_localization ℤ (nonZeroDivisors ℤ) x
  rw [← map_one ι, loc] at a
  rw [loc] at c d
  rw [← map_mul, loc] at e
  norm_cast at a c d e
  obtain ⟨p,q,f⟩ := products s t hs ht
  have p' : s*t*s = s*t+t := (mul_comm _ s).trans p
  have q' : s*t*t = s*t-s := (mul_comm _ t).trans q
  have l : t*s = s*t := mul_comm _ _
  have mat : Algebra.traceMatrix ℤ ![1,s,t,s*t] =
      !![4,2,2,1; 2,6,1,3; 2,1,-2,-1; 1,3,-1,-3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.cons_val, hs,ht,p,q,f,p',q',l,a,c,d,e]
  rw [Algebra.discr_def,mat,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  decide

private theorem fullBasis (hK : NumberField.discr K = 225) (d : Basis (Fin 4) ℚ K)
    (v : Fin 4 → 𝓞 K) (hv : Algebra.discr ℤ v = 225) :
    ∃ b : Basis (Fin 4) ℤ (𝓞 K), ⇑b = v := by
  let e := Module.finBasisOfFinrankEq ℤ (𝓞 K) (n := 4)
    (by rw [RingOfIntegers.rank,finrank_eq_card_basis d,Fintype.card_fin])
  have h := Algebra.discr_of_matrix_vecMul e (e.toMatrix v)
  rw [Basis.toMatrix_map_vecMul, hv, NumberField.discr_eq_discr K e, hK] at h
  have hu : IsUnit (e.det v) := by
    rw [Int.isUnit_iff, ← sq_eq_one_iff, Basis.det_apply]
    linarith
  obtain ⟨li,sp⟩ := e.is_basis_iff_det.mpr hu
  exact ⟨Basis.mk li sp.ge,Basis.coe_mk _ _⟩

private theorem pair (s t : 𝓞 K) (hs : s*s = s+1) (ht : t*t = t-1)
    (b : Basis (Fin 4) ℤ (𝓞 K)) (hb : ⇑b = ![1,s,t,s*t]) :
    Parametrizes K A B := by
  obtain ⟨p,q,f⟩ := products s t hs ht
  have p' : s*t*s = s*t+t := (mul_comm _ s).trans p
  have q' : s*t*t = s*t-s := (mul_comm _ t).trans q
  have l : t*s = s*t := mul_comm _ _
  refine ⟨b, by rw [hb]; rfl, ?_⟩
  intro x y z u v w
  refine ⟨x*u-y*v-z*w, x*u-y*w-z*v-z*w, y*v+x*w+z*u+z*w,
    x*v+y*u+x*w+z*u+y*w+z*v+z*w, ?_, ?_⟩
  · rw [hb]
    have a2 : ![(1 : 𝓞 K),s,t,s*t] (2 : Fin 4) = t := rfl
    have a3 : ![(1 : 𝓞 K),s,t,s*t] (3 : Fin 4) = s*t := rfl
    simp only [a2,a3,Matrix.cons_val, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      hs,ht,p,q,f,p',q',l]
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul]
    ring
  · simp [Matrix.det_fin_three,A,B, Matrix.cons_val_two]
    ring

end Quartic225

open Quartic225

theorem OMA.solution : type_of% @OMA.S_mo_312208_c2.main := by
  intro K _ _ hK r hr d hd
  let s := (4-3*r+3*r^2-r^3)/2
  let t := (2-r+r^2-r^3)/2
  have hs : s*s = s+1 := by
    unfold s
    linear_combination ((r^2-3*r+1)/4)*hr
  have ht : t*t = t-1 := by
    unfold t
    linear_combination ((r^2+r+1)/4)*hr
  have h : r = s+t-s*t := by
    unfold s t
    linear_combination ((r^2-r-1)/4)*hr
  obtain ⟨b,hb⟩ := rationalBasis r s t d hd h hs ht
  let S : 𝓞 K := ⟨s,integralQuad s 1 (by simpa [sq] using hs)⟩
  let T : 𝓞 K := ⟨t,integralQuad t (-1) (by simpa [sq,sub_eq_add_neg] using ht)⟩
  have hS : S*S = S+1 := by
    apply RingOfIntegers.coe_injective
    rw [map_mul,map_add,map_one]
    exact hs
  have hT : T*T = T-1 := by
    apply RingOfIntegers.coe_injective
    rw [map_mul,map_sub,map_one]
    exact ht
  obtain ⟨e,he⟩ := fullBasis hK d _ (disc S T hS hT b hb)
  exact pair S T hS hT e he
