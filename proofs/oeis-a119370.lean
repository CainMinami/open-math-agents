import OMAStatements.S_oeis_a119370


/- Original proof by @Squee451 with Claude (claude-fable-5-2) and Codex.
The two variables below index length and the degree in the binomial polynomial. -/
namespace OMA.P_oeis_a119370

open OMA.S_oeis_a119370 Finset
private abbrev R := Polynomial ℚ

section
open Polynomial

private noncomputable def P (n : ℕ) : R :=
  ∑ k ∈ range (n+1), monomial k ((n.choose k : ℚ)^2)

private lemma cp (n k : ℕ) : (P n).coeff k = (n.choose k : ℚ)^2 := by
  simp only [P,finsetSum_coeff,coeff_monomial]
  by_cases h : k < n+1
  · simp [h]
  · simp [h,Nat.choose_eq_zero_of_lt (by omega : n < k)]

private lemma recG (n : ℕ) : C (n+2:ℚ)*g (n+2) =
    C (2*n+3:ℚ)*(2+X)*g (n+1)-C (n+1:ℚ)*X^2*g n := by
  have r : C (n+2:ℚ)*P (n+2) = C (2*n+3:ℚ)*(1+X)*P (n+1) -
      C (n+1:ℚ)*(1-X)^2*P n := by
    rw [show (1-X:R)^2 = 1-C 2*X+X^2 by simp only [map_ofNat];ring]
    ext k
    rcases k with _|_|k
    · simp [cp,mul_assoc,sub_mul,add_mul]; ring
    · simp [cp,mul_assoc,sub_mul,add_mul,sq]; ring
    have h (i) := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq n i)
    have e := h k
    have f := h (k+1)
    simp only [mul_assoc,sub_mul,add_mul,one_mul,coeff_sub,coeff_add,
      coeff_C_mul,coeff_X_mul,coeff_X_pow_mul,cp]
    simp only [show n+2 = n+1+1 from rfl,Nat.choose_succ_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at e f ⊢
    linear_combination 2*((n.choose (k+1):ℚ)+n.choose (k+2))*e -
      2*((n.choose k:ℚ)+n.choose (k+1))*f
  have e (i) : g i = (P i).comp (1+X) := by simp [P,g,Polynomial.sum_comp]
  have f := congrArg (fun p : R => p.comp (1+X)) r
  simp only [sub_comp,mul_comp,C_comp,add_comp,one_comp,X_comp,pow_comp,← e] at f
  convert f using 1
  ring
end

open PowerSeries

private noncomputable def G : R⟦X⟧ := mk g
private noncomputable def B : R⟦X⟧ := mk fun n => (1/(n:ℚ)) • g n
private noncomputable def D : R⟦X⟧ :=
  1-C (2*(2+Polynomial.X))*X+C (Polynomial.X^2)*X^2

private lemma odeG : D*d⁄dX R G = (C (2+Polynomial.X)-C (Polynomial.X^2)*X)*G := by
  have z : g 0 = 1 := by norm_num [g]
  have o : g 1 = 2+Polynomial.X := by norm_num [g,sum_range_succ]; ring
  refine PowerSeries.ext fun i => ?_
  have ct (F : R⟦X⟧) (m) : coeff m (X*d⁄dX R F) = m * coeff m F := by
    cases m <;> simp [coeff_derivative,mul_comm]
  simp only [D,sub_mul,add_mul,one_mul,sq,mul_assoc,map_add,map_sub,coeff_C_mul,ct]
  cases i with
  | zero => simp [G,o,z,coeff_derivative,coeff_zero_X_mul,-coeff_zero_eq_constantCoeff]
  | succ n =>
    have h := recG n
    simp only [map_add,map_mul,map_ofNat,map_natCast,map_one] at h
    simp only [coeff_succ_X_mul,ct,coeff_derivative,G,coeff_mk]
    push_cast
    linear_combination h

private lemma bz : constantCoeff B = 0 := by simp [B]

-- In the outer variable the logarithmic derivative is G-1.
private lemma quadratic :
    let E := subst B (exp R)
    E = 1 + (2+C Polynomial.X)*X*E + (1+C Polynomial.X)*X^2*E^2 := by
  intro E
  let : Algebra R R⟦X⟧ := MvPowerSeries.instAlgebra
  let w : R⟦X⟧ := C Polynomial.X
  have hD : D = 1-2*(2+w)*X+w^2*X^2 := by simp only [D,w,map_mul,map_add,map_pow,map_ofNat]
  have z : constantCoeff G = 1 := by norm_num [G,g]
  have b : X*d⁄dX R B = G-1 := by
    refine PowerSeries.ext fun i => ?_
    cases i with
    | zero => simp [z]
    | succ n =>
      simp only [coeff_succ_X_mul,coeff_derivative,B,coeff_mk,G,map_sub,coeff_one,
        Nat.succ_ne_zero,↓reduceIte,sub_zero]
      rw [mul_comm,← Nat.cast_succ,← nsmul_eq_mul,← smul_assoc,nsmul_eq_mul,
        mul_one_div_cancel (by positivity),one_smul]
  have e : X*d⁄dX R E = (G-1)*E := by
    dsimp only [E]
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' bz),derivative_exp,
      mul_comm _ (d⁄dX R B), ← mul_assoc,b]
  have c : constantCoeff E = 1 := by
    change MvPowerSeries.constantCoeff (subst B (exp R)) = 1
    rw [constantCoeff_subst (.of_constantCoeff_zero' bz),finsum_eq_single _ 0]
    · simp
    intro n hn
    change coeff n (exp R) • constantCoeff (B^n) = 0
    simp [bz,hn]
  have v : D*d⁄dX R G = (2+w-w^2*X)*G := by
    simpa only [map_add,map_ofNat,map_pow,w] using odeG
  have dd : d⁄dX R D = -2*(2+w-w^2*X) := by
    have dc (j : ℕ) [j.AtLeastTwo] : d⁄dX R (OfNat.ofNat j) = 0 := Derivation.map_natCast _ j
    rw [hD]
    simp [w,Derivation.leibniz,Derivation.leibniz_pow,dc]
    ring
  have sqG : D*G^2 = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz,dd,derivative_pow]
      simp
      linear_combination 2*G*v
    · simp [hD,z]
  have q : E*(1-(2+w)*X+D*G) = 2 := by
    apply derivative.ext
    · apply X_mul_injective
      have dc : d⁄dX R (2:R⟦X⟧) = 0 := Derivation.map_natCast _ 2
      have dw : d⁄dX R w = 0 := derivative_C
      simp only [Derivation.leibniz,map_add,map_sub,smul_eq_mul,dc,dw,dd,derivative_one,derivative_X]
      rw [hD] at v sqG ⊢
      linear_combination (1-(2+w)*X+(1-2*(2+w)*X+w^2*X^2)*G)*e + E*sqG + X*E*v
    · simp [hD,c,z,← one_add_one_eq_two]
  change E = 1+(2+w)*X*E+(1+w)*X^2*E^2
  apply mul_left_cancel₀ (show (4:R⟦X⟧) ≠ 0 from ne_of_apply_ne constantCoeff
    (by rw [map_ofNat,map_zero]; exact Nat.cast_ne_zero.mpr (by decide : 4 ≠ 0)))
  rw [hD] at sqG q
  linear_combination (E*((1-2*(2+w)*X+w^2*X^2)*G-(1-(2+w)*X))+2)*q -
    E^2*(1-2*(2+w)*X+w^2*X^2)*sqG

open scoped PowerSeries.WithPiTopology

local instance rationalUniform : UniformSpace ℚ := ⊥
local instance rationalDiscrete : DiscreteUniformity ℚ := ⟨rfl⟩
local instance polynomialUniform : UniformSpace R := ⊥
local instance polynomialDiscrete : DiscreteUniformity R := ⟨rfl⟩

noncomputable def diagonal : R⟦X⟧ →+* ℚ⟦X⟧ :=
  eval₂Hom (φ := algebraMap R (ℚ⟦X⟧))
    continuous_of_discreteTopology HasEval.X

lemma diagonal_apply (f : R⟦X⟧) :
    diagonal f = eval₂ (algebraMap R (ℚ⟦X⟧)) X f := by
  exact congr_fun (coe_eval₂Hom continuous_of_discreteTopology HasEval.X) f

lemma diagonal_C (p : Polynomial ℚ) : diagonal (C p) = (p : ℚ⟦X⟧) := by
  simp [diagonal, coe_eval₂Hom, algebraMap_apply']

lemma diagonal_X : diagonal X = X := by simp [diagonal, coe_eval₂Hom]

lemma diagonal_coeff (f : R⟦X⟧) (m : ℕ) :
    coeff m (diagonal f) = ∑ n ∈ Finset.range (m + 1), (coeff n f).coeff (m - n) := by
  rw [diagonal_apply]
  have hs := hasSum_eval₂ (φ := algebraMap R (ℚ⟦X⟧))
    continuous_of_discreteTopology HasEval.X f
  have hc := (WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mp hs m
  simp only [coeff_mul_X_pow', algebraMap_apply', coeff_map,
    Algebra.algebraMap_self, RingHom.id_apply] at hc
  rw [← hc.tsum_eq]
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · apply Finset.sum_congr rfl
    intro n hn
    simp [show n ≤ m from by simpa using hn]
  · intro n hn
    simp [show ¬ n ≤ m from by simpa using hn]


private lemma diagB : diagonal B = L := by
  ext m
  rw [diagonal_coeff]
  simp only [B,L,coeff_mk,Polynomial.coeff_smul,smul_eq_mul,one_div_mul_eq_div]
  symm
  apply sum_subset
  · intro n hn; simp at hn ⊢; omega
  intro n hn h
  simp at hn h
  simp [show n = 0 by omega]

lemma exp_extend {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : R⟦X⟧} (hf : HasSubst f) :
    subst f (exp R) = subst f (exp ℚ) := by
  rw [← map_exp (algebraMap ℚ R)]
  change subst f (map (algebraMap ℚ R) (exp ℚ)) = _
  rw [map_algebraMap_eq_subst_X, subst_comp_subst_apply HasSubst.X' hf, subst_X hf]

lemma diagonal_exp {f : R⟦X⟧}
    (hf : constantCoeff f = 0) :
    diagonal (subst f (exp R)) = subst (diagonal f) (exp ℚ) := by
  rw [exp_extend (HasSubst.of_constantCoeff_zero' hf)]
  simp only [diagonal_apply]
  change MvPowerSeries.eval₂ (algebraMap R (ℚ⟦X⟧))
    (fun _ : Unit => (X : ℚ⟦X⟧)) (MvPowerSeries.subst (fun _ : Unit => f) (exp ℚ)) = _
  rw [MvPowerSeries.eval₂_subst (HasSubst.const (HasSubst.of_constantCoeff_zero' hf))
    (PowerSeries.hasEval HasEval.X)]
  change MvPowerSeries.eval₂ (algebraMap ℚ (ℚ⟦X⟧))
    (fun _ : Unit => eval₂ (algebraMap R (ℚ⟦X⟧)) X f) (exp ℚ) = _
  change _ = MvPowerSeries.subst
    (fun _ : Unit => eval₂ (algebraMap R (ℚ⟦X⟧)) X f) (exp ℚ)
  rw [MvPowerSeries.subst_eq_eval₂]

end OMA.P_oeis_a119370

open PowerSeries OMA.S_oeis_a119370 OMA.P_oeis_a119370 in
theorem OMA.solution : type_of% @OMA.S_oeis_a119370.main := by
  intro A h
  have t := congrArg diagonal quadratic
  simp only [map_add,map_mul,map_pow,map_one,map_ofNat,diagonal_C,diagonal_X,
    diagonal_exp bz,diagB,Polynomial.coe_X] at t
  let U := 1+X*subst L (exp ℚ)
  have eq : U = 1+X*U^2+X^2*(U^2-U) := by
    dsimp [U]
    linear_combination X*t
  have u : IsUnit (1-X*(A+U)-X^2*(A+U-1)) := isUnit_iff_constantCoeff.mpr (by simp)
  change A = U
  apply u.mul_left_cancel
  linear_combination h - eq
