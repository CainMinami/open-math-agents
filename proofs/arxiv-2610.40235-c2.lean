import OMAStatements.S_arxiv_2610_40235_c2
import Mathlib

noncomputable section

open OMA.S_arxiv_2610_40235_c2

namespace OMA.P_arxiv_2610_40235_c2

private lemma F_ext {p : ℕ} {u v : F p}
    (h1 : ∀ j : ℕ, u.1.coeff j = v.1.coeff j) (h2 : ∀ j : ℕ, u.2.coeff j = v.2.coeff j) :
    u = v :=
  Prod.ext (Polynomial.ext h1) (Polynomial.ext h2)

private lemma r1_nsmul_eq {p : ℕ} (n : ℕ) (a : R1 p) :
    (n : R1 p) * a = (n : ZMod p) • a := by
  rw [Algebra.smul_def, map_natCast]

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hodd : Odd p) : (2 : ZMod p) ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hp2 : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le
  subst hp2
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma four_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hodd : Odd p) : (4 : ZMod p) ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero_zmod hp hodd
  rw [show (4 : ZMod p) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

private lemma zmod_two_mul_inv {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact mul_inv_cancel₀ (two_ne_zero_zmod hp hodd)

private lemma zmod_inv_two_mul {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact inv_mul_cancel₀ (two_ne_zero_zmod hp hodd)

private lemma zmod_four_inv_mul {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (4 : ZMod p)⁻¹ * (4 : ZMod p) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact inv_mul_cancel₀ (four_ne_zero_zmod hp hodd)

private lemma mon1_zero (p : ℕ) : mon1 p 0 = 1 := by
  rw [mon1, AddMonoidAlgebra.one_def]

private lemma mon1_mul (p : ℕ) (i j : ℤ) : mon1 p i * mon1 p j = mon1 p (i + j) := by
  rw [mon1, mon1, mon1, AddMonoidAlgebra.single_mul_single, one_mul]

private lemma mon1_mul_neg (p : ℕ) (i : ℤ) : mon1 p i * mon1 p (-i) = 1 := by
  rw [mon1_mul, add_neg_cancel, mon1_zero]

private lemma mon1_neg_mul (p : ℕ) (i : ℤ) : mon1 p (-i) * mon1 p i = 1 := by
  rw [mon1_mul, neg_add_cancel, mon1_zero]

private lemma mon1_ne_zero {p : ℕ} (hp : p.Prime) (i : ℤ) : mon1 p i ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro h
  have := congrArg (fun f : R1 p => f.coeff i) h
  rw [mon1, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact one_ne_zero this

private lemma monomial_zero (p : ℕ) : monomial p 0 0 = 1 := by
  rw [monomial, AddMonoidAlgebra.one_def]; rfl

private lemma monomial_mul (p : ℕ) (i₁ j₁ i₂ j₂ : ℤ) :
    monomial p i₁ j₁ * monomial p i₂ j₂ = monomial p (i₁ + i₂) (j₁ + j₂) := by
  rw [monomial, monomial, monomial, AddMonoidAlgebra.single_mul_single, one_mul]; rfl

private lemma bar2_monomial (p : ℕ) (i j : ℤ) :
    bar2 p (monomial p i j) = monomial p (-i) (-j) := by
  rw [bar2, monomial, monomial, AddMonoidAlgebra.mapDomainRingEquiv_single]; rfl

private lemma bar1_mon1 (p : ℕ) (i : ℤ) : bar1 p (mon1 p i) = mon1 p (-i) := by
  rw [bar1, mon1, mon1, AddMonoidAlgebra.mapDomainRingEquiv_single]; rfl

private lemma bar2_invol (p : ℕ) (f : Laurent p) : bar2 p (bar2 p f) = f := by
  ext ⟨a, b⟩
  simp only [bar2, AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
  congr 1; simp

private lemma bar1_invol (p : ℕ) (f : R1 p) : bar1 p (bar1 p f) = f := by
  ext a
  simp only [bar1, AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
  congr 1; simp

private lemma bar2_smul (p : ℕ) (c : ZMod p) (f : Laurent p) :
    bar2 p (c • f) = c • bar2 p f := by
  ext ⟨a, b⟩
  simp only [bar2, AddMonoidAlgebra.coeff_mapDomainRingEquiv, AddMonoidAlgebra.coeff_smul,
    Finsupp.equivMapDomain_apply, Finsupp.coe_smul, Pi.smul_apply]

private lemma bar1_smul (p : ℕ) (c : ZMod p) (f : R1 p) :
    bar1 p (c • f) = c • bar1 p f := by
  ext a
  simp only [bar1, AddMonoidAlgebra.coeff_mapDomainRingEquiv, AddMonoidAlgebra.coeff_smul,
    Finsupp.equivMapDomain_apply, Finsupp.coe_smul, Pi.smul_apply]

private lemma bar1_fPlus (p : ℕ) : bar1 p (fPlus p) = mon1 p (-1) * fPlus p := by
  simp only [fPlus, map_add, map_one, bar1_mon1, mul_add, mul_one, mon1_neg_mul]
  ring

private lemma bar1_fMinus (p : ℕ) : bar1 p (fMinus p) = -mon1 p (-1) * fMinus p := by
  simp only [fMinus, map_sub, map_one, bar1_mon1]
  have h := mon1_neg_mul p 1
  linear_combination -h

private lemma fPlus_mul_fMinus (p : ℕ) : fPlus p * fMinus p = 1 - mon1 p 2 := by
  simp only [fPlus, fMinus]
  have h : mon1 p 1 * mon1 p 1 = mon1 p 2 := by rw [mon1_mul]; norm_num
  linear_combination -h

private lemma fPlus_add_fMinus (p : ℕ) : fPlus p + fMinus p = 2 := by
  simp only [fPlus, fMinus]; ring

private lemma fMinus_ne_zero {p : ℕ} (hp : p.Prime) : fMinus p ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro h
  have := congrArg (fun f : R1 p => f.coeff 0) h
  have h1 : (1 : R1 p).coeff 0 = 1 := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have h2 : (mon1 p 1).coeff 0 = 0 := by
    rw [mon1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by decide : (1 : ℤ) ≠ 0)]
  rw [fMinus, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, h1, h2, sub_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  exact one_ne_zero this

private lemma r1_isDomain {p : ℕ} (hp : p.Prime) : IsDomain (R1 p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  infer_instance

private lemma chiral_mul_adj (p : ℕ) :
    chiral p * chiralAdjugate p = 4 • (1 : Matrix (Fin 2) (Fin 2) (Laurent p)) ∧
    chiralAdjugate p * chiral p = 4 • (1 : Matrix (Fin 2) (Fin 2) (Laurent p)) := by
  have hx : monomial p 1 0 * monomial p (-1) 0 = 1 := by
    rw [monomial_mul]; norm_num; exact monomial_zero p
  have hy : monomial p 0 1 * monomial p 0 (-1) = 1 := by
    rw [monomial_mul]; norm_num; exact monomial_zero p
  simp only [chiral, chiralAdjugate]
  generalize monomial p 1 0 = x at hx ⊢
  generalize monomial p (-1) 0 = X at hx ⊢
  generalize monomial p 0 1 = y at hy ⊢
  generalize monomial p 0 (-1) = Y at hy ⊢
  constructor <;> refine Matrix.ext fun i j => ?_ <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, nsmul_eq_mul] <;>
    first | ring1 | linear_combination (Y * y + Y + y + (1 : Laurent p)) * hx + (X + x + 2) * hy

private lemma dagger_chiral (p : ℕ) : dagger (chiral p) = -chiral p := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [dagger, chiral, map_add, map_sub, map_neg, map_mul, map_one, bar2_monomial] <;>
    ring

private lemma dagger_chiralAdj (p : ℕ) : dagger (chiralAdjugate p) = -chiralAdjugate p := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [dagger, chiralAdjugate, map_add, map_sub, map_neg, map_mul, map_one, bar2_monomial] <;>
    ring

private def hdag {p : ℕ} {α β : Type*} (A : Matrix α β (Laurent p)) :
    Matrix β α (Laurent p) :=
  Matrix.of fun i j => bar2 p (A j i)

private lemma hdag_mul {p : ℕ} {α β γ : Type*} [Fintype β]
    (A : Matrix α β (Laurent p)) (B : Matrix β γ (Laurent p)) :
    hdag (A * B) = hdag B * hdag A := by
  ext i j
  simp [hdag, Matrix.mul_apply, map_sum, map_mul, mul_comm]

private lemma hdag_fromBlocks {p : ℕ} {α₁ α₂ β₁ β₂ : Type*}
    (A : Matrix α₁ β₁ (Laurent p)) (B : Matrix α₁ β₂ (Laurent p))
    (C : Matrix α₂ β₁ (Laurent p)) (D : Matrix α₂ β₂ (Laurent p)) :
    hdag (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (hdag A) (hdag C) (hdag B) (hdag D) := by
  ext i j; cases i <;> cases j <;> rfl

private lemma hdag_one {p : ℕ} {α : Type*} [DecidableEq α] :
    hdag (1 : Matrix α α (Laurent p)) = 1 := by
  ext i j; simp [hdag, Matrix.one_apply, eq_comm]

private lemma hdag_zero {p : ℕ} {α β : Type*} :
    hdag (0 : Matrix α β (Laurent p)) = 0 := by
  ext i j; simp [hdag]

private lemma hdag_neg {p : ℕ} {α β : Type*} (A : Matrix α β (Laurent p)) :
    hdag (-A) = -hdag A := by
  ext i j; simp [hdag]

private lemma hdag_smul {p : ℕ} {α β : Type*} (c : ZMod p) (A : Matrix α β (Laurent p)) :
    hdag (c • A) = c • hdag A := by
  ext i j; simp [hdag, bar2_smul]

private lemma zmod_nsmul_eq {p : ℕ} (n : ℕ) (f : Laurent p) :
    n • f = (n : ZMod p) • f := by
  rw [nsmul_eq_mul, Algebra.smul_def, map_natCast]

private lemma zmod_half_add_self {p : ℕ} (hp : p.Prime) (hodd : Odd p) (f : Laurent p) :
    (2 : ZMod p)⁻¹ • (f + f) = f := by
  rw [← two_smul (ZMod p) f, smul_smul, zmod_inv_two_mul hp hodd, one_smul]

private lemma zmod_half_add_self_mat {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {α β : Type*} (X : Matrix α β (Laurent p)) :
    (2 : ZMod p)⁻¹ • (X + X) = X := by
  funext i j; exact zmod_half_add_self hp hodd (X i j)

private lemma zmod_quarter_four_mat {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {α β : Type*} (X : Matrix α β (Laurent p)) :
    ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) • (X + X + X + X) = X := by
  rw [show X + X + X + X = (X + X) + (X + X) by abel, mul_smul,
    zmod_half_add_self_mat hp hodd, zmod_half_add_self_mat hp hodd]

private lemma lambdaForm_eq_dot {p n : ℕ} (u v : Fin n ⊕ Fin n → Laurent p) :
    lambdaForm u v =
      (fun i => bar2 p (u i)) ⬝ᵥ Matrix.mulVec (sympMat p n) v := by
  simp only [lambdaForm, dotProduct, Fintype.sum_sum_type, sympMat, Matrix.mulVec,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  simp only [Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, ite_mul, one_mul, neg_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib,
    mul_neg, sub_eq_add_neg]

private lemma part2_matrix_isa {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (n : ℕ) (M Minv : Matrix (Fin n) (Fin n) (Laurent p))
    (hanti : dagger M = -M) (hMM : M * Minv = 1) (hMMinv : Minv * M = 1) :
    HMat M * HMatInv Minv = 1 ∧
    HMatInv Minv * HMat M = 1 ∧
    (∀ u : Fin n ⊕ Fin n → Laurent p,
      ∃! gp : (Fin n → Laurent p) × (Fin n → Laurent p),
        u = Matrix.mulVec (HMat M) (Sum.elim gp.1 gp.2)) ∧
    (∀ g h : Fin n → Laurent p,
      lambdaForm (Matrix.mulVec (HMat M) (Sum.elim g 0))
                 (Matrix.mulVec (HMat M) (Sum.elim 0 h)) = 0) ∧
    (∀ w : Fin n ⊕ Fin n → Laurent p,
      (∀ g : Fin n → Laurent p,
        lambdaForm (Matrix.mulVec (HMat M) (Sum.elim g 0)) w = 0) ↔
      ∃ h : Fin n → Laurent p,
        w = Matrix.mulVec (HMat M) (Sum.elim 0 h)) ∧
    tauMat M Minv * tauMat M Minv = 1 ∧
    Matrix.of (fun i j => bar2 p (tauMat M Minv j i)) * sympMat2 p n * tauMat M Minv =
      sympMat2 p n := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2inv := zmod_inv_two_mul hp hodd
  have hHHinv : HMat M * HMatInv Minv = 1 := by
    simp only [HMat, HMatInv, Matrix.mul_smul, Matrix.fromBlocks_multiply,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, hMM, neg_neg,
      add_neg_cancel, neg_add_cancel]
    have h1 : Matrix.fromBlocks ((1 : Matrix (Fin n) (Fin n) (Laurent p)) + 1) 0 0 (1 + 1) =
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Laurent p)) + 1 := by
      funext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
    rw [h1, zmod_half_add_self_mat hp hodd]
  have hHinvH : HMatInv Minv * HMat M = 1 := by
    simp only [HMat, HMatInv, Matrix.smul_mul, Matrix.fromBlocks_multiply,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, hMMinv, neg_neg,
      add_neg_cancel, neg_add_cancel]
    have h1 : Matrix.fromBlocks ((1 : Matrix (Fin n) (Fin n) (Laurent p)) + 1) 0 0 (1 + 1) =
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Laurent p)) + 1 := by
      funext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
    rw [h1, zmod_half_add_self_mat hp hodd]
  have hMdag : hdag M = -M := hanti
  have hMinvdag : hdag Minv = -Minv := by
    have h1 := congrArg hdag hMM
    rw [hdag_mul, hdag_one, hMdag, Matrix.mul_neg] at h1
    have h3 : hdag Minv * M = -1 := neg_eq_iff_eq_neg.mp h1
    calc hdag Minv = hdag Minv * (M * Minv) := by rw [hMM, Matrix.mul_one]
      _ = hdag Minv * M * Minv := (Matrix.mul_assoc _ _ _).symm
      _ = (-1) * Minv := by rw [h3]
      _ = -Minv := by rw [Matrix.neg_mul, Matrix.one_mul]
  have hHSH : hdag (HMat M) * sympMat p n * HMat M =
      Matrix.fromBlocks (M + M) 0 0 (-(M + M)) := by
    simp only [HMat, sympMat, hdag_fromBlocks, hdag_one, hdag_neg, hMdag,
      Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, neg_neg]
    funext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks, sub_eq_add_neg, neg_add] <;> abel
  have hlam_H : ∀ x y : Fin n ⊕ Fin n → Laurent p,
      lambdaForm (Matrix.mulVec (HMat M) x) (Matrix.mulVec (HMat M) y) =
      (fun i => bar2 p (x i)) ⬝ᵥ Matrix.mulVec (Matrix.fromBlocks (M + M) 0 0 (-(M + M))) y := by
    intro x y
    rw [lambdaForm_eq_dot]
    have hvec1 : (fun i => bar2 p (Matrix.mulVec (HMat M) x i)) =
        Matrix.vecMul (fun i => bar2 p (x i)) (hdag (HMat M)) := by
      ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, hdag, map_sum, map_mul, mul_comm]
    rw [hvec1]
    calc Matrix.vecMul (fun i => bar2 p (x i)) (hdag (HMat M)) ⬝ᵥ
          Matrix.mulVec (sympMat p n) (Matrix.mulVec (HMat M) y)
        = (fun i => bar2 p (x i)) ⬝ᵥ
          Matrix.mulVec (hdag (HMat M)) (Matrix.mulVec (sympMat p n) (Matrix.mulVec (HMat M) y)) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = (fun i => bar2 p (x i)) ⬝ᵥ
          Matrix.mulVec (hdag (HMat M) * sympMat p n * HMat M) y := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (fun i => bar2 p (x i)) ⬝ᵥ
          Matrix.mulVec (Matrix.fromBlocks (M + M) 0 0 (-(M + M))) y := by rw [hHSH]
  have horth : ∀ g h : Fin n → Laurent p,
      lambdaForm (Matrix.mulVec (HMat M) (Sum.elim g 0))
                 (Matrix.mulVec (HMat M) (Sum.elim 0 h)) = 0 := by
    intro g h
    rw [hlam_H]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have huniq : ∀ u : Fin n ⊕ Fin n → Laurent p,
      ∃! gp : (Fin n → Laurent p) × (Fin n → Laurent p),
        u = Matrix.mulVec (HMat M) (Sum.elim gp.1 gp.2) := by
    intro u
    let v := Matrix.mulVec (HMatInv Minv) u
    refine ⟨(fun i => v (Sum.inl i), fun i => v (Sum.inr i)), ?_, ?_⟩
    · have hv : Sum.elim (fun i => v (Sum.inl i)) (fun i => v (Sum.inr i)) = v := by
        ext i; cases i <;> rfl
      dsimp only; rw [hv]
      change u = Matrix.mulVec (HMat M) (Matrix.mulVec (HMatInv Minv) u)
      rw [Matrix.mulVec_mulVec, hHHinv, Matrix.one_mulVec]
    · rintro ⟨g, h⟩ hgh
      have := congrArg (Matrix.mulVec (HMatInv Minv)) hgh
      rw [Matrix.mulVec_mulVec, hHinvH, Matrix.one_mulVec] at this
      exact Prod.ext (funext fun i => (congrFun this (Sum.inl i)).symm)
                     (funext fun i => (congrFun this (Sum.inr i)).symm)
  have hperp : ∀ w : Fin n ⊕ Fin n → Laurent p,
      (∀ g : Fin n → Laurent p,
        lambdaForm (Matrix.mulVec (HMat M) (Sum.elim g 0)) w = 0) ↔
      ∃ h : Fin n → Laurent p,
        w = Matrix.mulVec (HMat M) (Sum.elim 0 h) := by
    intro w
    constructor
    · intro hw
      obtain ⟨⟨g, h⟩, hgh, _⟩ := huniq w
      have hdecomp : w = Matrix.mulVec (HMat M) (Sum.elim g 0) +
          Matrix.mulVec (HMat M) (Sum.elim 0 h) := by
        rw [hgh, ← Matrix.mulVec_add]; congr 1; ext i; cases i <;> simp
      have hlam : ∀ g₁ : Fin n → Laurent p,
          (fun i => bar2 p (g₁ i)) ⬝ᵥ Matrix.mulVec (M + M) g = 0 := by
        intro g₁
        have h0 := hw g₁
        rw [hdecomp] at h0
        have hadd : lambdaForm (Matrix.mulVec (HMat M) (Sum.elim g₁ 0))
            (Matrix.mulVec (HMat M) (Sum.elim g 0) + Matrix.mulVec (HMat M) (Sum.elim 0 h)) =
            lambdaForm (Matrix.mulVec (HMat M) (Sum.elim g₁ 0))
              (Matrix.mulVec (HMat M) (Sum.elim g 0)) +
            lambdaForm (Matrix.mulVec (HMat M) (Sum.elim g₁ 0))
              (Matrix.mulVec (HMat M) (Sum.elim 0 h)) := by
          simp only [lambdaForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        rw [hadd, horth g₁ h, add_zero, hlam_H] at h0
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h0
      have hg0 : g = 0 := by
        have hMg : Matrix.mulVec (M + M) g = 0 := by
          funext i
          have := hlam (Pi.single i 1)
          simp [dotProduct, Pi.single_apply, apply_ite (bar2 p)] at this
          simpa [Matrix.add_mulVec, Matrix.neg_mulVec] using this
        have hMg1 : Matrix.mulVec M g + Matrix.mulVec M g = 0 := by
          simpa [Matrix.add_mulVec] using hMg
        have hMg2 : Matrix.mulVec M g = 0 := by
          have := congrArg ((2 : ZMod p)⁻¹ • ·) hMg1
          rw [smul_zero] at this
          funext i; have hi := congrFun this i
          simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply] at hi
          rwa [zmod_half_add_self hp hodd] at hi
        have := congrArg (Matrix.mulVec Minv) hMg2
        simpa [Matrix.mulVec_mulVec, hMMinv] using this
      exact ⟨h, by rw [hgh, hg0]⟩
    · rintro ⟨h, rfl⟩ g; exact horth g h
  let A := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) (Laurent p)) (-Minv) (-M) 1
  let B := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) (Laurent p)) Minv M 1
  have hsumAB : A + B = Matrix.fromBlocks (1 + 1) 0 0 (1 + 1) := by
    ext i j; cases i <;> cases j <;> simp [A, B, Matrix.one_apply]
  have htau_sq : tauMat M Minv * tauMat M Minv = 1 := by
    have hAA : A * A = A + A := by
      simp only [A, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_neg, Matrix.neg_mul, hMM, hMMinv, neg_neg]
      funext i j; cases i <;> cases j <;> simp <;> abel
    have hBB : B * B = B + B := by
      simp only [B, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, hMM, hMMinv]
      funext i j; cases i <;> cases j <;> simp <;> abel
    have hAB : A * B = 0 := by
      simp only [A, B, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
        Matrix.neg_mul, hMM, hMMinv]
      funext i j; cases i <;> cases j <;> simp
    have hBA : B * A = 0 := by
      simp only [A, B, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_neg, Matrix.neg_mul, hMM, hMMinv]
      funext i j; cases i <;> cases j <;> simp
    change ((2 : ZMod p)⁻¹ • Matrix.fromBlocks A B B A) *
      ((2 : ZMod p)⁻¹ • Matrix.fromBlocks A B B A) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.fromBlocks_multiply,
      hAA, hBB, hAB, hBA, ]
    simp only [add_zero, zero_add]
    have h4 : A + A + (B + B) = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Laurent p)) + 1 + 1 + 1 := by
      rw [show A + A + (B + B) = (A + B) + (A + B) by abel, hsumAB]
      funext i j; cases i <;> cases j <;> simp [Matrix.one_apply, Matrix.fromBlocks] <;> abel
    have hblk : Matrix.fromBlocks (A + A + (B + B)) 0 0 (B + B + (A + A)) =
        (1 : Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) _ (Laurent p)) + 1 + 1 + 1 := by
      rw [show B + B + (A + A) = A + A + (B + B) by abel, h4]
      funext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
    rw [hblk, zmod_quarter_four_mat hp hodd]
  have htau_symp : Matrix.of (fun i j => bar2 p (tauMat M Minv j i)) * sympMat2 p n *
      tauMat M Minv = sympMat2 p n := by
    let S := sympMat p n
    have hAdag : hdag A = Matrix.fromBlocks 1 M Minv 1 := by
      simp [A, hdag_fromBlocks, hdag_one, hdag_neg, hMdag, hMinvdag]
    have hBdag : hdag B = Matrix.fromBlocks 1 (-M) (-Minv) 1 := by
      simp [B, hdag_fromBlocks, hdag_one, hMdag, hMinvdag]
    have h1 : hdag A * S * A + hdag B * S * B = S + S + S + S := by
      simp only [hAdag, hBdag, S, sympMat, A, B, Matrix.fromBlocks_multiply,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hMM, hMMinv, neg_neg]
      funext i j; cases i <;> cases j <;> simp <;> abel
    have h2 : hdag A * S * B + hdag B * S * A = 0 := by
      simp only [hAdag, hBdag, S, sympMat, A, B, Matrix.fromBlocks_multiply,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hMM, hMMinv, neg_neg]
      funext i j; cases i <;> cases j <;> simp <;> abel
    change hdag ((2 : ZMod p)⁻¹ • Matrix.fromBlocks A B B A) *
      Matrix.fromBlocks S 0 0 S *
      ((2 : ZMod p)⁻¹ • Matrix.fromBlocks A B B A) =
      Matrix.fromBlocks S 0 0 S
    rw [hdag_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hdag_fromBlocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [show hdag B * S * B + hdag A * S * A = hdag A * S * A + hdag B * S * B by abel,
      show hdag B * S * A + hdag A * S * B = hdag A * S * B + hdag B * S * A by abel, h1, h2]
    have : Matrix.fromBlocks (S + S + S + S) 0 0 (S + S + S + S) =
        sympMat2 p n + sympMat2 p n + sympMat2 p n + sympMat2 p n := by
      funext i j; cases i <;> cases j <;> simp [sympMat2, S]
    exact (congrArg (((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) • ·) this).trans
      (zmod_quarter_four_mat hp hodd (sympMat2 p n))
  exact ⟨hHHinv, hHinvH, huniq, horth, hperp, htau_sq, htau_symp⟩

private lemma part3_Zp_isa_one_copy {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (k : ZMod p) (hk : k ≠ 0) :
    let M := chiralM p k
    let Minv := chiralMInv p k
    let E := EMat (2 • M) (((2 : ZMod p)⁻¹) • Minv)
    let J := JMat p 2
    let Jinv := JMatInv p 2
    dagger M = -M ∧ M * Minv = 1 ∧ Minv * M = 1 ∧
    E = Matrix.fromBlocks 0 (-((4 * k)⁻¹ • chiralAdjugate p)) (-(k • chiral p)) 0 ∧
    E * E = 1 ∧
    Matrix.of (fun i j => bar2 p (E j i)) * sympMat p 2 * E = sympMat p 2 ∧
    J * Jinv = 1 ∧ Jinv * J = 1 ∧
    Matrix.of (fun i j => bar2 p (J j i)) * sympMat2 p 2 * J = sympMat2 p 2 ∧
    J * tauMat M Minv * Jinv = Matrix.fromBlocks 1 0 0 E := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hodd
  have h4ne : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp hodd
  have h2inv := zmod_inv_two_mul hp hodd
  have h2inv' := zmod_two_mul_inv hp hodd
  have h4k_ne : (4 * k : ZMod p) ≠ 0 := mul_ne_zero h4ne hk
  have h4smul_eq : (4 : ℕ) • (1 : Matrix (Fin 2) (Fin 2) (Laurent p)) =
      (4 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (Laurent p)) := by
    funext i j; exact zmod_nsmul_eq 4 _
  intro M Minv E J Jinv
  obtain ⟨hNN', hN'N⟩ := chiral_mul_adj p
  have hMdag : dagger M = -M := by
    change hdag (((2 : ZMod p)⁻¹ * k) • chiral p) = -(((2 : ZMod p)⁻¹ * k) • chiral p)
    rw [hdag_smul, show hdag (chiral p) = -chiral p from dagger_chiral p, smul_neg]
  have hMM : M * Minv = 1 := by
    change (((2 : ZMod p)⁻¹ * k) • chiral p) * ((2 * k)⁻¹ • chiralAdjugate p) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hNN', h4smul_eq, smul_smul]
    have hcoeff : ((2 : ZMod p)⁻¹ * k * (2 * k)⁻¹) * (4 : ZMod p) = 1 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; field_simp [h2ne, hk]
    rw [hcoeff, one_smul]
  have hMMinv : Minv * M = 1 := by
    change ((2 * k)⁻¹ • chiralAdjugate p) * (((2 : ZMod p)⁻¹ * k) • chiral p) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hN'N, h4smul_eq, smul_smul]
    have hcoeff : ((2 * k)⁻¹ * ((2 : ZMod p)⁻¹ * k)) * (4 : ZMod p) = 1 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; field_simp [h2ne, hk]
    rw [hcoeff, one_smul]
  have h2M : 2 • M = k • chiral p := by
    change (2 : ℕ) • (((2 : ZMod p)⁻¹ * k) • chiral p) = k • chiral p
    rw [← Nat.cast_smul_eq_nsmul (ZMod p) 2, smul_smul]
    push_cast; rw [show (2 : ZMod p) * ((2 : ZMod p)⁻¹ * k) = k by rw [← mul_assoc, h2inv', one_mul]]
  have h2Minv : (2 : ZMod p)⁻¹ • Minv = (4 * k)⁻¹ • chiralAdjugate p := by
    change (2 : ZMod p)⁻¹ • ((2 * k)⁻¹ • chiralAdjugate p) = (4 * k)⁻¹ • chiralAdjugate p
    rw [smul_smul]
    rw [show (2 : ZMod p)⁻¹ * (2 * k)⁻¹ = (4 * k)⁻¹ by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; field_simp [h2ne, hk]]
  have hEeq : E = Matrix.fromBlocks 0 (-((4 * k)⁻¹ • chiralAdjugate p)) (-(k • chiral p)) 0 := by
    change Matrix.fromBlocks 0 (-((2 : ZMod p)⁻¹ • Minv)) (-(2 • M)) 0 = _
    rw [h2M, h2Minv]
  have hEsq : E * E = 1 := by
    rw [hEeq]
    have h1 : (4 * k)⁻¹ • chiralAdjugate p * (k • chiral p) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hN'N, h4smul_eq, smul_smul,
        show (4 * k)⁻¹ * k * 4 = 1 by field_simp [h4k_ne, hk], one_smul]
    have h2 : k • chiral p * ((4 * k)⁻¹ • chiralAdjugate p) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hNN', h4smul_eq, smul_smul,
        show k * (4 * k)⁻¹ * 4 = 1 by field_simp [h4k_ne, hk], one_smul]
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, zero_add, add_zero, h1, h2]
    funext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
  have hEsymp : Matrix.of (fun i j => bar2 p (E j i)) * sympMat p 2 * E = sympMat p 2 := by
    have hNdag : hdag (chiral p) = -chiral p := dagger_chiral p
    have hN'dag : hdag (chiralAdjugate p) = -chiralAdjugate p := dagger_chiralAdj p
    rw [hEeq]
    change hdag _ * sympMat p 2 * _ = sympMat p 2
    have h1 : (4 * k)⁻¹ • chiralAdjugate p * (k • chiral p) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hN'N, h4smul_eq, smul_smul,
        show (4 * k)⁻¹ * k * 4 = 1 by field_simp [h4k_ne, hk], one_smul]
    have h2 : k • chiral p * ((4 * k)⁻¹ • chiralAdjugate p) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hNN', h4smul_eq, smul_smul,
        show k * (4 * k)⁻¹ * 4 = 1 by field_simp [h4k_ne, hk], one_smul]
    simp only [sympMat, hdag_fromBlocks, hdag_zero, hdag_neg, hdag_smul, hNdag, hN'dag,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, neg_neg,
      zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul, hNN', hN'N, h4smul_eq, smul_smul]
    funext i j; cases i <;> cases j <;>
      simp [Matrix.fromBlocks, smul_smul, show (k⁻¹ * 4⁻¹) * (k * 4) = 1 by field_simp [h4ne, hk],
        show (k⁻¹ * 4⁻¹ * k) * 4 = 1 by field_simp [h4ne, hk],
        show k * ((k⁻¹ * 4⁻¹) * 4) = 1 by field_simp [h4ne, hk],
        ← Nat.cast_smul_eq_nsmul (ZMod p) 4]
  let Dinv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Laurent p) :=
    Matrix.fromBlocks ((2 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (Laurent p))) 0 0 1
  have hDDinv : DMat p 2 * Dinv = 1 := by
    simp only [DMat, Dinv, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2inv, h2inv', one_smul,
      Matrix.one_mul, smul_zero]
    exact Matrix.fromBlocks_one
  have hDinvD : Dinv * DMat p 2 = 1 := by
    simp only [DMat, Dinv, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2inv, h2inv', one_smul,
      Matrix.one_mul, smul_zero]
    exact Matrix.fromBlocks_one
  have hJJinv : J * Jinv = 1 := by
    change Matrix.fromBlocks (DMat p 2) (DMat p 2) (DMat p 2) (-DMat p 2) *
      ((2 : ZMod p)⁻¹ • Matrix.fromBlocks Dinv Dinv Dinv (-Dinv)) = 1
    simp only [Matrix.mul_smul, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, hDDinv, add_neg_cancel, neg_add_cancel]
    have h1 : Matrix.fromBlocks
        ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Laurent p)) + 1) 0 0 (1 + 1) =
        (1 : Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) (Laurent p)) + 1 := by
      funext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
    rw [h1, zmod_half_add_self_mat hp hodd]
  have hJinvJ : Jinv * J = 1 := by
    change ((2 : ZMod p)⁻¹ • Matrix.fromBlocks Dinv Dinv Dinv (-Dinv)) *
      Matrix.fromBlocks (DMat p 2) (DMat p 2) (DMat p 2) (-DMat p 2) = 1
    simp only [Matrix.smul_mul, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, hDinvD, add_neg_cancel, neg_add_cancel]
    have h1 : Matrix.fromBlocks
        ((1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Laurent p)) + 1) 0 0 (1 + 1) =
        (1 : Matrix ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) (Laurent p)) + 1 := by
      funext i j; cases i <;> cases j <;> simp [Matrix.one_apply]
    rw [h1, zmod_half_add_self_mat hp hodd]
  have hJsymp : Matrix.of (fun i j => bar2 p (J j i)) * sympMat2 p 2 * J = sympMat2 p 2 := by
    have hDdag : hdag (DMat p 2) * sympMat p 2 * DMat p 2 = (2 : ZMod p)⁻¹ • sympMat p 2 := by
      simp only [DMat, sympMat, hdag_fromBlocks, hdag_smul, hdag_one, hdag_zero,
        Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero]
      ext i j; cases i <;> cases j <;> simp
    change hdag (Matrix.fromBlocks (DMat p 2) (DMat p 2) (DMat p 2) (-DMat p 2)) *
      Matrix.fromBlocks (sympMat p 2) 0 0 (sympMat p 2) *
      Matrix.fromBlocks (DMat p 2) (DMat p 2) (DMat p 2) (-DMat p 2) =
      Matrix.fromBlocks (sympMat p 2) 0 0 (sympMat p 2)
    simp only [hdag_fromBlocks, hdag_neg, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, zero_add, add_zero, hDdag, add_neg_cancel, neg_add_cancel]
    have hdbl : (2 : ZMod p)⁻¹ • sympMat p 2 + (2 : ZMod p)⁻¹ • sympMat p 2 = sympMat p 2 := by
      rw [← smul_add, zmod_half_add_self_mat hp hodd]
    rw [hdbl]
  have hJtau : J * tauMat M Minv * Jinv = Matrix.fromBlocks 1 0 0 E := by
    let A := Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) (Laurent p)) (-Minv) (-M) 1
    let B := Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) (Laurent p)) Minv M 1
    have hAB : A + B = (2 : ZMod p) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Laurent p)) := by
      funext i j; cases i <;> cases j <;> simp [A, B, Matrix.one_apply, ← two_smul (ZMod p)]
    have hAB' : A - B = (2 : ZMod p) • Matrix.fromBlocks 0 (-Minv) (-M) 0 := by
      funext i j; cases i <;> cases j <;> simp [A, B, two_smul] <;> abel
    have hDED : DMat p 2 * Matrix.fromBlocks 0 (-Minv) (-M) 0 * Dinv = E := by
      simp only [DMat, Dinv, E, EMat, Matrix.fromBlocks_multiply,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
        zero_add, add_zero, ← Nat.cast_smul_eq_nsmul (ZMod p) 2]
      funext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks]
    change Matrix.fromBlocks (DMat p 2) (DMat p 2) (DMat p 2) (-DMat p 2) *
      ((2 : ZMod p)⁻¹ • Matrix.fromBlocks A B B A) *
      ((2 : ZMod p)⁻¹ • Matrix.fromBlocks Dinv Dinv Dinv (-Dinv)) =
      Matrix.fromBlocks 1 0 0 E
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.fromBlocks_multiply,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hS : ∀ X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Laurent p),
        (DMat p 2 * X + DMat p 2 * Y) * Dinv = DMat p 2 * (X + Y) * Dinv := by
      intro X Y; rw [← Matrix.mul_add]
    have hD : ∀ X Y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Laurent p),
        (DMat p 2 * X + -(DMat p 2 * Y)) * Dinv = DMat p 2 * (X - Y) * Dinv := by
      intro X Y; rw [Matrix.mul_sub, sub_eq_add_neg]
    rw [hS A B, hS B A, hD A B, hD B A, show B + A = A + B by abel,
      show B - A = -(A - B) by abel, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      add_neg_cancel, hAB, hAB', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hDDinv]
    rw [show DMat p 2 * ((2 : ZMod p) • Matrix.fromBlocks 0 (-Minv) (-M) 0) * Dinv =
          (2 : ZMod p) • (DMat p 2 * Matrix.fromBlocks 0 (-Minv) (-M) 0 * Dinv) by
            rw [Matrix.mul_smul, Matrix.smul_mul], hDED]
    have h4id : (2 : ZMod p) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Laurent p)) +
        (2 : ZMod p) • 1 = (4 : ZMod p) • 1 := by
      rw [← add_smul]; norm_num
    have h4E : (2 : ZMod p) • E + (2 : ZMod p) • E = (4 : ZMod p) • E := by
      rw [← add_smul]; norm_num
    rw [h4id, h4E]
    have hc : ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) * (4 : ZMod p) = 1 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num]; field_simp [h2ne]
    funext i j; cases i <;> cases j <;> simp [smul_smul, hc]
  exact ⟨hMdag, hMM, hMMinv, hEeq, hEsq, hEsymp, hJJinv, hJinvJ, hJsymp, hJtau⟩


/-! ### Clean Part 4–7 (eq_of_x_mul + shared innerF algebra) -/

private lemma eq_of_x_mul {p : ℕ} {a b : R1 p} (h : mon1 p 1 * a = mon1 p 1 * b) : a = b := by
  have h1 := congrArg (mon1 p (-1) * ·) h
  simpa only [← mul_assoc, mon1_neg_mul, one_mul] using h1

private lemma eq_of_x2_mul {p : ℕ} {a b : R1 p}
    (h : mon1 p 1 * (mon1 p 1 * a) = mon1 p 1 * (mon1 p 1 * b)) : a = b :=
  eq_of_x_mul (eq_of_x_mul h)

private lemma mon1_two_eq (p : ℕ) : mon1 p 2 = mon1 p 1 * mon1 p 1 := by
  rw [mon1_mul]; norm_num

private lemma r1_x_mul_xi (p : ℕ) : mon1 p 1 * mon1 p (-1) = 1 := mon1_mul_neg p 1
private lemma r1_xi_mul_x (p : ℕ) : mon1 p (-1) * mon1 p 1 = 1 := mon1_neg_mul p 1

private lemma finset_sum_ite_single {α β : Type*} [AddCommMonoid β] [DecidableEq α]
    (s : Finset α) (f : α → β) (hf0 : ∀ a, a ∉ s → f a = 0) (i : α) :
    ∑ a ∈ s, (if a = i then f a else 0) = f i := by
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single i]
    · exact if_pos rfl
    · intro a _ hne; exact if_neg hne
    · intro h; exact absurd hi h
  · rw [Finset.sum_eq_zero, hf0 i hi]
    intro a ha; exact if_neg (fun h => hi (by rwa [← h]))

private lemma emb1_coeff_eq {p : ℕ} (r : R1 p) (k i j : ℤ) :
    (emb1 p r k).coeff (i, j) = if j = k then r.coeff i else 0 := by
  change (r.coeff.sum fun a c => AddMonoidAlgebra.single (a, k) c).coeff (i, j) = _
  rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ a : ℤ,
      (AddMonoidAlgebra.single (a, k) (r.coeff a)).coeff (i, j) =
      if a = i ∧ k = j then r.coeff a else 0 := by
    intro a; simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq]
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  by_cases hjk : j = k
  · subst hjk
    simp only [and_true, ↓reduceIte]
    exact finset_sum_ite_single r.coeff.support r.coeff
      (fun a ha => not_not.mp (by simpa [Finsupp.mem_support_iff] using ha)) i
  · rw [if_neg hjk]; exact Finset.sum_eq_zero fun a _ => if_neg (fun h => hjk h.2.symm)

private lemma slice2_coeff_eq {p : ℕ} (f : Laurent p) (i j : ℤ) :
    (slice2 p f j).coeff i = f.coeff (i, j) := by
  change (f.coeff.sum fun ab c => if ab.2 = j then AddMonoidAlgebra.single ab.1 c else 0).coeff i = _
  rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ ab : ℤ × ℤ,
      (if ab.2 = j then AddMonoidAlgebra.single ab.1 (f.coeff ab) else (0 : R1 p)).coeff i =
      if ab = (i, j) then f.coeff ab else 0 := by
    intro ⟨a, b⟩
    by_cases hb : b = j
    · rw [if_pos hb, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases ha : a = i
      · subst ha; subst hb; simp
      · rw [if_neg ha, if_neg (fun h => ha (congrArg Prod.fst h))]
    · rw [if_neg hb, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
        if_neg (fun h => hb (congrArg Prod.snd h))]
  rw [Finset.sum_congr rfl fun ab _ => hterm ab]
  exact finset_sum_ite_single f.coeff.support f.coeff
    (fun ab hab => not_not.mp (by simpa [Finsupp.mem_support_iff] using hab)) (i, j)

private lemma slice2_zero (p : ℕ) (j : ℤ) : slice2 p 0 j = 0 := by
  ext i; rw [slice2_coeff_eq]; simp

private lemma slice2_add (p : ℕ) (f g : Laurent p) (j : ℤ) :
    slice2 p (f + g) j = slice2 p f j + slice2 p g j := by
  ext i; simp only [slice2_coeff_eq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]

private lemma slice2_neg (p : ℕ) (f : Laurent p) (j : ℤ) :
    slice2 p (-f) j = -slice2 p f j := by
  ext i; simp only [slice2_coeff_eq, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply]

private lemma slice2_sub (p : ℕ) (f g : Laurent p) (j : ℤ) :
    slice2 p (f - g) j = slice2 p f j - slice2 p g j := by
  rw [sub_eq_add_neg, slice2_add, slice2_neg, sub_eq_add_neg]

private lemma slice2_smul (p : ℕ) (c : ZMod p) (f : Laurent p) (j : ℤ) :
    slice2 p (c • f) j = c • slice2 p f j := by
  ext i; simp only [slice2_coeff_eq, AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply]

private lemma ext_slice2 {p : ℕ} {f g : Laurent p} :
    (∀ j : ℤ, slice2 p f j = slice2 p g j) → f = g := by
  intro h; ext ⟨i, j⟩; rw [← slice2_coeff_eq, ← slice2_coeff_eq, h j]

private lemma slice2_mul_monomial' (p : ℕ) (f : Laurent p) (a b j : ℤ) :
    slice2 p (monomial p a b * f) j = mon1 p a * slice2 p f (j - b) := by
  ext i
  have h1 := AddMonoidAlgebra.coeff_single_mul_add f (1 : ZMod p) (a, b) (i - a, j - b)
  rw [show (a, b) + (i - a, j - b) = (i, j) by ext <;> simp, one_mul] at h1
  have h2 := AddMonoidAlgebra.coeff_single_mul_add (slice2 p f (j - b)) (1 : ZMod p) a (i - a)
  rw [add_sub_cancel, one_mul] at h2
  rw [slice2_coeff_eq, monomial, h1, mon1, h2, slice2_coeff_eq]

private lemma slice2_embedF_aux (p : ℕ) (q : Polynomial (R1 p)) (j : ℤ) :
    slice2 p (q.sum fun k r => emb1 p r k) j = if 0 ≤ j then q.coeff j.toNat else 0 := by
  ext i
  rw [slice2_coeff_eq, Polynomial.sum_def, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl fun k _ => emb1_coeff_eq (q.coeff k) k i j]
  split_ifs with hj
  · have hcast : ∀ k : ℕ, (j = (k : ℤ)) ↔ k = j.toNat := fun k => by omega
    simp_rw [hcast]
    exact finset_sum_ite_single q.support (fun k => (q.coeff k).coeff i)
      (fun k hk => by have hq : q.coeff k = 0 := not_not.mp (by simpa [Polynomial.mem_support_iff] using hk); rw [hq]; rfl) j.toNat
  · exact Finset.sum_eq_zero fun k _ => if_neg (by omega)

private lemma slice2_embedF0 (p : ℕ) (v : F p) (j : ℤ) :
    slice2 p (embedF p v 0) j = if 0 ≤ j then v.1.coeff j.toNat else 0 :=
  slice2_embedF_aux p v.1 j

private lemma slice2_embedF1 (p : ℕ) (v : F p) (j : ℤ) :
    slice2 p (embedF p v 1) j = if 0 ≤ j then v.2.coeff j.toNat else 0 :=
  slice2_embedF_aux p v.2 j

private lemma coeff_toPoly (p : ℕ) (f : Laurent p) (j : ℕ) :
    (f.coeff.sum fun ab c =>
      if 0 ≤ ab.2 then Polynomial.monomial ab.2.toNat (AddMonoidAlgebra.single ab.1 c) else 0).coeff j =
    slice2 p f j := by
  ext i
  rw [slice2_coeff_eq, Finsupp.sum, Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ ab : ℤ × ℤ,
      ((if 0 ≤ ab.2 then Polynomial.monomial ab.2.toNat (AddMonoidAlgebra.single ab.1 (f.coeff ab)) else 0).coeff j).coeff i =
      if ab = (i, (j : ℤ)) then f.coeff ab else 0 := by
    intro ⟨a, b⟩
    by_cases hb : 0 ≤ b
    · rw [if_pos hb, Polynomial.coeff_monomial]
      by_cases hbj : b.toNat = j
      · rw [if_pos hbj, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases ha : a = i
        · subst ha; have : b = (j : ℤ) := by omega
          subst this; simp
        · rw [if_neg ha, if_neg (fun h => ha (congrArg Prod.fst h))]
      · rw [if_neg hbj, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
          if_neg (fun h => hbj (by have := congrArg Prod.snd h; subst this; simp))]
    · rw [if_neg hb, Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
        if_neg (fun h => hb (by have := congrArg Prod.snd h; omega))]
  rw [Finset.sum_congr rfl fun ab _ => hterm ab]
  exact finset_sum_ite_single f.coeff.support f.coeff
    (fun ab hab => not_not.mp (by simpa [Finsupp.mem_support_iff] using hab)) (i, (j : ℤ))

private lemma coeff_piF0 (p : ℕ) (w : Fin 2 → Laurent p) (j : ℕ) :
    (piF p w).1.coeff j = slice2 p (w 0) j := coeff_toPoly p (w 0) j

private lemma coeff_piF1 (p : ℕ) (w : Fin 2 → Laurent p) (j : ℕ) :
    (piF p w).2.coeff j = slice2 p (w 1) j := coeff_toPoly p (w 1) j

private lemma slice2_Np_mv (p : ℕ) (v : F p) (j : ℤ) :
    let g0 : ℤ → R1 p := fun k => if 0 ≤ k then v.1.coeff k.toNat else 0
    let g1 : ℤ → R1 p := fun k => if 0 ≤ k then v.2.coeff k.toNat else 0
    slice2 p (Matrix.mulVec (chiralAdjugate p) (embedF p v) 0) j =
      mon1 p (-1) * (fPlus p * fMinus p * g0 j - fMinus p * g1 j - fPlus p * g1 (j - 1)) ∧
    slice2 p (Matrix.mulVec (chiralAdjugate p) (embedF p v) 1) j =
      -fMinus p * g0 j + fPlus p * g0 (j + 1) - g1 (j + 1) + g1 (j - 1) := by
  intro g0 g1
  constructor
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, chiralAdjugate,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      add_mul, sub_mul, neg_mul, one_mul, monomial_mul,
      slice2_add, slice2_sub, slice2_neg, slice2_mul_monomial', slice2_embedF0, slice2_embedF1,
      show (0 : ℤ) + (-1) = -1 by norm_num, show (-1 : ℤ) + 0 = -1 by norm_num,
      show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) + 0 = 1 by norm_num,
      show j - 0 = j by ring, show j - (-1) = j + 1 by ring]
    refine eq_of_x_mul ?_
    dsimp only [g0, g1]
    simp only [fPlus, fMinus, mon1_two_eq, mul_add, mul_sub, mul_neg, ← mul_assoc,
      r1_x_mul_xi, r1_xi_mul_x, mon1_zero, one_mul, mul_one,
      show (1 : ℤ) + j = j + 1 by ring, show (-1 : ℤ) + j = j - 1 by ring, show j + (-1 : ℤ) = j - 1 by ring]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, chiralAdjugate,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      add_mul, sub_mul, one_mul, monomial_mul,
      slice2_add, slice2_sub, slice2_mul_monomial', slice2_embedF0, slice2_embedF1,
      show (0 : ℤ) + (-1) = -1 by norm_num, show (-1 : ℤ) + 0 = -1 by norm_num,
      show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) + 0 = 1 by norm_num,
      show j - 0 = j by ring, show j - (-1) = j + 1 by ring, mon1_zero]
    simp only [fPlus, fMinus]; ring

private lemma slice2_N_mv (p : ℕ) (v : F p) (j : ℤ) :
    let g0 : ℤ → R1 p := fun k => if 0 ≤ k then v.1.coeff k.toNat else 0
    let g1 : ℤ → R1 p := fun k => if 0 ≤ k then v.2.coeff k.toNat else 0
    slice2 p (Matrix.mulVec (chiral p) (embedF p v) 0) j =
      g0 (j - 1) - g0 (j + 1) +
        mon1 p (-1) * (fMinus p * g1 j + fPlus p * g1 (j - 1)) ∧
    slice2 p (Matrix.mulVec (chiral p) (embedF p v) 1) j =
      fMinus p * g0 j - fPlus p * g0 (j + 1) +
        mon1 p (-1) * (fPlus p * fMinus p * g1 j) := by
  intro g0 g1
  constructor
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, chiral,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      add_mul, sub_mul, one_mul, monomial_mul,
      slice2_add, slice2_sub, slice2_mul_monomial', slice2_embedF0, slice2_embedF1,
      show (0 : ℤ) + (-1) = -1 by norm_num, show (-1 : ℤ) + 0 = -1 by norm_num,
      show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) + 0 = 1 by norm_num,
      show j - 0 = j by ring, show j - (-1) = j + 1 by ring, mon1_zero]
    refine eq_of_x_mul ?_
    simp only [fPlus, fMinus, mul_add, mul_sub, ← mul_assoc, r1_x_mul_xi, one_mul, mul_one,
      show (1 : ℤ) + j = j + 1 by ring, show (-1 : ℤ) + j = j - 1 by ring, show j + (-1 : ℤ) = j - 1 by ring]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, chiral,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      add_mul, sub_mul, neg_mul, one_mul, monomial_mul,
      slice2_add, slice2_sub, slice2_neg, slice2_mul_monomial', slice2_embedF0, slice2_embedF1,
      show (0 : ℤ) + (-1) = -1 by norm_num, show (-1 : ℤ) + 0 = -1 by norm_num,
      show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) + 0 = 1 by norm_num,
      show j - 0 = j by ring, show j - (-1) = j + 1 by ring]
    refine eq_of_x_mul ?_
    dsimp only [g0, g1]
    simp only [fPlus, fMinus, mon1_two_eq, mul_add, mul_sub, mul_neg, ← mul_assoc, r1_x_mul_xi, r1_xi_mul_x, mon1_zero, one_mul, mul_one,
      show (1 : ℤ) + j = j + 1 by ring, show (-1 : ℤ) + j = j - 1 by ring, show j + (-1 : ℤ) = j - 1 by ring]
    ring

private lemma TOp_coeff (p : ℕ) (v : F p) (j : ℕ) :
    let vm1 : R1 p := if j = 0 then 0 else v.2.coeff (j - 1)
    (TOp p v).1.coeff j =
      mon1 p (-1) * (fPlus p * fMinus p * v.1.coeff j - fMinus p * v.2.coeff j -
        fPlus p * vm1) ∧
    (TOp p v).2.coeff j =
      -fMinus p * v.1.coeff j + fPlus p * v.1.coeff (j + 1) -
        v.2.coeff (j + 1) + vm1 := by
  intro vm1
  obtain ⟨h0, h1⟩ := slice2_Np_mv p v (j : ℤ)
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
  have hjp : (0 : ℤ) ≤ (j : ℤ) + 1 := by omega
  have hjm : (if (0 : ℤ) ≤ (j : ℤ) - 1 then v.2.coeff ((j : ℤ) - 1).toNat else 0) = vm1 := by
    dsimp only [vm1]; by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg hj, if_pos (by omega)]; congr 1; omega
  constructor
  · rw [TOp, coeff_piF0, h0]; simp only [hj0, ↓reduceIte, Int.toNat_natCast, hjm]
  · rw [TOp, coeff_piF1, h1]
    simp only [hj0, hjp, ↓reduceIte, Int.toNat_natCast, show ((j : ℤ) + 1).toNat = j + 1 by omega, hjm]

private def NOp (p : ℕ) (v : F p) : F p :=
  piF p (Matrix.mulVec (chiral p) (embedF p v))

private lemma NOp_coeff (p : ℕ) (v : F p) (j : ℕ) :
    let um1 : R1 p := if j = 0 then 0 else v.1.coeff (j - 1)
    let vm1 : R1 p := if j = 0 then 0 else v.2.coeff (j - 1)
    (NOp p v).1.coeff j = um1 - v.1.coeff (j + 1) +
      mon1 p (-1) * (fMinus p * v.2.coeff j + fPlus p * vm1) ∧
    (NOp p v).2.coeff j = fMinus p * v.1.coeff j - fPlus p * v.1.coeff (j + 1) +
      mon1 p (-1) * (fPlus p * fMinus p * v.2.coeff j) := by
  intro um1 vm1
  obtain ⟨h0, h1⟩ := slice2_N_mv p v (j : ℤ)
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
  have hjp : (0 : ℤ) ≤ (j : ℤ) + 1 := by omega
  have hjm0 : (if (0 : ℤ) ≤ (j : ℤ) - 1 then v.1.coeff ((j : ℤ) - 1).toNat else 0) = um1 := by
    dsimp only [um1]; by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg hj, if_pos (by omega)]; congr 1; omega
  have hjm1 : (if (0 : ℤ) ≤ (j : ℤ) - 1 then v.2.coeff ((j : ℤ) - 1).toNat else 0) = vm1 := by
    dsimp only [vm1]; by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg hj, if_pos (by omega)]; congr 1; omega
  constructor
  · rw [NOp, coeff_piF0, h0]
    simp only [hj0, hjp, ↓reduceIte, Int.toNat_natCast, show ((j : ℤ) + 1).toNat = j + 1 by omega, hjm0, hjm1]
  · rw [NOp, coeff_piF1, h1]
    simp only [hj0, hjp, ↓reduceIte, Int.toNat_natCast, show ((j : ℤ) + 1).toNat = j + 1 by omega]

private lemma TOp_mulX2 (p : ℕ) (v : F p) :
    embedF p (TOp p (mulX2 p v)) =
      Matrix.mulVec (chiralAdjugate p) (embedF p (mulX2 p v)) := by
  funext i; refine ext_slice2 fun j => ?_
  by_cases hj : 0 ≤ j
  · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => k.elim0) i) i
    · rw [slice2_embedF0, if_pos hj, TOp, coeff_piF0, Int.toNat_of_nonneg hj]
    · rw [show (Fin.succ 0 : Fin 2) = 1 from rfl, slice2_embedF1, if_pos hj, TOp, coeff_piF1, Int.toNat_of_nonneg hj]
  · obtain ⟨h0, h1⟩ := slice2_Np_mv p (mulX2 p v) j
    have hgm : (if 0 ≤ j - 1 then (mulX2 p v).2.coeff (j - 1).toNat else 0) = 0 := if_neg (by omega)
    have hgp : ∀ a : Polynomial (R1 p),
        (if 0 ≤ j + 1 then (Polynomial.X * a).coeff (j + 1).toNat else 0) = 0 := fun a => by
      split_ifs with h
      · rw [show (j + 1).toNat = 0 by omega]; simp
      · rfl
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => k.elim0) i) i
    · rw [slice2_embedF0, if_neg hj, h0]; dsimp only; rw [if_neg hj, if_neg hj, hgm]; simp
    · rw [show (Fin.succ 0 : Fin 2) = 1 from rfl, slice2_embedF1, if_neg hj, h1]; dsimp only; simp only [mulX2, if_neg hj, hgp]; simp; intro h; omega

private lemma NOp_mulX2 (p : ℕ) (v : F p) :
    embedF p (NOp p (mulX2 p v)) =
      Matrix.mulVec (chiral p) (embedF p (mulX2 p v)) := by
  funext i; refine ext_slice2 fun j => ?_
  by_cases hj : 0 ≤ j
  · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => k.elim0) i) i
    · rw [slice2_embedF0, if_pos hj, NOp, coeff_piF0, Int.toNat_of_nonneg hj]
    · rw [show (Fin.succ 0 : Fin 2) = 1 from rfl, slice2_embedF1, if_pos hj, NOp, coeff_piF1, Int.toNat_of_nonneg hj]
  · obtain ⟨h0, h1⟩ := slice2_N_mv p (mulX2 p v) j
    have hgm : ∀ a : Polynomial (R1 p), (if 0 ≤ j - 1 then a.coeff (j - 1).toNat else 0) = 0 :=
      fun _ => if_neg (by omega)
    have hgp : ∀ a : Polynomial (R1 p),
        (if 0 ≤ j + 1 then (Polynomial.X * a).coeff (j + 1).toNat else 0) = 0 := fun a => by
      split_ifs with h
      · rw [show (j + 1).toNat = 0 by omega]; simp
      · rfl
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => k.elim0) i) i
    · rw [slice2_embedF0, if_neg hj, h0]; dsimp only; simp only [mulX2, hgm, hgp, if_neg hj]; simp
    · rw [show (Fin.succ 0 : Fin 2) = 1 from rfl, slice2_embedF1, if_neg hj, h1]; dsimp only; simp only [mulX2, if_neg hj, hgp]; simp

/-! ### Shared sesquilinear `innerF` lemmas -/

private lemma innerF_eq_sum_range (p : ℕ) (f g : F p) (N : ℕ)
    (hf1 : ∀ j, N ≤ j → f.1.coeff j = 0) (hf2 : ∀ j, N ≤ j → f.2.coeff j = 0)
    (hg1 : ∀ j, N ≤ j → g.1.coeff j = 0) (hg2 : ∀ j, N ≤ j → g.2.coeff j = 0) :
    innerF p f g =
      (∑ j ∈ Finset.range N, bar1 p (f.1.coeff j) * g.1.coeff j) +
      (∑ j ∈ Finset.range N, bar1 p (f.2.coeff j) * g.2.coeff j) := by
  have hsum : ∀ (a b : Polynomial (R1 p)),
      (∀ j, N ≤ j → a.coeff j = 0) → (∀ j, N ≤ j → b.coeff j = 0) →
      ((a.support ∪ b.support).sum fun j => bar1 p (a.coeff j) * b.coeff j) =
      ∑ j ∈ Finset.range N, bar1 p (a.coeff j) * b.coeff j := by
    intro a b ha hb
    refine Finset.sum_subset ?_ ?_
    · intro j hj; rw [Finset.mem_range]; by_contra hge
      push Not at hge
      rcases Finset.mem_union.mp hj with h | h
      · exact (Polynomial.mem_support_iff.mp h) (ha j hge)
      · exact (Polynomial.mem_support_iff.mp h) (hb j hge)
    · intro j _ hnot
      simp only [Finset.mem_union, Polynomial.mem_support_iff, not_or, not_not] at hnot
      rw [hnot.1, hnot.2]; simp
  unfold innerF
  rw [hsum f.1 g.1 hf1 hg1, hsum f.2 g.2 hf2 hg2]

private lemma coeff_zero_of_bound (p : ℕ) (a : Polynomial (R1 p)) {N j : ℕ}
    (h1 : a.natDegree < N) (h2 : N ≤ j) : a.coeff j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le h1 h2)

private lemma innerF_conj (p : ℕ) (f g : F p) :
    innerF p g f = bar1 p (innerF p f g) := by
  simp only [innerF, map_add, map_sum, map_mul, bar1_invol, Finset.union_comm]
  congr 1 <;> (congr 1; ext j; ring)

private lemma innerF_addL (p : ℕ) (a b v : F p) :
    innerF p (a.1 + b.1, a.2 + b.2) v = innerF p a v + innerF p b v := by
  let N := max (max a.1.natDegree a.2.natDegree)
               (max (max b.1.natDegree b.2.natDegree) (max v.1.natDegree v.2.natDegree)) + 1
  have ha1 : ∀ j, N ≤ j → a.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have ha2 : ∀ j, N ≤ j → a.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hb1 : ∀ j, N ≤ j → b.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hb2 : ∀ j, N ≤ j → b.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hv1 : ∀ j, N ≤ j → v.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hv2 : ∀ j, N ≤ j → v.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  rw [innerF_eq_sum_range p _ v N
        (fun j hj => by rw [Polynomial.coeff_add, ha1 j hj, hb1 j hj, add_zero])
        (fun j hj => by rw [Polynomial.coeff_add, ha2 j hj, hb2 j hj, add_zero]) hv1 hv2,
      innerF_eq_sum_range p a v N ha1 ha2 hv1 hv2,
      innerF_eq_sum_range p b v N hb1 hb2 hv1 hv2]
  simp only [Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]; ring

private lemma innerF_addR (p : ℕ) (f a b : F p) :
    innerF p f (a.1 + b.1, a.2 + b.2) = innerF p f a + innerF p f b := by
  rw [innerF_conj, innerF_addL, map_add, ← innerF_conj, ← innerF_conj]

private lemma innerF_negL (p : ℕ) (a v : F p) :
    innerF p (-a.1, -a.2) v = -innerF p a v := by
  let N := max (max a.1.natDegree a.2.natDegree) (max v.1.natDegree v.2.natDegree) + 1
  have ha1 : ∀ j, N ≤ j → a.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have ha2 : ∀ j, N ≤ j → a.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hv1 : ∀ j, N ≤ j → v.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hv2 : ∀ j, N ≤ j → v.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  rw [innerF_eq_sum_range p _ v N
        (fun j hj => by rw [Polynomial.coeff_neg, ha1 j hj, neg_zero])
        (fun j hj => by rw [Polynomial.coeff_neg, ha2 j hj, neg_zero]) hv1 hv2,
      innerF_eq_sum_range p a v N ha1 ha2 hv1 hv2]
  simp only [Polynomial.coeff_neg, map_neg, neg_mul, Finset.sum_neg_distrib]; ring

private lemma innerF_negR (p : ℕ) (f a : F p) :
    innerF p f (-a.1, -a.2) = -innerF p f a := by
  rw [innerF_conj, innerF_negL, map_neg, ← innerF_conj]

private lemma innerF_subL (p : ℕ) (a b v : F p) :
    innerF p (a.1 - b.1, a.2 - b.2) v = innerF p a v - innerF p b v := by
  rw [show (a.1 - b.1, a.2 - b.2) = (a.1 + -b.1, a.2 + -b.2) from
        Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _),
    innerF_addL p a (-b.1, -b.2) v, innerF_negL, sub_eq_add_neg]

private lemma innerF_smulL (p : ℕ) (c : ZMod p) (a v : F p) :
    innerF p (c • a.1, c • a.2) v = c • innerF p a v := by
  let N := max (max a.1.natDegree a.2.natDegree) (max v.1.natDegree v.2.natDegree) + 1
  have ha1 : ∀ j, N ≤ j → a.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have ha2 : ∀ j, N ≤ j → a.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hv1 : ∀ j, N ≤ j → v.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hv2 : ∀ j, N ≤ j → v.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  rw [innerF_eq_sum_range p _ v N
        (fun j hj => by rw [Polynomial.coeff_smul, ha1 j hj, smul_zero])
        (fun j hj => by rw [Polynomial.coeff_smul, ha2 j hj, smul_zero]) hv1 hv2,
      innerF_eq_sum_range p a v N ha1 ha2 hv1 hv2]
  simp only [Polynomial.coeff_smul, bar1_smul, smul_mul_assoc, Finset.smul_sum, smul_add]

private lemma innerF_smulR (p : ℕ) (c : ZMod p) (f a : F p) :
    innerF p f (c • a.1, c • a.2) = c • innerF p f a := by
  rw [innerF_conj, innerF_smulL, bar1_smul, ← innerF_conj]

private lemma innerF_CL (p : ℕ) (c : R1 p) (b v : F p) :
    innerF p (Polynomial.C c * b.1, Polynomial.C c * b.2) v = bar1 p c * innerF p b v := by
  let N := max (max b.1.natDegree b.2.natDegree) (max v.1.natDegree v.2.natDegree) + 1
  have hb1 : ∀ j, N ≤ j → b.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hb2 : ∀ j, N ≤ j → b.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hv1 : ∀ j, N ≤ j → v.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hv2 : ∀ j, N ≤ j → v.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  rw [innerF_eq_sum_range p _ v N
        (fun j hj => by rw [Polynomial.coeff_C_mul, hb1 j hj, mul_zero])
        (fun j hj => by rw [Polynomial.coeff_C_mul, hb2 j hj, mul_zero]) hv1 hv2,
      innerF_eq_sum_range p b v N hb1 hb2 hv1 hv2]
  simp only [Polynomial.coeff_C_mul, map_mul, mul_assoc, ← Finset.mul_sum, mul_add]

private lemma innerF_CR (p : ℕ) (c : R1 p) (f b : F p) :
    innerF p f (Polynomial.C c * b.1, Polynomial.C c * b.2) = c * innerF p f b := by
  rw [innerF_conj, innerF_CL, map_mul, bar1_invol, ← innerF_conj]

private lemma innerF_CeL (p : ℕ) (c : R1 p) (v : F p) :
    innerF p (Polynomial.C c, 0) v = bar1 p c * v.1.coeff 0 := by
  let N := max v.1.natDegree v.2.natDegree + 2
  rw [innerF_eq_sum_range p (Polynomial.C c, 0) v N
        (fun j hj => by rw [Polynomial.coeff_C, if_neg (by omega)])
        (fun _ _ => rfl)
        (fun j hj => coeff_zero_of_bound p _ (by omega) hj)
        (fun j hj => coeff_zero_of_bound p _ (by omega) hj)]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [Polynomial.coeff_C, hj]
  · intro h; simp [N] at h

private lemma innerF_eR (p : ℕ) (f : F p) :
    innerF p f (eVec p) = bar1 p (f.1.coeff 0) := by
  rw [innerF_conj, show eVec p = (Polynomial.C 1, 0) by simp [eVec], innerF_CeL, map_one, one_mul]

private lemma innerF_eL (p : ℕ) (v : F p) :
    innerF p (eVec p) v = v.1.coeff 0 := by
  rw [show eVec p = (Polynomial.C 1, 0) by simp [eVec], innerF_CeL, map_one, one_mul]

private lemma innerF_nondeg (p : ℕ) (x : F p) (h : ∀ v : F p, innerF p x v = 0) : x = 0 := by
  refine F_ext (fun j => ?_) (fun j => ?_)
  · let N := max x.1.natDegree x.2.natDegree + j + 2
    have := h (Polynomial.X ^ j, 0)
    rw [innerF_eq_sum_range p x (Polynomial.X ^ j, 0) N
      (fun k hk => coeff_zero_of_bound p _ (by omega) hk)
      (fun k hk => coeff_zero_of_bound p _ (by omega) hk)
      (fun k hk => by rw [Polynomial.coeff_X_pow, if_neg (by omega)]) (fun _ _ => rfl)] at this
    rw [show (∑ k ∈ Finset.range N, bar1 p (x.2.coeff k) * (0 : Polynomial (R1 p)).coeff k) = 0 by simp,
        add_zero, Finset.sum_eq_single j] at this
    · rw [Polynomial.coeff_X_pow, if_pos rfl, mul_one] at this
      have := congrArg (bar1 p) this; rwa [bar1_invol, map_zero] at this
    · intro k _ hne; rw [Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · let N := max x.1.natDegree x.2.natDegree + j + 2
    have := h (0, Polynomial.X ^ j)
    rw [innerF_eq_sum_range p x (0, Polynomial.X ^ j) N
      (fun k hk => coeff_zero_of_bound p _ (by omega) hk)
      (fun k hk => coeff_zero_of_bound p _ (by omega) hk)
      (fun _ _ => rfl) (fun k hk => by rw [Polynomial.coeff_X_pow, if_neg (by omega)])] at this
    rw [show (∑ k ∈ Finset.range N, bar1 p (x.1.coeff k) * (0 : Polynomial (R1 p)).coeff k) = 0 by simp,
        zero_add, Finset.sum_eq_single j] at this
    · rw [Polynomial.coeff_X_pow, if_pos rfl, mul_one] at this
      have := congrArg (bar1 p) this; rwa [bar1_invol, map_zero] at this
    · intro k _ hne; rw [Polynomial.coeff_X_pow, if_neg hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma innerF_eq_of_forall {p : ℕ} {a b : F p}
    (h : ∀ v : F p, innerF p a v = innerF p b v) : a = b := by
  have h0 := innerF_nondeg p (a.1 - b.1, a.2 - b.2) (fun v => by
    rw [innerF_subL, h v, sub_self])
  exact F_ext (fun j => sub_eq_zero.mp (by simpa only [Polynomial.coeff_sub, Prod.fst_zero, Polynomial.coeff_zero] using congrArg (fun x : F p => x.1.coeff j) h0))
              (fun j => sub_eq_zero.mp (by simpa only [Polynomial.coeff_sub, Prod.snd_zero, Polynomial.coeff_zero] using congrArg (fun x : F p => x.2.coeff j) h0))


private lemma sum_shift_eq (p : ℕ) (N : ℕ) (u w : ℕ → R1 p) (hw : w N = 0) :
    ∑ j ∈ Finset.range N, (if j = 0 then (0 : R1 p) else u (j - 1)) * w j =
    ∑ j ∈ Finset.range N, u j * w (j + 1) := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp [hw]

private lemma innerF_TOp_skew (p : ℕ) (f g : F p) :
    innerF p (TOp p f) g = -innerF p f (TOp p g) := by
  let M := max (max f.1.natDegree f.2.natDegree) (max g.1.natDegree g.2.natDegree) + 2
  have hf1 : ∀ j, M ≤ j → f.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hf2 : ∀ j, M ≤ j → f.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hg1 : ∀ j, M ≤ j → g.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hg2 : ∀ j, M ≤ j → g.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hTf1 : ∀ j, M + 1 ≤ j → (TOp p f).1.coeff j = 0 := fun j hj => by
    rw [(TOp_coeff p f j).1, hf1 j (by omega), hf2 j (by omega),
      if_neg (by omega), hf2 (j - 1) (by omega)]; simp
  have hTf2 : ∀ j, M + 1 ≤ j → (TOp p f).2.coeff j = 0 := fun j hj => by
    rw [(TOp_coeff p f j).2, hf1 j (by omega), hf1 (j + 1) (by omega),
      hf2 (j + 1) (by omega), if_neg (by omega), hf2 (j - 1) (by omega)]; simp
  have hTg1 : ∀ j, M + 1 ≤ j → (TOp p g).1.coeff j = 0 := fun j hj => by
    rw [(TOp_coeff p g j).1, hg1 j (by omega), hg2 j (by omega),
      if_neg (by omega), hg2 (j - 1) (by omega)]; simp
  have hTg2 : ∀ j, M + 1 ≤ j → (TOp p g).2.coeff j = 0 := fun j hj => by
    rw [(TOp_coeff p g j).2, hg1 j (by omega), hg1 (j + 1) (by omega),
      hg2 (j + 1) (by omega), if_neg (by omega), hg2 (j - 1) (by omega)]; simp
  rw [innerF_eq_sum_range p (TOp p f) g (M + 1) hTf1 hTf2
        (fun j hj => hg1 j (by omega)) (fun j hj => hg2 j (by omega)),
      innerF_eq_sum_range p f (TOp p g) (M + 1)
        (fun j hj => hf1 j (by omega)) (fun j hj => hf2 j (by omega)) hTg1 hTg2]
  have hbar_fp := bar1_fPlus p
  have hbar_fm := bar1_fMinus p
  have hbar_x1 : bar1 p (mon1 p (-1)) = mon1 p 1 := by simp [bar1_mon1]
  have hc00 : bar1 p (mon1 p (-1) * (fPlus p * fMinus p)) = -(mon1 p (-1) * (fPlus p * fMinus p)) := by
    refine eq_of_x_mul ?_
    simp only [map_mul, hbar_x1, hbar_fp, hbar_fm, mul_add, mul_sub, mul_neg, neg_mul, ← mul_assoc,
      mul_comm (fPlus p) (mon1 p (-1)), r1_x_mul_xi, r1_xi_mul_x, one_mul, mul_one]
  have hc01 : bar1 p (mon1 p (-1) * fMinus p) = -fMinus p := by
    refine eq_of_x_mul ?_
    simp only [map_mul, hbar_x1, hbar_fm, mul_neg, neg_mul, ← mul_assoc, r1_x_mul_xi, r1_xi_mul_x, one_mul, mul_one]
  have hc02 : bar1 p (mon1 p (-1) * fPlus p) = fPlus p := by
    refine eq_of_x_mul ?_
    simp only [map_mul, hbar_x1, hbar_fp, ← mul_assoc, r1_x_mul_xi, r1_xi_mul_x, one_mul, mul_one]
  have hL0 : ∀ j, bar1 p ((TOp p f).1.coeff j) * g.1.coeff j =
      -(mon1 p (-1) * (fPlus p * fMinus p)) * (bar1 p (f.1.coeff j) * g.1.coeff j) +
      fMinus p * (bar1 p (f.2.coeff j) * g.1.coeff j) -
      fPlus p * ((if j = 0 then 0 else bar1 p (f.2.coeff (j - 1))) * g.1.coeff j) := by
    intro j; rw [(TOp_coeff p f j).1]
    rw [show mon1 p (-1) * (fPlus p * fMinus p * f.1.coeff j - fMinus p * f.2.coeff j -
          fPlus p * (if j = 0 then 0 else f.2.coeff (j - 1))) =
        (mon1 p (-1) * (fPlus p * fMinus p)) * f.1.coeff j -
        (mon1 p (-1) * fMinus p) * f.2.coeff j -
        (mon1 p (-1) * fPlus p) * (if j = 0 then 0 else f.2.coeff (j - 1)) by ring]
    simp only [map_sub, map_mul, hc00, hc01, hc02, apply_ite (bar1 p), map_zero]; ring
  have hL1 : ∀ j, bar1 p ((TOp p f).2.coeff j) * g.2.coeff j =
      mon1 p (-1) * fMinus p * (bar1 p (f.1.coeff j) * g.2.coeff j) +
      mon1 p (-1) * fPlus p * (bar1 p (f.1.coeff (j + 1)) * g.2.coeff j) -
      bar1 p (f.2.coeff (j + 1)) * g.2.coeff j +
      (if j = 0 then 0 else bar1 p (f.2.coeff (j - 1))) * g.2.coeff j := by
    intro j; rw [(TOp_coeff p f j).2]
    simp only [map_add, map_sub, map_neg, map_mul, hbar_fp, hbar_fm, apply_ite (bar1 p), map_zero]; ring
  have hR0 : ∀ j, bar1 p (f.1.coeff j) * (TOp p g).1.coeff j =
      mon1 p (-1) * (fPlus p * fMinus p) * (bar1 p (f.1.coeff j) * g.1.coeff j) -
      mon1 p (-1) * fMinus p * (bar1 p (f.1.coeff j) * g.2.coeff j) -
      mon1 p (-1) * fPlus p * (bar1 p (f.1.coeff j) * (if j = 0 then 0 else g.2.coeff (j - 1))) := by
    intro j; rw [(TOp_coeff p g j).1]; ring
  have hR1 : ∀ j, bar1 p (f.2.coeff j) * (TOp p g).2.coeff j =
      -fMinus p * (bar1 p (f.2.coeff j) * g.1.coeff j) +
      fPlus p * (bar1 p (f.2.coeff j) * g.1.coeff (j + 1)) -
      bar1 p (f.2.coeff j) * g.2.coeff (j + 1) +
      bar1 p (f.2.coeff j) * (if j = 0 then 0 else g.2.coeff (j - 1)) := by
    intro j; rw [(TOp_coeff p g j).2]; ring
  have hpull : ∀ (c : R1 p) (u : ℕ → R1 p), ∑ j ∈ Finset.range (M + 1), c * u j = c * ∑ j ∈ Finset.range (M + 1), u j :=
    fun c u => (Finset.mul_sum ..).symm
  simp_rw [hL0, hL1, hR0, hR1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hpull]
  rw [sum_shift_eq p (M + 1) (fun j => bar1 p (f.2.coeff j)) (fun j => g.1.coeff j) (hg1 (M + 1) (by omega)),
      sum_shift_eq p (M + 1) (fun j => bar1 p (f.2.coeff j)) (fun j => g.2.coeff j) (hg2 (M + 1) (by omega))]
  have hs1 : ∑ j ∈ Finset.range (M + 1), bar1 p (f.1.coeff j) * (if j = 0 then 0 else g.2.coeff (j - 1)) =
      ∑ j ∈ Finset.range (M + 1), bar1 p (f.1.coeff (j + 1)) * g.2.coeff j := by
    simp_rw [mul_comm (bar1 p (f.1.coeff _))]
    exact sum_shift_eq p (M + 1) (fun j => g.2.coeff j) (fun j => bar1 p (f.1.coeff j))
      (by simp [hf1 (M + 1) (by omega)])
  have hs2 : ∑ j ∈ Finset.range (M + 1), bar1 p (f.2.coeff j) * (if j = 0 then 0 else g.2.coeff (j - 1)) =
      ∑ j ∈ Finset.range (M + 1), bar1 p (f.2.coeff (j + 1)) * g.2.coeff j := by
    simp_rw [mul_comm (bar1 p (f.2.coeff _))]
    exact sum_shift_eq p (M + 1) (fun j => g.2.coeff j) (fun j => bar1 p (f.2.coeff j))
      (by simp [hf2 (M + 1) (by omega)])
  rw [hs1, hs2]; ring

private lemma innerF_NOp_skew (p : ℕ) (f g : F p) :
    innerF p (NOp p f) g = -innerF p f (NOp p g) := by
  let M := max (max f.1.natDegree f.2.natDegree) (max g.1.natDegree g.2.natDegree) + 2
  have hf1 : ∀ j, M ≤ j → f.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hf2 : ∀ j, M ≤ j → f.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hg1 : ∀ j, M ≤ j → g.1.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hg2 : ∀ j, M ≤ j → g.2.coeff j = 0 := fun j hj => coeff_zero_of_bound p _ (by omega) hj
  have hNf1 : ∀ j, M + 1 ≤ j → (NOp p f).1.coeff j = 0 := fun j hj => by
    rw [(NOp_coeff p f j).1, if_neg (by omega), if_neg (by omega),
      hf1 (j - 1) (by omega), hf1 (j + 1) (by omega), hf2 j (by omega), hf2 (j - 1) (by omega)]; simp
  have hNf2 : ∀ j, M + 1 ≤ j → (NOp p f).2.coeff j = 0 := fun j hj => by
    rw [(NOp_coeff p f j).2, hf1 j (by omega), hf1 (j + 1) (by omega), hf2 j (by omega)]; simp
  have hNg1 : ∀ j, M + 1 ≤ j → (NOp p g).1.coeff j = 0 := fun j hj => by
    rw [(NOp_coeff p g j).1, if_neg (by omega), if_neg (by omega),
      hg1 (j - 1) (by omega), hg1 (j + 1) (by omega), hg2 j (by omega), hg2 (j - 1) (by omega)]; simp
  have hNg2 : ∀ j, M + 1 ≤ j → (NOp p g).2.coeff j = 0 := fun j hj => by
    rw [(NOp_coeff p g j).2, hg1 j (by omega), hg1 (j + 1) (by omega), hg2 j (by omega)]; simp
  rw [innerF_eq_sum_range p (NOp p f) g (M + 1) hNf1 hNf2
        (fun j hj => hg1 j (by omega)) (fun j hj => hg2 j (by omega)),
      innerF_eq_sum_range p f (NOp p g) (M + 1)
        (fun j hj => hf1 j (by omega)) (fun j hj => hf2 j (by omega)) hNg1 hNg2]
  have hbar_fp := bar1_fPlus p
  have hbar_fm := bar1_fMinus p
  have hbar_x1 : bar1 p (mon1 p (-1)) = mon1 p 1 := by simp [bar1_mon1]
  have hc00 : bar1 p (mon1 p (-1) * (fPlus p * fMinus p)) = -(mon1 p (-1) * (fPlus p * fMinus p)) := by
    refine eq_of_x_mul ?_
    simp only [map_mul, hbar_x1, hbar_fp, hbar_fm, mul_add, mul_sub, mul_neg, neg_mul, ← mul_assoc,
      mul_comm (fPlus p) (mon1 p (-1)), r1_x_mul_xi, r1_xi_mul_x, one_mul, mul_one]
  have hc01 : bar1 p (mon1 p (-1) * fMinus p) = -fMinus p := by
    refine eq_of_x_mul ?_
    simp only [map_mul, hbar_x1, hbar_fm, mul_neg, neg_mul, ← mul_assoc, r1_x_mul_xi, r1_xi_mul_x, one_mul, mul_one]
  have hc02 : bar1 p (mon1 p (-1) * fPlus p) = fPlus p := by
    refine eq_of_x_mul ?_
    simp only [map_mul, hbar_x1, hbar_fp, ← mul_assoc, r1_x_mul_xi, r1_xi_mul_x, one_mul, mul_one]
  have hL0 : ∀ j, bar1 p ((NOp p f).1.coeff j) * g.1.coeff j =
      (if j = 0 then 0 else bar1 p (f.1.coeff (j - 1))) * g.1.coeff j -
      bar1 p (f.1.coeff (j + 1)) * g.1.coeff j -
      fMinus p * (bar1 p (f.2.coeff j) * g.1.coeff j) +
      fPlus p * ((if j = 0 then 0 else bar1 p (f.2.coeff (j - 1))) * g.1.coeff j) := by
    intro j; rw [(NOp_coeff p f j).1]
    rw [show mon1 p (-1) * (fMinus p * f.2.coeff j + fPlus p * (if j = 0 then 0 else f.2.coeff (j - 1))) =
        (mon1 p (-1) * fMinus p) * f.2.coeff j +
        (mon1 p (-1) * fPlus p) * (if j = 0 then 0 else f.2.coeff (j - 1)) by ring]
    simp only [map_add, map_sub, map_mul, hc01, hc02, apply_ite (bar1 p), map_zero]; ring
  have hL1 : ∀ j, bar1 p ((NOp p f).2.coeff j) * g.2.coeff j =
      -(mon1 p (-1) * fMinus p) * (bar1 p (f.1.coeff j) * g.2.coeff j) -
      mon1 p (-1) * fPlus p * (bar1 p (f.1.coeff (j + 1)) * g.2.coeff j) -
      mon1 p (-1) * (fPlus p * fMinus p) * (bar1 p (f.2.coeff j) * g.2.coeff j) := by
    intro j; rw [(NOp_coeff p f j).2]
    rw [show mon1 p (-1) * (fPlus p * fMinus p * f.2.coeff j) =
        (mon1 p (-1) * (fPlus p * fMinus p)) * f.2.coeff j by ring]
    simp only [map_add, map_sub, map_mul, hbar_fp, hbar_fm, hc00]; ring
  have hR0 : ∀ j, bar1 p (f.1.coeff j) * (NOp p g).1.coeff j =
      bar1 p (f.1.coeff j) * (if j = 0 then 0 else g.1.coeff (j - 1)) -
      bar1 p (f.1.coeff j) * g.1.coeff (j + 1) +
      mon1 p (-1) * fMinus p * (bar1 p (f.1.coeff j) * g.2.coeff j) +
      mon1 p (-1) * fPlus p * (bar1 p (f.1.coeff j) * (if j = 0 then 0 else g.2.coeff (j - 1))) := by
    intro j; rw [(NOp_coeff p g j).1]; ring
  have hR1 : ∀ j, bar1 p (f.2.coeff j) * (NOp p g).2.coeff j =
      fMinus p * (bar1 p (f.2.coeff j) * g.1.coeff j) -
      fPlus p * (bar1 p (f.2.coeff j) * g.1.coeff (j + 1)) +
      mon1 p (-1) * (fPlus p * fMinus p) * (bar1 p (f.2.coeff j) * g.2.coeff j) := by
    intro j; rw [(NOp_coeff p g j).2]; ring
  have hpull : ∀ (c : R1 p) (u : ℕ → R1 p), ∑ j ∈ Finset.range (M + 1), c * u j = c * ∑ j ∈ Finset.range (M + 1), u j :=
    fun c u => (Finset.mul_sum ..).symm
  simp_rw [hL0, hL1, hR0, hR1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hpull]
  rw [sum_shift_eq p (M + 1) (fun j => bar1 p (f.1.coeff j)) (fun j => g.1.coeff j) (hg1 (M + 1) (by omega)),
      sum_shift_eq p (M + 1) (fun j => bar1 p (f.2.coeff j)) (fun j => g.1.coeff j) (hg1 (M + 1) (by omega))]
  have hs1 : ∑ j ∈ Finset.range (M + 1), bar1 p (f.1.coeff j) * (if j = 0 then 0 else g.1.coeff (j - 1)) =
      ∑ j ∈ Finset.range (M + 1), bar1 p (f.1.coeff (j + 1)) * g.1.coeff j := by
    simp_rw [mul_comm (bar1 p (f.1.coeff _))]
    exact sum_shift_eq p (M + 1) (fun j => g.1.coeff j) (fun j => bar1 p (f.1.coeff j))
      (by simp [hf1 (M + 1) (by omega)])
  have hs2 : ∑ j ∈ Finset.range (M + 1), bar1 p (f.1.coeff j) * (if j = 0 then 0 else g.2.coeff (j - 1)) =
      ∑ j ∈ Finset.range (M + 1), bar1 p (f.1.coeff (j + 1)) * g.2.coeff j := by
    simp_rw [mul_comm (bar1 p (f.1.coeff _))]
    exact sum_shift_eq p (M + 1) (fun j => g.2.coeff j) (fun j => bar1 p (f.1.coeff j))
      (by simp [hf1 (M + 1) (by omega)])
  rw [hs1, hs2]; ring

/-! ### Linearity helpers for TOp, NOp, AOp, AInvOp, AStarOp, AStarInvOp -/

private lemma TOp_smul (p : ℕ) (c : ZMod p) (u : F p) :
    TOp p (c • u.1, c • u.2) = (c • (TOp p u).1, c • (TOp p u).2) := by
  have hs : ∀ (q : Polynomial (R1 p)) (j : ℕ), (c • q).coeff j = algebraMap (ZMod p) (R1 p) c * q.coeff j :=
    fun q j => by rw [Polynomial.coeff_smul, Algebra.smul_def]
  exact F_ext
    (fun j => by
      rw [(TOp_coeff p (c • u.1, c • u.2) j).1, hs (TOp p u).1 j, (TOp_coeff p u j).1]
      simp only [hs]; split_ifs <;> ring)
    (fun j => by
      rw [(TOp_coeff p (c • u.1, c • u.2) j).2, hs (TOp p u).2 j, (TOp_coeff p u j).2]
      simp only [hs]; split_ifs <;> ring)

private lemma TOp_add (p : ℕ) (u v : F p) :
    TOp p (u.1 + v.1, u.2 + v.2) = ((TOp p u).1 + (TOp p v).1, (TOp p u).2 + (TOp p v).2) :=
  F_ext (fun j => by
    rw [Polynomial.coeff_add, (TOp_coeff p u j).1, (TOp_coeff p v j).1, (TOp_coeff p _ j).1]
    simp only [Polynomial.coeff_add]; split_ifs <;> ring)
  (fun j => by
    rw [Polynomial.coeff_add, (TOp_coeff p u j).2, (TOp_coeff p v j).2, (TOp_coeff p _ j).2]
    simp only [Polynomial.coeff_add]; split_ifs <;> ring)

private lemma TOp_neg (p : ℕ) (u : F p) :
    TOp p (-u.1, -u.2) = (-(TOp p u).1, -(TOp p u).2) :=
  F_ext (fun j => by
    rw [Polynomial.coeff_neg, (TOp_coeff p u j).1, (TOp_coeff p _ j).1]
    simp only [Polynomial.coeff_neg]; split_ifs <;> ring)
  (fun j => by
    rw [Polynomial.coeff_neg, (TOp_coeff p u j).2, (TOp_coeff p _ j).2]
    simp only [Polynomial.coeff_neg]; split_ifs <;> ring)

private lemma TOp_C (p : ℕ) (c : R1 p) (u : F p) :
    TOp p (Polynomial.C c * u.1, Polynomial.C c * u.2) =
      (Polynomial.C c * (TOp p u).1, Polynomial.C c * (TOp p u).2) :=
  F_ext (fun j => by
    rw [Polynomial.coeff_C_mul, (TOp_coeff p u j).1, (TOp_coeff p _ j).1]
    simp only [Polynomial.coeff_C_mul]; split_ifs <;> ring)
  (fun j => by
    rw [Polynomial.coeff_C_mul, (TOp_coeff p u j).2, (TOp_coeff p _ j).2]
    simp only [Polynomial.coeff_C_mul]; split_ifs <;> ring)

private lemma NOp_add (p : ℕ) (u v : F p) :
    NOp p (u.1 + v.1, u.2 + v.2) = ((NOp p u).1 + (NOp p v).1, (NOp p u).2 + (NOp p v).2) :=
  F_ext (fun j => by
    rw [Polynomial.coeff_add, (NOp_coeff p u j).1, (NOp_coeff p v j).1, (NOp_coeff p _ j).1]
    simp only [Polynomial.coeff_add]; split_ifs <;> ring)
  (fun j => by
    rw [Polynomial.coeff_add, (NOp_coeff p u j).2, (NOp_coeff p v j).2, (NOp_coeff p _ j).2]
    simp only [Polynomial.coeff_add]; ring)

private lemma NOp_neg (p : ℕ) (u : F p) :
    NOp p (-u.1, -u.2) = (-(NOp p u).1, -(NOp p u).2) :=
  F_ext (fun j => by
    rw [Polynomial.coeff_neg, (NOp_coeff p u j).1, (NOp_coeff p _ j).1]
    simp only [Polynomial.coeff_neg]; split_ifs <;> ring)
  (fun j => by
    rw [Polynomial.coeff_neg, (NOp_coeff p u j).2, (NOp_coeff p _ j).2]
    simp only [Polynomial.coeff_neg]; ring)

private lemma NOp_smul (p : ℕ) (c : ZMod p) (u : F p) :
    NOp p (c • u.1, c • u.2) = (c • (NOp p u).1, c • (NOp p u).2) := by
  have hs : ∀ (q : Polynomial (R1 p)) (j : ℕ), (c • q).coeff j = algebraMap (ZMod p) (R1 p) c * q.coeff j :=
    fun q j => by rw [Polynomial.coeff_smul, Algebra.smul_def]
  exact F_ext
    (fun j => by
      rw [(NOp_coeff p (c • u.1, c • u.2) j).1, hs (NOp p u).1 j, (NOp_coeff p u j).1]
      simp only [hs]; split_ifs <;> ring)
    (fun j => by
      rw [(NOp_coeff p (c • u.1, c • u.2) j).2, hs (NOp p u).2 j, (NOp_coeff p u j).2]
      simp only [hs]; ring)

private lemma NOp_C (p : ℕ) (c : R1 p) (u : F p) :
    NOp p (Polynomial.C c * u.1, Polynomial.C c * u.2) =
      (Polynomial.C c * (NOp p u).1, Polynomial.C c * (NOp p u).2) :=
  F_ext (fun j => by
    rw [Polynomial.coeff_C_mul, (NOp_coeff p u j).1, (NOp_coeff p _ j).1]
    simp only [Polynomial.coeff_C_mul]; split_ifs <;> ring)
  (fun j => by
    rw [Polynomial.coeff_C_mul, (NOp_coeff p u j).2, (NOp_coeff p _ j).2]
    simp only [Polynomial.coeff_C_mul]; ring)

private lemma cancel_x {R : Type*} [CommRing R] {x xi : R} (hx : x * xi = 1) {a b : R}
    (h : x * a = x * b) : a = b := by
  have := congrArg (xi * ·) h
  simpa only [← mul_assoc, mul_comm xi x, hx, one_mul] using this

private lemma alg_x2_T0 {R : Type*} [CommRing R] {x xi : R} (hx : x * xi = 1)
    (a0 b0 a1 b1 am1 bm1 : R) :
    x * (x * (xi * ((1 + x) * (1 - x) * (a0 + xi * b0) - (1 - x) * (a1 + xi * b1) - (1 + x) * (am1 + xi * bm1)))) =
    (1 + x) * (1 - x) * (x * a0 + b0) - (1 - x) * (x * a1 + b1) - (1 + x) * (x * am1 + bm1) := by
  have hp : ∀ a b : R, x * (x * (xi * (a + xi * b))) = x * a + b := fun a b => by
    calc x * (x * (xi * (a + xi * b)))
      _ = (x * xi) * (x * a + (x * xi) * b) := by ring
      _ = x * a + b := by rw [hx, one_mul, one_mul]
  calc x * (x * (xi * ((1 + x) * (1 - x) * (a0 + xi * b0) - (1 - x) * (a1 + xi * b1) - (1 + x) * (am1 + xi * bm1))))
    _ = (1 + x) * (1 - x) * (x * (x * (xi * (a0 + xi * b0)))) -
        (1 - x) * (x * (x * (xi * (a1 + xi * b1)))) -
        (1 + x) * (x * (x * (xi * (am1 + xi * bm1)))) := by ring
    _ = (1 + x) * (1 - x) * (x * a0 + b0) - (1 - x) * (x * a1 + b1) - (1 + x) * (x * am1 + bm1) := by
        rw [hp, hp, hp]

private lemma alg_x_T1 {R : Type*} [CommRing R] {x xi : R} (hx : x * xi = 1)
    (a0 b0 a1 b1 q1 qm1 : R) :
    x * (-(1 - x) * (a0 + xi * b0) + (1 + x) * (a1 + xi * b1) - q1 + qm1) =
    -(1 - x) * (x * a0 + b0) + (1 + x) * (x * a1 + b1) - x * q1 + x * qm1 := by
  linear_combination (-(1 - x) * b0 + (1 + x) * b1) * hx

private lemma alg_x2_N0 {R : Type*} [CommRing R] {x xi : R} (hx : x * xi = 1)
    (am1 bm1 a1 b1 c0 cm1 : R) :
    x * (x * ((am1 + xi * bm1) - (a1 + xi * b1) + xi * ((1 - x) * c0 + (1 + x) * cm1))) =
    x * (x * am1 + bm1) - x * (x * a1 + b1) + x * ((1 - x) * c0 + (1 + x) * cm1) := by
  linear_combination (x * bm1 - x * b1 + x * ((1 - x) * c0 + (1 + x) * cm1)) * hx

private lemma alg_x2_N1 {R : Type*} [CommRing R] {x xi : R} (hx : x * xi = 1)
    (am1 bm1 a1 b1 c0 : R) :
    x * (x * ((1 - x) * (am1 + xi * bm1) - (1 + x) * (a1 + xi * b1) + xi * ((1 + x) * (1 - x) * c0))) =
    (1 - x) * x * (x * am1 + bm1) - (1 + x) * x * (x * a1 + b1) + x * ((1 + x) * (1 - x) * c0) := by
  linear_combination ((1 - x) * x * bm1 - (1 + x) * x * b1 + x * ((1 + x) * (1 - x) * c0)) * hx

private lemma alg_TR_f0 {R : Type*} [CommRing R] (x xi r u1 v0 : R) (hx : x * xi = 1) :
    (xi * (((1 + x) * (1 - x) * (((0 - u1) + (xi * (((1 - x) * v0) + ((1 + x) * 0)))) + ((1 + x) * r))) - ((1 - x) * ((((1 - x) * ((1 - x) * r)) - ((1 + x) * u1)) + (xi * (((1 + x) * (1 - x)) * v0)))) - ((1 + x) * 0))) = (4 * ((1 - x) * r)) := by
  refine cancel_x hx (cancel_x hx ?_)
  have h := alg_x2_T0 hx ((0 - u1) + (1 + x) * r) ((1 - x) * v0 + (1 + x) * 0)
    ((1 - x) * ((1 - x) * r) - (1 + x) * u1) ((1 + x) * (1 - x) * v0) 0 0
  have heq : (xi * (((1 + x) * (1 - x) * (((0 - u1) + (xi * (((1 - x) * v0) + ((1 + x) * 0)))) + ((1 + x) * r))) - ((1 - x) * ((((1 - x) * ((1 - x) * r)) - ((1 + x) * u1)) + (xi * (((1 + x) * (1 - x)) * v0)))) - ((1 + x) * 0))) =
    xi * ((1 + x) * (1 - x) * (((0 - u1) + (1 + x) * r) + xi * ((1 - x) * v0 + (1 + x) * 0)) - (1 - x) * (((1 - x) * ((1 - x) * r) - (1 + x) * u1) + xi * ((1 + x) * (1 - x) * v0)) - (1 + x) * (0 + xi * 0)) := by ring
  rw [heq, h]; ring

private lemma alg_TR_f1 {R : Type*} [CommRing R] (x xi r u1 u2 v0 v1 : R) (hx : x * xi = 1) :
    (xi * (((1 + x) * (1 - x) * ((((1 - x) * r) - u2) + (xi * (((1 - x) * v1) + ((1 + x) * v0))))) - ((1 - x) * ((((1 - x) * u1) - ((1 + x) * u2)) + (xi * (((1 + x) * (1 - x)) * v1)))) - ((1 + x) * ((((1 - x) * ((1 - x) * r)) - ((1 + x) * u1)) + (xi * (((1 + x) * (1 - x)) * v0)))))) = (4 * u1) := by
  refine cancel_x hx (cancel_x hx ?_)
  have h := alg_x2_T0 hx ((1 - x) * r - u2) ((1 - x) * v1 + (1 + x) * v0)
    ((1 - x) * u1 - (1 + x) * u2) ((1 + x) * (1 - x) * v1)
    ((1 - x) * ((1 - x) * r) - (1 + x) * u1) ((1 + x) * (1 - x) * v0)
  have heq : (xi * (((1 + x) * (1 - x) * ((((1 - x) * r) - u2) + (xi * (((1 - x) * v1) + ((1 + x) * v0))))) - ((1 - x) * ((((1 - x) * u1) - ((1 + x) * u2)) + (xi * (((1 + x) * (1 - x)) * v1)))) - ((1 + x) * ((((1 - x) * ((1 - x) * r)) - ((1 + x) * u1)) + (xi * (((1 + x) * (1 - x)) * v0)))))) =
    xi * ((1 + x) * (1 - x) * (((1 - x) * r - u2) + xi * ((1 - x) * v1 + (1 + x) * v0)) - (1 - x) * (((1 - x) * u1 - (1 + x) * u2) + xi * ((1 + x) * (1 - x) * v1)) - (1 + x) * (((1 - x) * ((1 - x) * r) - (1 + x) * u1) + xi * ((1 + x) * (1 - x) * v0))) := by ring
  rw [heq, h]; ring

private lemma alg_TR_fk {R : Type*} [CommRing R] (x xi u1 u2 u3 v0 v1 v2 : R) (hx : x * xi = 1) :
    (xi * (((1 + x) * (1 - x) * ((u1 - u3) + (xi * (((1 - x) * v2) + ((1 + x) * v1))))) - ((1 - x) * ((((1 - x) * u2) - ((1 + x) * u3)) + (xi * (((1 + x) * (1 - x)) * v2)))) - ((1 + x) * ((((1 - x) * u1) - ((1 + x) * u2)) + (xi * (((1 + x) * (1 - x)) * v1)))))) = (4 * u2) := by
  refine cancel_x hx (cancel_x hx ?_)
  have h := alg_x2_T0 hx (u1 - u3) ((1 - x) * v2 + (1 + x) * v1)
    ((1 - x) * u2 - (1 + x) * u3) ((1 + x) * (1 - x) * v2)
    ((1 - x) * u1 - (1 + x) * u2) ((1 + x) * (1 - x) * v1)
  have heq : (xi * (((1 + x) * (1 - x) * ((u1 - u3) + (xi * (((1 - x) * v2) + ((1 + x) * v1))))) - ((1 - x) * ((((1 - x) * u2) - ((1 + x) * u3)) + (xi * (((1 + x) * (1 - x)) * v2)))) - ((1 + x) * ((((1 - x) * u1) - ((1 + x) * u2)) + (xi * (((1 + x) * (1 - x)) * v1)))))) =
    xi * ((1 + x) * (1 - x) * ((u1 - u3) + xi * ((1 - x) * v2 + (1 + x) * v1)) - (1 - x) * (((1 - x) * u2 - (1 + x) * u3) + xi * ((1 + x) * (1 - x) * v2)) - (1 + x) * (((1 - x) * u1 - (1 + x) * u2) + xi * ((1 + x) * (1 - x) * v1))) := by ring
  rw [heq, h]; ring

private lemma alg_TR_s0 {R : Type*} [CommRing R] (x xi r u1 u2 v0 v1 : R) (hx : x * xi = 1) :
    (((-(1 - x) * (((0 - u1) + (xi * (((1 - x) * v0) + ((1 + x) * 0)))) + ((1 + x) * r))) + ((1 + x) * ((((1 - x) * r) - u2) + (xi * (((1 - x) * v1) + ((1 + x) * v0)))))) - ((((1 - x) * u1) - ((1 + x) * u2)) + (xi * (((1 + x) * (1 - x)) * v1)))) + 0 = (4 * v0) := by
  refine cancel_x hx ?_
  have h := alg_x_T1 hx ((0 - u1) + (1 + x) * r) ((1 - x) * v0 + (1 + x) * 0)
    ((1 - x) * r - u2) ((1 - x) * v1 + (1 + x) * v0)
    ((1 - x) * u1 - (1 + x) * u2 + xi * ((1 + x) * (1 - x) * v1)) 0
  have heq : (((-(1 - x) * (((0 - u1) + (xi * (((1 - x) * v0) + ((1 + x) * 0)))) + ((1 + x) * r))) + ((1 + x) * ((((1 - x) * r) - u2) + (xi * (((1 - x) * v1) + ((1 + x) * v0)))))) - ((((1 - x) * u1) - ((1 + x) * u2)) + (xi * (((1 + x) * (1 - x)) * v1)))) + 0 =
    -(1 - x) * (((0 - u1) + (1 + x) * r) + xi * ((1 - x) * v0 + (1 + x) * 0)) + (1 + x) * (((1 - x) * r - u2) + xi * ((1 - x) * v1 + (1 + x) * v0)) - ((1 - x) * u1 - (1 + x) * u2 + xi * ((1 + x) * (1 - x) * v1)) + 0 := by ring
  rw [heq, h]
  linear_combination (-((1 + x) * (1 - x) * v1)) * hx

private lemma alg_TR_s1 {R : Type*} [CommRing R] (x xi r u1 u2 u3 v0 v1 v2 : R) (hx : x * xi = 1) :
    (((-(1 - x) * ((((1 - x) * r) - u2) + (xi * (((1 - x) * v1) + ((1 + x) * v0))))) + ((1 + x) * ((u1 - u3) + (xi * (((1 - x) * v2) + ((1 + x) * v1)))))) - ((((1 - x) * u2) - ((1 + x) * u3)) + (xi * (((1 + x) * (1 - x)) * v2)))) + ((((1 - x) * ((1 - x) * r)) - ((1 + x) * u1)) + (xi * (((1 + x) * (1 - x)) * v0))) = (4 * v1) := by
  refine cancel_x hx ?_
  have h := alg_x_T1 hx ((1 - x) * r - u2) ((1 - x) * v1 + (1 + x) * v0)
    (u1 - u3) ((1 - x) * v2 + (1 + x) * v1)
    ((1 - x) * u2 - (1 + x) * u3 + xi * ((1 + x) * (1 - x) * v2))
    ((1 - x) * ((1 - x) * r) - (1 + x) * u1 + xi * ((1 + x) * (1 - x) * v0))
  have heq : (((-(1 - x) * ((((1 - x) * r) - u2) + (xi * (((1 - x) * v1) + ((1 + x) * v0))))) + ((1 + x) * ((u1 - u3) + (xi * (((1 - x) * v2) + ((1 + x) * v1)))))) - ((((1 - x) * u2) - ((1 + x) * u3)) + (xi * (((1 + x) * (1 - x)) * v2)))) + ((((1 - x) * ((1 - x) * r)) - ((1 + x) * u1)) + (xi * (((1 + x) * (1 - x)) * v0))) =
    -(1 - x) * (((1 - x) * r - u2) + xi * ((1 - x) * v1 + (1 + x) * v0)) + (1 + x) * ((u1 - u3) + xi * ((1 - x) * v2 + (1 + x) * v1)) - ((1 - x) * u2 - (1 + x) * u3 + xi * ((1 + x) * (1 - x) * v2)) + ((1 - x) * ((1 - x) * r) - (1 + x) * u1 + xi * ((1 + x) * (1 - x) * v0)) := by ring
  rw [heq, h]
  linear_combination ((1 + x) * (1 - x) * v0 - (1 + x) * (1 - x) * v2) * hx

private lemma alg_TR_sk {R : Type*} [CommRing R] (x xi u1 u2 u3 u4 v1 v2 v3 : R) (hx : x * xi = 1) :
    (((-(1 - x) * ((u1 - u3) + (xi * (((1 - x) * v2) + ((1 + x) * v1))))) + ((1 + x) * ((u2 - u4) + (xi * (((1 - x) * v3) + ((1 + x) * v2)))))) - ((((1 - x) * u3) - ((1 + x) * u4)) + (xi * (((1 + x) * (1 - x)) * v3)))) + ((((1 - x) * u1) - ((1 + x) * u2)) + (xi * (((1 + x) * (1 - x)) * v1))) = (4 * v2) := by
  refine cancel_x hx ?_
  have h := alg_x_T1 hx (u1 - u3) ((1 - x) * v2 + (1 + x) * v1)
    (u2 - u4) ((1 - x) * v3 + (1 + x) * v2)
    ((1 - x) * u3 - (1 + x) * u4 + xi * ((1 + x) * (1 - x) * v3))
    ((1 - x) * u1 - (1 + x) * u2 + xi * ((1 + x) * (1 - x) * v1))
  have heq : (((-(1 - x) * ((u1 - u3) + (xi * (((1 - x) * v2) + ((1 + x) * v1))))) + ((1 + x) * ((u2 - u4) + (xi * (((1 - x) * v3) + ((1 + x) * v2)))))) - ((((1 - x) * u3) - ((1 + x) * u4)) + (xi * (((1 + x) * (1 - x)) * v3)))) + ((((1 - x) * u1) - ((1 + x) * u2)) + (xi * (((1 + x) * (1 - x)) * v1))) =
    -(1 - x) * ((u1 - u3) + xi * ((1 - x) * v2 + (1 + x) * v1)) + (1 + x) * ((u2 - u4) + xi * ((1 - x) * v3 + (1 + x) * v2)) - ((1 - x) * u3 - (1 + x) * u4 + xi * ((1 + x) * (1 - x) * v3)) + ((1 - x) * u1 - (1 + x) * u2 + xi * ((1 + x) * (1 - x) * v1)) := by ring
  rw [heq, h]
  linear_combination ((1 + x) * (1 - x) * v1 - (1 + x) * (1 - x) * v3) * hx

private lemma alg_AA_f0 {R : Type*} [CommRing R] (x xi u0 u1 v0 v1 : R) (hx : x * xi = 1) :
    (((0 - (xi * (((1 + x) * (1 - x) * u1) - ((1 - x) * v1) - ((1 + x) * v0)))) + (xi * (((1 - x) * ((((-(1 - x) * u0) + ((1 + x) * u1)) - v1) + 0)) + ((1 + x) * 0)))) + ((xi * (((1 + x) * u0) - v0)) * (1 + x))) = (4 * u0) := by
  refine cancel_x hx (cancel_x hx ?_)
  have h := alg_x2_N0 hx 0 0 0 ((1 + x) * (1 - x) * u1 - (1 - x) * v1 - (1 + x) * v0)
    (-(1 - x) * u0 + (1 + x) * u1 - v1) 0
  have heq : x * (x * (((0 - (xi * (((1 + x) * (1 - x) * u1) - ((1 - x) * v1) - ((1 + x) * v0)))) + (xi * (((1 - x) * ((((-(1 - x) * u0) + ((1 + x) * u1)) - v1) + 0)) + ((1 + x) * 0)))) + ((xi * (((1 + x) * u0) - v0)) * (1 + x)))) = x * (x * ((0 + xi * 0) - (0 + xi * ((1 + x) * (1 - x) * u1 - (1 - x) * v1 - (1 + x) * v0)) + xi * ((1 - x) * (-(1 - x) * u0 + (1 + x) * u1 - v1) + (1 + x) * 0))) + (x * xi) * (x * (((1 + x) * u0 - v0) * (1 + x))) := by ring
  rw [heq, h, hx, one_mul]; ring

private lemma alg_AA_f1 {R : Type*} [CommRing R] (x xi u0 u1 u2 v0 v1 v2 : R) (hx : x * xi = 1) :
    ((((xi * (((1 + x) * u0) - v0)) - (xi * (((1 + x) * (1 - x) * u2) - ((1 - x) * v2) - ((1 + x) * v1)))) + (xi * (((1 - x) * ((((-(1 - x) * u1) + ((1 + x) * u2)) - v2) + v0)) + ((1 + x) * ((((-(1 - x) * u0) + ((1 + x) * u1)) - v1) + 0))))) + ((xi * (((1 + x) * u0) - v0)) * (-x))) = (4 * u1) := by
  refine cancel_x hx (cancel_x hx ?_)
  have h := alg_x2_N0 hx 0 ((1 + x) * u0 - v0) 0 ((1 + x) * (1 - x) * u2 - (1 - x) * v2 - (1 + x) * v1)
    (-(1 - x) * u1 + (1 + x) * u2 - v2 + v0) (-(1 - x) * u0 + (1 + x) * u1 - v1)
  have heq : x * (x * ((((xi * (((1 + x) * u0) - v0)) - (xi * (((1 + x) * (1 - x) * u2) - ((1 - x) * v2) - ((1 + x) * v1)))) + (xi * (((1 - x) * ((((-(1 - x) * u1) + ((1 + x) * u2)) - v2) + v0)) + ((1 + x) * ((((-(1 - x) * u0) + ((1 + x) * u1)) - v1) + 0))))) + ((xi * (((1 + x) * u0) - v0)) * (-x)))) = x * (x * ((0 + xi * ((1 + x) * u0 - v0)) - (0 + xi * ((1 + x) * (1 - x) * u2 - (1 - x) * v2 - (1 + x) * v1)) + xi * ((1 - x) * (-(1 - x) * u1 + (1 + x) * u2 - v2 + v0) + (1 + x) * (-(1 - x) * u0 + (1 + x) * u1 - v1)))) + (x * xi) * (x * (((1 + x) * u0 - v0) * (-x))) := by ring
  rw [heq, h, hx, one_mul]; ring

private lemma alg_AA_fk {R : Type*} [CommRing R] (x xi u1 u2 u3 v0 v1 v2 v3 : R) (hx : x * xi = 1) :
    (((xi * (((1 + x) * (1 - x) * u1) - ((1 - x) * v1) - ((1 + x) * v0))) - (xi * (((1 + x) * (1 - x) * u3) - ((1 - x) * v3) - ((1 + x) * v2)))) + (xi * (((1 - x) * ((((-(1 - x) * u2) + ((1 + x) * u3)) - v3) + v1)) + ((1 + x) * ((((-(1 - x) * u1) + ((1 + x) * u2)) - v2) + v0))))) = (4 * u2) := by
  refine cancel_x hx (cancel_x hx ?_)
  have h := alg_x2_N0 hx 0 ((1 + x) * (1 - x) * u1 - (1 - x) * v1 - (1 + x) * v0)
    0 ((1 + x) * (1 - x) * u3 - (1 - x) * v3 - (1 + x) * v2)
    (-(1 - x) * u2 + (1 + x) * u3 - v3 + v1) (-(1 - x) * u1 + (1 + x) * u2 - v2 + v0)
  have heq : x * (x * (((xi * (((1 + x) * (1 - x) * u1) - ((1 - x) * v1) - ((1 + x) * v0))) - (xi * (((1 + x) * (1 - x) * u3) - ((1 - x) * v3) - ((1 + x) * v2)))) + (xi * (((1 - x) * ((((-(1 - x) * u2) + ((1 + x) * u3)) - v3) + v1)) + ((1 + x) * ((((-(1 - x) * u1) + ((1 + x) * u2)) - v2) + v0)))))) = x * (x * ((0 + xi * ((1 + x) * (1 - x) * u1 - (1 - x) * v1 - (1 + x) * v0)) - (0 + xi * ((1 + x) * (1 - x) * u3 - (1 - x) * v3 - (1 + x) * v2)) + xi * ((1 - x) * (-(1 - x) * u2 + (1 + x) * u3 - v3 + v1) + (1 + x) * (-(1 - x) * u1 + (1 + x) * u2 - v2 + v0)))) := by ring
  rw [heq, h]; ring

private lemma alg_AA_s0 {R : Type*} [CommRing R] (x xi u0 u1 v0 v1 : R) (hx : x * xi = 1) :
    (((((1 - x) * (xi * (((1 + x) * u0) - v0))) - ((1 + x) * (xi * (((1 + x) * (1 - x) * u1) - ((1 - x) * v1) - ((1 + x) * v0))))) + (xi * (((1 + x) * (1 - x)) * ((((-(1 - x) * u0) + ((1 + x) * u1)) - v1) + 0)))) + ((xi * (((1 + x) * u0) - v0)) * ((-x) * (1 - x)))) = (4 * v0) := by
  refine cancel_x hx (cancel_x hx ?_)
  have h := alg_x2_N1 hx 0 ((1 + x) * u0 - v0) 0 ((1 + x) * (1 - x) * u1 - (1 - x) * v1 - (1 + x) * v0)
    (-(1 - x) * u0 + (1 + x) * u1 - v1)
  have heq : x * (x * (((((1 - x) * (xi * (((1 + x) * u0) - v0))) - ((1 + x) * (xi * (((1 + x) * (1 - x) * u1) - ((1 - x) * v1) - ((1 + x) * v0))))) + (xi * (((1 + x) * (1 - x)) * ((((-(1 - x) * u0) + ((1 + x) * u1)) - v1) + 0)))) + ((xi * (((1 + x) * u0) - v0)) * ((-x) * (1 - x))))) = x * (x * ((1 - x) * (0 + xi * ((1 + x) * u0 - v0)) - (1 + x) * (0 + xi * ((1 + x) * (1 - x) * u1 - (1 - x) * v1 - (1 + x) * v0)) + xi * ((1 + x) * (1 - x) * (-(1 - x) * u0 + (1 + x) * u1 - v1)))) + (x * xi) * (x * (((1 + x) * u0 - v0) * ((-x) * (1 - x)))) := by ring
  rw [heq, h, hx, one_mul]; ring

private lemma alg_AA_sk {R : Type*} [CommRing R] (x xi u1 u2 v0 v1 v2 : R) (hx : x * xi = 1) :
    ((((1 - x) * (xi * (((1 + x) * (1 - x) * u1) - ((1 - x) * v1) - ((1 + x) * v0)))) - ((1 + x) * (xi * (((1 + x) * (1 - x) * u2) - ((1 - x) * v2) - ((1 + x) * v1))))) + (xi * (((1 + x) * (1 - x)) * ((((-(1 - x) * u1) + ((1 + x) * u2)) - v2) + v0)))) = (4 * v1) := by
  refine cancel_x hx (cancel_x hx ?_)
  have h := alg_x2_N1 hx 0 ((1 + x) * (1 - x) * u1 - (1 - x) * v1 - (1 + x) * v0)
    0 ((1 + x) * (1 - x) * u2 - (1 - x) * v2 - (1 + x) * v1)
    (-(1 - x) * u1 + (1 + x) * u2 - v2 + v0)
  have heq : x * (x * ((((1 - x) * (xi * (((1 + x) * (1 - x) * u1) - ((1 - x) * v1) - ((1 + x) * v0)))) - ((1 + x) * (xi * (((1 + x) * (1 - x) * u2) - ((1 - x) * v2) - ((1 + x) * v1))))) + (xi * (((1 + x) * (1 - x)) * ((((-(1 - x) * u1) + ((1 + x) * u2)) - v2) + v0))))) = x * (x * ((1 - x) * (0 + xi * ((1 + x) * (1 - x) * u1 - (1 - x) * v1 - (1 + x) * v0)) - (1 + x) * (0 + xi * ((1 + x) * (1 - x) * u2 - (1 - x) * v2 - (1 + x) * v1)) + xi * ((1 + x) * (1 - x) * (-(1 - x) * u1 + (1 + x) * u2 - v2 + v0)))) := by ring
  rw [heq, h]; ring

private lemma TOp_right_inv {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (w : F p) (r : R1 p) (hw : w.1.coeff 0 = fMinus p * r) :
    let pw := NOp p w
    let v : F p := ((4 : ZMod p)⁻¹ • (pw.1 + Polynomial.C (fPlus p * r)),
                    (4 : ZMod p)⁻¹ • pw.2)
    TOp p v = w := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h4inv := zmod_four_inv_mul hp hodd
  have h4_mul : ∀ a : R1 p, (4 : ZMod p)⁻¹ • ((4 : R1 p) * a) = a := fun a => by
    rw [show (4 : R1 p) * a = (4 : ZMod p) • a from r1_nsmul_eq 4 a, smul_smul, h4inv, one_smul]
  intro pw v
  have hTOp_add_e : TOp p (pw.1 + Polynomial.C (fPlus p * r), pw.2) =
      ((TOp p pw).1 + (TOp p (Polynomial.C (fPlus p * r), 0)).1,
       (TOp p pw).2 + (TOp p (Polynomial.C (fPlus p * r), 0)).2) := by
    have h := TOp_add p pw (Polynomial.C (fPlus p * r), 0); rwa [add_zero] at h
  have hmain : TOp p (pw.1 + Polynomial.C (fPlus p * r), pw.2) = (Polynomial.C 4 * w.1, Polynomial.C 4 * w.2) := by
    rw [hTOp_add_e]
    refine F_ext (fun j => ?_) (fun j => ?_)
    · rcases j with _ | _ | k
      · simp only [Polynomial.coeff_add]
        rw [(TOp_coeff p pw 0).1, (TOp_coeff p (Polynomial.C (fPlus p * r), 0) 0).1]
        dsimp only [pw]; rw [(NOp_coeff p w 0).1, (NOp_coeff p w 0).2, hw]
        simp only [↓reduceIte, mul_zero, sub_zero, add_zero, zero_add,
          Polynomial.coeff_C_zero, Polynomial.coeff_zero, Polynomial.coeff_C_mul]
        simp only [fPlus, fMinus]
        rw [hw]; simp only [fMinus]
        linear_combination alg_TR_f0 (mon1 p 1) (mon1 p (-1)) r (w.1.coeff 1) (w.2.coeff 0) (r1_x_mul_xi p)
      · rw [Polynomial.coeff_add, (TOp_coeff p pw 1).1,
          (TOp_coeff p (Polynomial.C (fPlus p * r), 0) 1).1]
        dsimp only [pw]; rw [(NOp_coeff p w 1).1, (NOp_coeff p w 1).2, (NOp_coeff p w 0).2, hw]
        simp only [Nat.succ_ne_zero, show (1 : ℕ) - 1 = 0 by rfl, ↓reduceIte,
          Polynomial.coeff_C_succ, Polynomial.coeff_zero, mul_zero, sub_zero, add_zero,
          Polynomial.coeff_C_mul]
        simp only [fPlus, fMinus]
        linear_combination alg_TR_f1 (mon1 p 1) (mon1 p (-1)) r (w.1.coeff 1) (w.1.coeff 2) (w.2.coeff 0) (w.2.coeff 1) (r1_x_mul_xi p)
      · rw [Polynomial.coeff_add, (TOp_coeff p pw (k + 2)).1,
          (TOp_coeff p (Polynomial.C (fPlus p * r), 0) (k + 2)).1]
        dsimp only [pw]; rw [show (k + 2) - 1 = k + 1 by omega, (NOp_coeff p w (k + 2)).1, (NOp_coeff p w (k + 2)).2, (NOp_coeff p w (k + 1)).2]
        simp only [show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega,
          show k + 2 - 1 = k + 1 by omega, ↓reduceIte,
          Polynomial.coeff_C_succ, Polynomial.coeff_zero, mul_zero, sub_zero, add_zero,
          Polynomial.coeff_C_mul]
        simp only [fPlus, fMinus]
        linear_combination alg_TR_fk (mon1 p 1) (mon1 p (-1)) (w.1.coeff (k + 1)) (w.1.coeff (k + 2)) (w.1.coeff (k + 3)) (w.2.coeff k) (w.2.coeff (k + 1)) (w.2.coeff (k + 2)) (r1_x_mul_xi p)
    · rcases j with _ | _ | k
      · rw [Polynomial.coeff_add, (TOp_coeff p pw 0).2,
          (TOp_coeff p (Polynomial.C (fPlus p * r), 0) 0).2]
        dsimp only [pw]; rw [(NOp_coeff p w 0).1, (NOp_coeff p w 1).1, (NOp_coeff p w 1).2, hw]
        simp only [Nat.succ_ne_zero, show (1 : ℕ) - 1 = 0 by rfl, ↓reduceIte,
          Polynomial.coeff_C_zero, Polynomial.coeff_C_succ, Polynomial.coeff_zero,
          mul_zero, sub_zero, add_zero, zero_add, Polynomial.coeff_C_mul]
        simp only [fPlus, fMinus]
        linear_combination alg_TR_s0 (mon1 p 1) (mon1 p (-1)) r (w.1.coeff 1) (w.1.coeff 2) (w.2.coeff 0) (w.2.coeff 1) (r1_x_mul_xi p)
      · rw [Polynomial.coeff_add, (TOp_coeff p pw 1).2,
          (TOp_coeff p (Polynomial.C (fPlus p * r), 0) 1).2]
        dsimp only [pw]; rw [(NOp_coeff p w 1).1, (NOp_coeff p w 2).1, (NOp_coeff p w 2).2, (NOp_coeff p w 0).2, hw]
        simp only [Nat.succ_ne_zero, show (1 : ℕ) - 1 = 0 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
          ↓reduceIte, Polynomial.coeff_C_succ, Polynomial.coeff_zero,
          mul_zero, sub_zero, add_zero, zero_add, Polynomial.coeff_C_mul]
        simp only [fPlus, fMinus]
        linear_combination alg_TR_s1 (mon1 p 1) (mon1 p (-1)) r (w.1.coeff 1) (w.1.coeff 2) (w.1.coeff 3) (w.2.coeff 0) (w.2.coeff 1) (w.2.coeff 2) (r1_x_mul_xi p)
      · rw [Polynomial.coeff_add, (TOp_coeff p pw (k + 2)).2,
          (TOp_coeff p (Polynomial.C (fPlus p * r), 0) (k + 2)).2]
        dsimp only [pw]; rw [show (k + 2) - 1 = k + 1 by omega, (NOp_coeff p w (k + 2)).1, (NOp_coeff p w (k + 3)).1, (NOp_coeff p w (k + 3)).2, (NOp_coeff p w (k + 1)).2]
        simp only [show k + 2 ≠ 0 by omega, show k + 3 ≠ 0 by omega,
          show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega, ↓reduceIte,
          Polynomial.coeff_C_succ, Polynomial.coeff_zero,
          mul_zero, sub_zero, add_zero, zero_add, Polynomial.coeff_C_mul]
        simp only [fPlus, fMinus]
        linear_combination alg_TR_sk (mon1 p 1) (mon1 p (-1)) (w.1.coeff (k + 1)) (w.1.coeff (k + 2)) (w.1.coeff (k + 3)) (w.1.coeff (k + 4)) (w.2.coeff (k + 1)) (w.2.coeff (k + 2)) (w.2.coeff (k + 3)) (r1_x_mul_xi p)
  rw [show v = ((4 : ZMod p)⁻¹ • (pw.1 + Polynomial.C (fPlus p * r), pw.2).1, (4 : ZMod p)⁻¹ • (pw.1 + Polynomial.C (fPlus p * r), pw.2).2) from rfl,
    TOp_smul, hmain]
  refine F_ext (fun j => ?_) (fun j => ?_)
  · simp only [Polynomial.coeff_smul, Polynomial.coeff_C_mul]; exact h4_mul _
  · simp only [Polynomial.coeff_smul, Polynomial.coeff_C_mul]; exact h4_mul _

private lemma TOp_injective {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∀ v : F p, TOp p v = 0 → v = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsDomain (R1 p) := r1_isDomain hp
  intro v hv
  let c : R1 p := fPlus p * v.1.coeff 0 - v.2.coeff 0
  have hmv : Matrix.mulVec (chiralAdjugate p) (embedF p v) =
      ![0, monomial p 0 (-1) * emb1 p c 0] := by
    funext i; refine ext_slice2 fun j => ?_
    by_cases hj : 0 ≤ j
    · fin_cases i
      · change slice2 p (Matrix.mulVec (chiralAdjugate p) (embedF p v) 0) j = slice2 p 0 j
        rw [← Int.toNat_of_nonneg hj, ← coeff_piF0, show piF p _ = TOp p v from rfl, hv, slice2_zero]
        simp [Int.toNat_of_nonneg hj]
      · change slice2 p (Matrix.mulVec (chiralAdjugate p) (embedF p v) 1) j =
          slice2 p (monomial p 0 (-1) * emb1 p c 0) j
        rw [← Int.toNat_of_nonneg hj, ← coeff_piF1, show piF p _ = TOp p v from rfl, hv,
          slice2_mul_monomial']
        ext a; simp only [Prod.snd_zero, Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        have h2 := AddMonoidAlgebra.coeff_single_mul_add (slice2 p (emb1 p c 0) (j - (-1))) (1 : ZMod p) 0 (a - 0)
        simp only [zero_add, sub_zero, one_mul] at h2
        rw [Int.toNat_of_nonneg hj, mon1, h2, slice2_coeff_eq, emb1_coeff_eq, if_neg (by omega)]
    · obtain ⟨h0, h1⟩ := slice2_Np_mv p v j
      fin_cases i
      · change slice2 p (Matrix.mulVec (chiralAdjugate p) (embedF p v) 0) j = slice2 p 0 j
        rw [h0, slice2_zero]; simp only [if_neg hj, if_neg (by omega : ¬0 ≤ j - 1), mul_zero, sub_zero, add_zero, neg_zero]
      · change slice2 p (Matrix.mulVec (chiralAdjugate p) (embedF p v) 1) j =
          slice2 p (monomial p 0 (-1) * emb1 p c 0) j
        rw [h1, slice2_mul_monomial']
        by_cases hj1 : j = -1
        · subst hj1
          simp only [show ¬(0 : ℤ) ≤ -1 by omega, show (0 : ℤ) ≤ -1 + 1 by omega,
            show ¬(0 : ℤ) ≤ -1 - 1 by omega, ↓reduceIte, show ((-1 : ℤ) + 1).toNat = 0 by rfl,
            mul_zero, zero_add, add_zero, neg_zero]
          ext a
          have h2 := AddMonoidAlgebra.coeff_single_mul_add (slice2 p (emb1 p c 0) (-1 - (-1))) (1 : ZMod p) 0 a
          simp only [zero_add, one_mul] at h2
          rw [mon1, h2, slice2_coeff_eq, emb1_coeff_eq, if_pos (by omega)]
        · simp only [if_neg hj, if_neg (by omega : ¬0 ≤ j + 1),
            if_neg (by omega : ¬0 ≤ j - 1), mul_zero, zero_add, add_zero, neg_zero, sub_zero]
          ext a
          have h2 := AddMonoidAlgebra.coeff_single_mul_add (slice2 p (emb1 p c 0) (j - (-1))) (1 : ZMod p) 0 a
          simp only [zero_add, one_mul] at h2
          rw [mon1, h2, slice2_coeff_eq, emb1_coeff_eq, if_neg (by omega)]; simp
  have h4v : (4 : ℕ) • embedF p v =
      Matrix.mulVec (chiral p) ![0, monomial p 0 (-1) * emb1 p c 0] := by
    have := congrArg (Matrix.mulVec (chiral p)) hmv
    rw [Matrix.mulVec_mulVec, (chiral_mul_adj p).1, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact this
  have hneg1 := congrArg (fun w : Fin 2 → Laurent p => slice2 p (w 0) (-1)) h4v
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, zero_add] at hneg1
  have hL : slice2 p ((4 : ℕ) • embedF p v 0) (-1) = 0 := by
    rw [zmod_nsmul_eq 4, slice2_smul, slice2_embedF0, if_neg (by omega), smul_zero]
  have hR : slice2 p (chiral p 0 1 * (monomial p 0 (-1) * emb1 p c 0)) (-1) =
      mon1 p (-1) * fMinus p * c := by
    simp only [chiral, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      add_mul, sub_mul, one_mul, ← mul_assoc, monomial_mul,
      slice2_add, slice2_sub, slice2_mul_monomial']
    have hemb : ∀ k : ℤ, slice2 p (emb1 p c 0) k = if k = 0 then c else 0 := fun k => by
      ext a; rw [slice2_coeff_eq, emb1_coeff_eq]; split_ifs <;> simp
    simp only [hemb, show (0 : ℤ) + (-1) = -1 by norm_num, show (-1 : ℤ) + 0 = -1 by norm_num,
      show (0 : ℤ) + 1 = 1 by norm_num, show (1 : ℤ) + 0 = 1 by norm_num,
      show (-1 : ℤ) - 0 = -1 by norm_num, show (-1 : ℤ) - (-1) = 0 by norm_num,
      show (-1 : ℤ) - (1 - 1) = -1 by norm_num, show (-1 : ℤ) - 1 = -2 by norm_num, mon1_zero,
      show (-2 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte,
      mul_zero, zero_add, add_zero, sub_zero]
    refine cancel_x (r1_x_mul_xi p) ?_
    simp only [fMinus]
    split_ifs <;> try omega
    linear_combination mon1 p 1 * c * r1_x_mul_xi p
  rw [hL, hR] at hneg1
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hneg1.symm with h | h
    · rcases mul_eq_zero.mp h with h1 | h2
      · exact absurd h1 (mon1_ne_zero hp (-1))
      · exact absurd h2 (fMinus_ne_zero hp)
    · exact h
  have h4v0 : (4 : ZMod p) • embedF p v = 0 := by
    have hz : Matrix.mulVec (chiral p) ![0, monomial p 0 (-1) * emb1 p c 0] = 0 := by
      rw [hc0]; funext i; simp [emb1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hz] at h4v
    funext i; exact (zmod_nsmul_eq 4 (embedF p v i)).symm.trans (congrFun h4v i)
  have hv0 : embedF p v = 0 := by
    have := congrArg ((4 : ZMod p)⁻¹ • ·) h4v0
    simpa [smul_smul, zmod_four_inv_mul hp hodd] using this
  refine F_ext (fun j => ?_) (fun j => ?_)
  · have := congrArg (fun w : Fin 2 → Laurent p => slice2 p (w 0) j) hv0
    simpa [slice2_embedF0, slice2_zero, Int.natCast_nonneg] using this
  · have := congrArg (fun w : Fin 2 → Laurent p => slice2 p (w 1) j) hv0
    simpa [slice2_embedF1, slice2_zero, Int.natCast_nonneg] using this

private lemma TOp_image_iff {p : ℕ} (hp : p.Prime) (hodd : Odd p) (w : F p) :
    (∃ v : F p, TOp p v = w) ↔ (∃ r : R1 p, w.1.coeff 0 = fMinus p * r) := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨mon1 p (-1) * (fPlus p * v.1.coeff 0 - v.2.coeff 0), ?_⟩
    rw [(TOp_coeff p v 0).1]; simp; ring
  · rintro ⟨r, hr⟩
    exact ⟨_, TOp_right_inv hp hodd w r hr⟩

private lemma r1_ev1_ker (p : ℕ) (r : R1 p) :
    (r.coeff.sum fun _ c => c) = 0 ↔ ∃ q : R1 p, r = fMinus p * q := by
  let ev : R1 p →+* ZMod p :=
    AddMonoidAlgebra.liftNCRingHom (RingHom.id (ZMod p)) (1 : Multiplicative ℤ →* ZMod p)
      (fun _ _ => Commute.all _ _)
  have hev_single : ∀ (i : ℤ) (c : ZMod p), ev (AddMonoidAlgebra.single i c) = c := fun i c => by
    change AddMonoidAlgebra.liftNC (RingHom.id (ZMod p)).toAddMonoidHom (1 : Multiplicative ℤ →* ZMod p)
      (AddMonoidAlgebra.single i c) = c
    rw [AddMonoidAlgebra.liftNC_single]; simp
  have hev_eq : ∀ s : R1 p, ev s = s.coeff.sum fun _ c => c := fun s => by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single s]
    rw [Finsupp.sum, map_sum]; simp_rw [hev_single]; rfl
  have hev_mon1 : ∀ i : ℤ, ev (mon1 p i) = 1 := fun i => hev_single i 1
  have hmon_sub : ∀ i : ℤ, ∃ q : R1 p, mon1 p i - 1 = fMinus p * q := by
    intro i
    refine Int.induction_on i ⟨0, by simp [mon1_zero]⟩ ?_ ?_
    · rintro n ⟨q, hq⟩
      refine ⟨mon1 p 1 * q - 1, ?_⟩
      have hmul : mon1 p ((n : ℤ) + 1) = mon1 p 1 * mon1 p n := by rw [mon1_mul]; ring_nf
      rw [hmul, show mon1 p 1 * mon1 p n - 1 = mon1 p 1 * (mon1 p n - 1) - (1 - mon1 p 1) by ring, hq]
      simp [fMinus]; ring
    · rintro n ⟨q, hq⟩
      refine ⟨mon1 p (-1) * q + mon1 p (-1), ?_⟩
      have hmul : mon1 p (-(n : ℤ) - 1) = mon1 p (-1) * mon1 p (-n) := by rw [mon1_mul]; ring_nf
      rw [hmul, show mon1 p (-1) * mon1 p (-n) - 1 =
        mon1 p (-1) * (mon1 p (-n) - 1) + (mon1 p (-1) - 1) by ring, hq]
      simp only [fMinus]
      linear_combination r1_x_mul_xi p
  rw [← hev_eq]
  constructor
  · intro hr
    have h1 : r = ∑ i ∈ r.coeff.support, r.coeff i • mon1 p i := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single r]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext k; rw [mon1, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> simp
    have h2 : ∑ i ∈ r.coeff.support, r.coeff i • (1 : R1 p) = 0 := by
      rw [← Finset.sum_smul]
      have hs : ∑ i ∈ r.coeff.support, r.coeff i = 0 := by rw [hev_eq] at hr; exact hr
      rw [hs, zero_smul]
    have hr_sub : r = ∑ i ∈ r.coeff.support, r.coeff i • (mon1 p i - 1) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, h2, sub_zero]; exact h1
    rw [hr_sub]
    have hdiv : ∀ (s : Finset ℤ), ∃ q : R1 p, ∑ i ∈ s, r.coeff i • (mon1 p i - 1) = fMinus p * q := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        obtain ⟨qa, hqa⟩ := hmon_sub a
        obtain ⟨qs, hqs⟩ := ih
        exact ⟨r.coeff a • qa + qs, by rw [Finset.sum_insert ha, hqa, hqs, mul_add, mul_smul_comm]⟩
    exact hdiv r.coeff.support
  · rintro ⟨q, rfl⟩
    rw [map_mul, show ev (fMinus p) = 0 by simp [fMinus, hev_mon1], zero_mul]

private lemma coker_TOp_equiv {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∃ (rng : Submodule (ZMod p) (F p)),
      (∀ w : F p, w ∈ rng ↔ ∃ v : F p, TOp p v = w) ∧
      Nonempty ((F p ⧸ rng) ≃ₗ[ZMod p] ZMod p) := by
  let evLin : R1 p →ₗ[ZMod p] ZMod p :=
    { toFun := fun r => r.coeff.sum fun _ c => c
      map_add' := fun r s => by
        simp only [AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      map_smul' := fun c r => by
        simp only [AddMonoidAlgebra.coeff_smul, RingHom.id_apply, smul_eq_mul, Finsupp.sum,
          Finset.mul_sum]
        refine Finset.sum_subset ?_ ?_
        · intro i hi; rw [Finsupp.mem_support_iff] at hi ⊢
          intro h; exact hi (by simp [h])
        · intro i _ hnot
          simp only [Finsupp.mem_support_iff, not_not, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hnot
          exact hnot }
  let φ : F p →ₗ[ZMod p] ZMod p :=
    { toFun := fun w => evLin (w.1.coeff 0)
      map_add' := fun u w => by simp [map_add]
      map_smul' := fun c w => by simp [map_smul] }
  let rng : Submodule (ZMod p) (F p) := LinearMap.ker φ
  refine ⟨rng, fun w => (r1_ev1_ker p (w.1.coeff 0)).trans (TOp_image_iff hp hodd w).symm, ?_⟩
  have hsurj : Function.Surjective φ := fun c =>
    ⟨(Polynomial.C (AddMonoidAlgebra.single (0 : ℤ) c), 0), by
      dsimp only [φ, evLin, LinearMap.coe_mk, AddHom.coe_mk]; rw [Polynomial.coeff_C_zero, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]⟩
  exact ⟨LinearMap.quotKerEquivOfSurjective φ hsurj⟩

/-! ### Part 5–7: AOp, AInvOp, AStarOp, AStarInvOp, rhoOp, COp, CLt2 -/

private lemma TOp_eq_BOp_AOp (p : ℕ) (v : F p) : TOp p v = BOp p (AOp p v) :=
  F_ext (fun j => by
    rcases j with _ | k
    · rw [BOp, AOp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_zero,
        Polynomial.coeff_C_zero, (TOp_coeff p v 0).1]
      simp only [↓reduceIte, mul_zero, sub_zero]
      refine eq_of_x_mul ?_
      simp only [fPlus, fMinus, mul_add, mul_sub, ← mul_assoc, r1_x_mul_xi, one_mul, mul_one]; ring
    · simp only [BOp, AOp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        sub_zero, add_zero])
  (fun _ => rfl)

private lemma AOp_add (p : ℕ) (x y : F p) :
    AOp p (x.1 + y.1, x.2 + y.2) = ((AOp p x).1 + (AOp p y).1, (AOp p x).2 + (AOp p y).2) :=
  F_ext (fun j => by
    simp only [AOp, TOp_add, Polynomial.coeff_add, Polynomial.coeff_C]; split_ifs <;> ring)
  (fun j => by simp only [AOp, TOp_add, Polynomial.coeff_add])

private lemma AOp_neg (p : ℕ) (x : F p) :
    AOp p (-x.1, -x.2) = (-(AOp p x).1, -(AOp p x).2) :=
  F_ext (fun j => by
    simp only [AOp, TOp_neg, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C]
    split_ifs <;> ring)
  (fun j => by simp only [AOp, TOp_neg, Polynomial.coeff_neg])

private lemma AOp_sub (p : ℕ) (x y : F p) :
    AOp p (x.1 - y.1, x.2 - y.2) = ((AOp p x).1 - (AOp p y).1, (AOp p x).2 - (AOp p y).2) := by
  rw [show (x.1 - y.1, x.2 - y.2) = (x.1 + -y.1, x.2 + -y.2) from
        Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _),
    AOp_add p x (-y.1, -y.2), AOp_neg]
  exact F_ext (fun _ => by simp [sub_eq_add_neg]) (fun _ => by simp [sub_eq_add_neg])

private lemma AOp_smul (p : ℕ) (c : ZMod p) (x : F p) :
    AOp p (c • x.1, c • x.2) = (c • (AOp p x).1, c • (AOp p x).2) := by
  have hs : ∀ (q : Polynomial (R1 p)) (j : ℕ), (c • q).coeff j = algebraMap (ZMod p) (R1 p) c * q.coeff j :=
    fun q j => by rw [Polynomial.coeff_smul, Algebra.smul_def]
  exact F_ext
    (fun j => by
      simp only [AOp, TOp_smul, Polynomial.coeff_add, hs, Polynomial.coeff_C]; split_ifs <;> ring)
    (fun j => by simp only [AOp, TOp_smul, Polynomial.coeff_smul])

private lemma AOp_C (p : ℕ) (c : R1 p) (x : F p) :
    AOp p (Polynomial.C c * x.1, Polynomial.C c * x.2) =
      (Polynomial.C c * (AOp p x).1, Polynomial.C c * (AOp p x).2) :=
  F_ext (fun j => by
    simp only [AOp, TOp_C, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C]
    split_ifs <;> ring)
  (fun j => by simp only [AOp, TOp_C, Polynomial.coeff_C_mul])

private lemma AOp_eVec (p : ℕ) :
    AOp p (eVec p) = (Polynomial.C (mon1 p (-1) * fPlus p), Polynomial.C (-fMinus p)) :=
  F_ext (fun j => by
    rcases j with _ | k
    · simp only [AOp, eVec, Polynomial.coeff_add, Polynomial.coeff_C_zero,
        Polynomial.coeff_one_zero, Polynomial.coeff_zero, mul_one, sub_zero]
      rw [(TOp_coeff p (1, 0) 0).1]
      simp only [↓reduceIte, Polynomial.coeff_one_zero, Polynomial.coeff_zero, mul_one, mul_zero, sub_zero]
      refine eq_of_x_mul ?_
      simp only [fPlus, fMinus, mul_add, mul_sub, ← mul_assoc, r1_x_mul_xi, one_mul, mul_one]; ring
    · simp only [AOp, eVec, Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
      rw [(TOp_coeff p (1, 0) (k + 1)).1]; simp [Polynomial.coeff_one])
  (fun j => by
    rcases j with _ | k
    · simp only [AOp, eVec, Polynomial.coeff_C_zero]
      rw [(TOp_coeff p (1, 0) 0).2]; simp [Polynomial.coeff_one]
    · simp only [AOp, eVec, Polynomial.coeff_C_succ]
      rw [(TOp_coeff p (1, 0) (k + 1)).2]; simp [Polynomial.coeff_one])


private lemma AInvOp_AOp {p : ℕ} (hp : p.Prime) (hodd : Odd p) (v : F p) :
    AInvOp p (AOp p v) = v := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h4inv := zmod_four_inv_mul hp hodd
  have h4_mul : ∀ a : R1 p, (4 : ZMod p)⁻¹ • ((4 : R1 p) * a) = a := fun a => by
    rw [show (4 : R1 p) * a = (4 : ZMod p) • a from r1_nsmul_eq 4 a, smul_smul, h4inv, one_smul]
  have hA00 : (AOp p v).1.coeff 0 = mon1 p (-1) * (fPlus p * v.1.coeff 0 - v.2.coeff 0) := by
    simp only [AOp, Polynomial.coeff_add, Polynomial.coeff_C_zero]
    rw [(TOp_coeff p v 0).1]; simp only [↓reduceIte, mul_zero, sub_zero]
    refine eq_of_x_mul ?_
    simp only [fPlus, fMinus, mul_add, mul_sub, ← mul_assoc, r1_x_mul_xi, one_mul, mul_one]; ring
  have hA0 : ∀ k, (AOp p v).1.coeff k = (TOp p v).1.coeff k +
      if k = 0 then fPlus p * v.1.coeff 0 - v.2.coeff 0 else 0 := fun k => by
    by_cases h : k = 0 <;> simp [AOp, Polynomial.coeff_C, h]
  have hA2 : ∀ k, (AOp p v).2.coeff k = (TOp p v).2.coeff k := fun _ => rfl
  refine F_ext (fun j => ?_) (fun j => ?_)
  · change ((4 : ZMod p)⁻¹ • ((NOp p (AOp p v)).1 + Polynomial.C ((AOp p v).1.coeff 0) * (hAinv p).1)).coeff j = _
    rw [Polynomial.coeff_smul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    suffices h : (NOp p (AOp p v)).1.coeff j + (AOp p v).1.coeff 0 * (hAinv p).1.coeff j = 4 * v.1.coeff j by
      rw [h, h4_mul]
    rcases j with _ | _ | k
    · rw [(NOp_coeff p (AOp p v) 0).1, hA0 1, hA00, hA2 0]
      simp only [hAinv, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul, Polynomial.coeff_neg, Polynomial.coeff_X_zero,
        Nat.succ_ne_zero, ↓reduceIte, mul_zero, sub_zero, add_zero]
      rw [(TOp_coeff p v 1).1, (TOp_coeff p v 0).2]
      simp only [Nat.succ_ne_zero, show (1 : ℕ) - 1 = 0 by rfl, ↓reduceIte, mul_zero, sub_zero, add_zero]
      simp only [fPlus, fMinus]
      linear_combination alg_AA_f0 (mon1 p 1) (mon1 p (-1)) (v.1.coeff 0) (v.1.coeff 1) (v.2.coeff 0) (v.2.coeff 1) (r1_x_mul_xi p)
    · rw [(NOp_coeff p (AOp p v) 1).1, hA0 2, hA00, hA2 1, hA2 0]
      simp only [hAinv, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_succ, Polynomial.coeff_neg,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, Nat.succ_ne_zero, show (1 : ℕ) - 1 = 0 by rfl,
        ↓reduceIte, mul_one, mul_zero, sub_zero, add_zero, zero_add]
      rw [(TOp_coeff p v 2).1, (TOp_coeff p v 1).2, (TOp_coeff p v 0).2]
      simp only [Nat.succ_ne_zero, show (1 : ℕ) - 1 = 0 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
        ↓reduceIte, mul_zero, sub_zero, add_zero]
      simp only [fPlus, fMinus]
      linear_combination alg_AA_f1 (mon1 p 1) (mon1 p (-1)) (v.1.coeff 0) (v.1.coeff 1) (v.1.coeff 2) (v.2.coeff 0) (v.2.coeff 1) (v.2.coeff 2) (r1_x_mul_xi p)
    · rw [(NOp_coeff p (AOp p v) (k + 2)).1]
      have hh : (hAinv p).1.coeff (k + 2) = 0 := by
        simp [hAinv, Polynomial.coeff_C, Polynomial.coeff_X, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega]
      rw [hh, mul_zero, add_zero]
      simp only [show k + 2 ≠ 0 by omega, show k + 2 - 1 = k + 1 by omega, ↓reduceIte,
        hA0 (k + 1), hA0 (k + 3), hA2 (k + 2), hA2 (k + 1),
        show k + 1 ≠ 0 by omega, show k + 3 ≠ 0 by omega, add_zero]
      rw [(TOp_coeff p v (k + 1)).1, (TOp_coeff p v (k + 3)).1,
        (TOp_coeff p v (k + 2)).2, (TOp_coeff p v (k + 1)).2]
      simp only [show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, show k + 3 ≠ 0 by omega,
        show k + 2 - 1 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega, ↓reduceIte]
      simp only [fPlus, fMinus]
      linear_combination alg_AA_fk (mon1 p 1) (mon1 p (-1)) (v.1.coeff (k + 1)) (v.1.coeff (k + 2)) (v.1.coeff (k + 3)) (v.2.coeff k) (v.2.coeff (k + 1)) (v.2.coeff (k + 2)) (v.2.coeff (k + 3)) (r1_x_mul_xi p)
  · change ((4 : ZMod p)⁻¹ • ((NOp p (AOp p v)).2 + Polynomial.C ((AOp p v).1.coeff 0) * (hAinv p).2)).coeff j = _
    rw [Polynomial.coeff_smul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    suffices h : (NOp p (AOp p v)).2.coeff j + (AOp p v).1.coeff 0 * (hAinv p).2.coeff j = 4 * v.2.coeff j by
      rw [h, h4_mul]
    rcases j with _ | k
    · rw [(NOp_coeff p (AOp p v) 0).2, hA0 1, hA00, hA2 0]
      simp only [hAinv, Polynomial.coeff_C_zero, Nat.succ_ne_zero, ↓reduceIte, add_zero]
      rw [(TOp_coeff p v 1).1, (TOp_coeff p v 0).2]
      simp only [Nat.succ_ne_zero, show (1 : ℕ) - 1 = 0 by rfl, ↓reduceIte, mul_zero, sub_zero, add_zero]
      simp only [fPlus, fMinus]
      linear_combination alg_AA_s0 (mon1 p 1) (mon1 p (-1)) (v.1.coeff 0) (v.1.coeff 1) (v.2.coeff 0) (v.2.coeff 1) (r1_x_mul_xi p)
    · rw [(NOp_coeff p (AOp p v) (k + 1)).2, hA0 (k + 1), hA0 (k + 2), hA2 (k + 1)]
      have hh : (hAinv p).2.coeff (k + 1) = 0 := by simp [hAinv, Polynomial.coeff_C_succ]
      rw [hh, mul_zero, add_zero]
      simp only [show k + 1 ≠ 0 by omega, show k + 2 ≠ 0 by omega, ↓reduceIte, add_zero]
      rw [(TOp_coeff p v (k + 1)).1, (TOp_coeff p v (k + 2)).1, (TOp_coeff p v (k + 1)).2]
      simp only [show k + 1 ≠ 0 by omega, show k + 2 ≠ 0 by omega,
        show k + 2 - 1 = k + 1 by omega, ↓reduceIte]
      simp only [fPlus, fMinus]
      linear_combination alg_AA_sk (mon1 p 1) (mon1 p (-1)) (v.1.coeff (k + 1)) (v.1.coeff (k + 2)) (v.2.coeff k) (v.2.coeff (k + 1)) (v.2.coeff (k + 2)) (r1_x_mul_xi p)

private lemma AOp_AInvOp {p : ℕ} (hp : p.Prime) (hodd : Odd p) (z : F p) :
    AOp p (AInvOp p z) = z := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsDomain (R1 p) := r1_isDomain hp
  have hBOp0 : (BOp p z).1.coeff 0 = fMinus p * z.1.coeff 0 := by
    simp [BOp, fMinus]; ring
  have hdiff : ((NOp p (BOp p z)).1 + Polynomial.C (fPlus p * z.1.coeff 0), (NOp p (BOp p z)).2) =
      ((NOp p z).1 + Polynomial.C (z.1.coeff 0) * (hAinv p).1,
       (NOp p z).2 + Polynomial.C (z.1.coeff 0) * (hAinv p).2) :=
    F_ext (fun j => by
      rcases j with _ | _ | k
      · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_zero,
          Polynomial.coeff_C_mul, (NOp_coeff p (BOp p z) 0).1, (NOp_coeff p z 0).1]
        simp [BOp, hAinv]; ring
      · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_succ,
          Polynomial.coeff_C_mul, (NOp_coeff p (BOp p z) 1).1, (NOp_coeff p z 1).1]
        simp [BOp, hAinv]; ring
      · rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_succ,
          Polynomial.coeff_C_mul, (NOp_coeff p (BOp p z) (k + 2)).1, (NOp_coeff p z (k + 2)).1]
        simp [BOp, hAinv, Polynomial.coeff_X, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega])
    (fun j => by
      rcases j with _ | k
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, (NOp_coeff p (BOp p z) 0).2, (NOp_coeff p z 0).2]
        simp [BOp, hAinv]; ring
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, (NOp_coeff p (BOp p z) (k + 1)).2, (NOp_coeff p z (k + 1)).2]
        simp [BOp, hAinv])
  have hBA : BOp p (AOp p (AInvOp p z)) = BOp p z := by
    rw [← TOp_eq_BOp_AOp,
      show AInvOp p z = ((4 : ZMod p)⁻¹ • ((NOp p z).1 + Polynomial.C (z.1.coeff 0) * (hAinv p).1),
        (4 : ZMod p)⁻¹ • ((NOp p z).2 + Polynomial.C (z.1.coeff 0) * (hAinv p).2)) from by simp [AInvOp, NOp],
      show ((NOp p z).1 + Polynomial.C (z.1.coeff 0) * (hAinv p).1) = (NOp p (BOp p z)).1 + Polynomial.C (fPlus p * z.1.coeff 0) from (congrArg Prod.fst hdiff).symm,
      show ((NOp p z).2 + Polynomial.C (z.1.coeff 0) * (hAinv p).2) = (NOp p (BOp p z)).2 from (congrArg Prod.snd hdiff).symm]
    exact TOp_right_inv hp hodd (BOp p z) (z.1.coeff 0) hBOp0
  have h0 : fMinus p * ((AOp p (AInvOp p z)).1.coeff 0 - z.1.coeff 0) = 0 := by
    have := congrArg (fun x : F p => x.1.coeff 0) hBA
    simp only [BOp, Polynomial.coeff_sub, Polynomial.coeff_C_zero, fMinus] at this ⊢
    linear_combination this
  have hc0 : (AOp p (AInvOp p z)).1.coeff 0 = z.1.coeff 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (fMinus_ne_zero hp))
  exact F_ext (fun j => by
    rcases j with _ | k
    · exact hc0
    · simpa [BOp] using congrArg (fun x : F p => x.1.coeff (k + 1)) hBA)
    (fun j => by simpa [BOp] using congrArg (fun x : F p => x.2.coeff j) hBA)

private lemma innerF_AStarOp (p : ℕ) (f v : F p) :
    innerF p (AStarOp p f) v = innerF p f (AOp p v) := by
  have hgv : innerF p (gVec p) v = fPlus p * v.1.coeff 0 - v.2.coeff 0 := by
    let N := max v.1.natDegree v.2.natDegree + 2
    rw [innerF_eq_sum_range p (gVec p) v N
      (fun j hj => by simp [gVec, Polynomial.coeff_C, show j ≠ 0 by omega])
      (fun j hj => by simp [gVec, Polynomial.coeff_one, show j ≠ 0 by omega])
      (fun j hj => coeff_zero_of_bound p _ (by omega) hj)
      (fun j hj => coeff_zero_of_bound p _ (by omega) hj)]
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
    · simp only [gVec, Polynomial.coeff_C_zero, Polynomial.coeff_neg, Polynomial.coeff_one_zero]
      rw [map_mul, bar1_mon1, bar1_fPlus, map_neg, map_one, neg_mul, one_mul]
      simp only [fPlus]
      simp only [neg_neg]
      linear_combination (mon1 p 1 + 1) * v.1.coeff 0 * r1_x_mul_xi p
    · intro j _ hj; simp [gVec, Polynomial.coeff_one, hj]
    · intro h; simp [N] at h
    · intro j _ hj; simp [gVec, Polynomial.coeff_C, hj]
    · intro h; simp [N] at h
  dsimp only [AStarOp, AOp]
  rw [innerF_addL p (-(TOp p f).1, -(TOp p f).2) (Polynomial.C (f.1.coeff 0) * (gVec p).1, Polynomial.C (f.1.coeff 0) * (gVec p).2) v,
      innerF_negL, innerF_CL, innerF_TOp_skew, hgv,
      show ((TOp p v).1 + Polynomial.C (fPlus p * v.1.coeff 0 - v.2.coeff 0), (TOp p v).2) = ((TOp p v).1 + Polynomial.C (fPlus p * v.1.coeff 0 - v.2.coeff 0) * (eVec p).1, (TOp p v).2 + Polynomial.C (fPlus p * v.1.coeff 0 - v.2.coeff 0) * (eVec p).2) by simp [eVec],
      innerF_addR p f (TOp p v) (Polynomial.C (fPlus p * v.1.coeff 0 - v.2.coeff 0) * (eVec p).1, Polynomial.C (fPlus p * v.1.coeff 0 - v.2.coeff 0) * (eVec p).2),
      innerF_CR, innerF_eR]
  ring

private lemma innerF_AStarInvOp (p : ℕ) (f z : F p) :
    innerF p (AStarInvOp p f) z = innerF p f (AInvOp p z) := by
  rw [show AStarInvOp p f = ((4 : ZMod p)⁻¹ • (-(NOp p f).1 + Polynomial.C (innerF p (hAinv p) f)), (4 : ZMod p)⁻¹ • (-(NOp p f).2)) from rfl,
      show AInvOp p z = ((4 : ZMod p)⁻¹ • ((NOp p z).1 + Polynomial.C (z.1.coeff 0) * (hAinv p).1), (4 : ZMod p)⁻¹ • ((NOp p z).2 + Polynomial.C (z.1.coeff 0) * (hAinv p).2)) from rfl,
      innerF_smulL p (4 : ZMod p)⁻¹ (-(NOp p f).1 + Polynomial.C (innerF p (hAinv p) f), -(NOp p f).2) z,
      innerF_smulR p (4 : ZMod p)⁻¹ f ((NOp p z).1 + Polynomial.C (z.1.coeff 0) * (hAinv p).1, (NOp p z).2 + Polynomial.C (z.1.coeff 0) * (hAinv p).2),
      show (-(NOp p f).1 + Polynomial.C (innerF p (hAinv p) f), -(NOp p f).2) = (-(NOp p f).1 + Polynomial.C (innerF p (hAinv p) f), -(NOp p f).2 + 0) by simp,
      innerF_addL p (-(NOp p f).1, -(NOp p f).2) (Polynomial.C (innerF p (hAinv p) f), 0) z,
      innerF_negL, innerF_CeL, innerF_NOp_skew,
      innerF_addR p f (NOp p z) (Polynomial.C (z.1.coeff 0) * (hAinv p).1, Polynomial.C (z.1.coeff 0) * (hAinv p).2),
      innerF_CR, ← innerF_conj]
  ring

private lemma AStarOp_AStarInvOp {p : ℕ} (hp : p.Prime) (hodd : Odd p) (z : F p) :
    AStarOp p (AStarInvOp p z) = z :=
  innerF_eq_of_forall fun v => by rw [innerF_AStarOp, innerF_AStarInvOp, AInvOp_AOp hp hodd]

private lemma AStarInvOp_AStarOp {p : ℕ} (hp : p.Prime) (hodd : Odd p) (z : F p) :
    AStarInvOp p (AStarOp p z) = z :=
  innerF_eq_of_forall fun v => by rw [innerF_AStarInvOp, innerF_AStarOp, AOp_AInvOp hp hodd]

private lemma AStarOp_neg (p : ℕ) (u : F p) :
    AStarOp p (-u.1, -u.2) = (-(AStarOp p u).1, -(AStarOp p u).2) :=
  F_ext (fun j => by simp only [AStarOp, TOp_neg, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul]; ring)
        (fun j => by simp only [AStarOp, TOp_neg, Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul]; ring)

private lemma AInvOp_neg (p : ℕ) (u : F p) :
    AInvOp p (-u.1, -u.2) = (-(AInvOp p u).1, -(AInvOp p u).2) :=
  F_ext (fun j => by
          dsimp only [AInvOp]
          change ((4 : ZMod p)⁻¹ • ((NOp p (-u.1, -u.2)).1 + Polynomial.C ((-u.1).coeff 0) * (hAinv p).1)).coeff j =
            -((4 : ZMod p)⁻¹ • ((NOp p u).1 + Polynomial.C (u.1.coeff 0) * (hAinv p).1)).coeff j
          rw [NOp_neg]
          have hns : ∀ q : Polynomial (R1 p), ((4 : ZMod p)⁻¹ • q).coeff j = algebraMap (ZMod p) (R1 p) (4 : ZMod p)⁻¹ * q.coeff j :=
            fun q => by rw [Polynomial.coeff_smul, Algebra.smul_def]
          rw [hns, hns, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_neg,
            Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]; ring)
        (fun j => by
          dsimp only [AInvOp]
          change ((4 : ZMod p)⁻¹ • ((NOp p (-u.1, -u.2)).2 + Polynomial.C ((-u.1).coeff 0) * (hAinv p).2)).coeff j =
            -((4 : ZMod p)⁻¹ • ((NOp p u).2 + Polynomial.C (u.1.coeff 0) * (hAinv p).2)).coeff j
          rw [NOp_neg]
          have hns : ∀ q : Polynomial (R1 p), ((4 : ZMod p)⁻¹ • q).coeff j = algebraMap (ZMod p) (R1 p) (4 : ZMod p)⁻¹ * q.coeff j :=
            fun q => by rw [Polynomial.coeff_smul, Algebra.smul_def]
          rw [hns, hns, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_neg,
            Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]; ring)

private lemma AStarInvOp_neg (p : ℕ) (u : F p) :
    AStarInvOp p (-u.1, -u.2) = (-(AStarInvOp p u).1, -(AStarInvOp p u).2) :=
  F_ext (fun j => by
    change ((4 : ZMod p)⁻¹ • (-(NOp p (-u.1, -u.2)).1 + Polynomial.C (innerF p (hAinv p) (-u.1, -u.2)))).coeff j =
      -((4 : ZMod p)⁻¹ • (-(NOp p u).1 + Polynomial.C (innerF p (hAinv p) u))).coeff j
    rw [NOp_neg, innerF_negR]; simp [Polynomial.coeff_smul, Polynomial.coeff_add, Polynomial.coeff_C, Algebra.smul_def]; split_ifs <;> ring)
  (fun j => by
    change ((4 : ZMod p)⁻¹ • -(NOp p (-u.1, -u.2)).2).coeff j = -((4 : ZMod p)⁻¹ • -(NOp p u).2).coeff j
    rw [NOp_neg]; simp [Polynomial.coeff_smul, Algebra.smul_def])

private lemma AStarInvOp_smul (p : ℕ) (c : ZMod p) (u : F p) :
    AStarInvOp p (c • u.1, c • u.2) = (c • (AStarInvOp p u).1, c • (AStarInvOp p u).2) :=
  F_ext (fun j => by
    change ((4 : ZMod p)⁻¹ • (-(NOp p (c • u.1, c • u.2)).1 + Polynomial.C (innerF p (hAinv p) (c • u.1, c • u.2)))).coeff j =
      (c • ((4 : ZMod p)⁻¹ • (-(NOp p u).1 + Polynomial.C (innerF p (hAinv p) u)))).coeff j
    rw [NOp_smul, innerF_smulR]; simp [Polynomial.coeff_smul, Polynomial.coeff_add, Polynomial.coeff_C, Algebra.smul_def]; split_ifs <;> ring)
  (fun j => by
    change ((4 : ZMod p)⁻¹ • -(NOp p (c • u.1, c • u.2)).2).coeff j = (c • ((4 : ZMod p)⁻¹ • -(NOp p u).2)).coeff j
    rw [NOp_smul]; simp [Polynomial.coeff_smul, Algebra.smul_def]; ring)

private lemma AStarInvOp_add (p : ℕ) (x y : F p) :
    AStarInvOp p (x.1 + y.1, x.2 + y.2) =
      ((AStarInvOp p x).1 + (AStarInvOp p y).1, (AStarInvOp p x).2 + (AStarInvOp p y).2) :=
  F_ext (fun j => by
    change ((4 : ZMod p)⁻¹ • (-(NOp p (x.1 + y.1, x.2 + y.2)).1 + Polynomial.C (innerF p (hAinv p) (x.1 + y.1, x.2 + y.2)))).coeff j =
      ((4 : ZMod p)⁻¹ • (-(NOp p x).1 + Polynomial.C (innerF p (hAinv p) x)) + (4 : ZMod p)⁻¹ • (-(NOp p y).1 + Polynomial.C (innerF p (hAinv p) y))).coeff j
    rw [NOp_add, innerF_addR]; simp [Polynomial.coeff_smul, Polynomial.coeff_add, Polynomial.coeff_C, Algebra.smul_def]; split_ifs <;> ring)
  (fun j => by
    change ((4 : ZMod p)⁻¹ • -(NOp p (x.1 + y.1, x.2 + y.2)).2).coeff j =
      ((4 : ZMod p)⁻¹ • -(NOp p x).2 + (4 : ZMod p)⁻¹ • -(NOp p y).2).coeff j
    rw [NOp_add]; simp [Polynomial.coeff_smul, Polynomial.coeff_add, Algebra.smul_def]; ring)

private lemma AStarInvOp_C (p : ℕ) (c : R1 p) (x : F p) :
    AStarInvOp p (Polynomial.C c * x.1, Polynomial.C c * x.2) =
      (Polynomial.C c * (AStarInvOp p x).1, Polynomial.C c * (AStarInvOp p x).2) :=
  F_ext (fun j => by
    change ((4 : ZMod p)⁻¹ • (-(NOp p (Polynomial.C c * x.1, Polynomial.C c * x.2)).1 + Polynomial.C (innerF p (hAinv p) (Polynomial.C c * x.1, Polynomial.C c * x.2)))).coeff j =
      (Polynomial.C c * ((4 : ZMod p)⁻¹ • (-(NOp p x).1 + Polynomial.C (innerF p (hAinv p) x)))).coeff j
    rw [NOp_C, innerF_CR]; simp [Polynomial.coeff_smul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C, Algebra.smul_def]; split_ifs <;> ring)
  (fun j => by
    change ((4 : ZMod p)⁻¹ • -(NOp p (Polynomial.C c * x.1, Polynomial.C c * x.2)).2).coeff j =
      (Polynomial.C c * ((4 : ZMod p)⁻¹ • -(NOp p x).2)).coeff j
    rw [NOp_C]; simp [Polynomial.coeff_smul, Polynomial.coeff_C_mul, Algebra.smul_def]; ring)

private lemma AStarInvOp_eVec (p : ℕ) :
    AStarInvOp p (eVec p) =
      ((4 : ZMod p)⁻¹ • ((AOp p (eVec p)).1 - Polynomial.X),
       (4 : ZMod p)⁻¹ • (AOp p (eVec p)).2) := by
  have hip : innerF p (hAinv p) (eVec p) = mon1 p (-1) * fPlus p := by
    rw [innerF_eR]; simp [hAinv, bar1_fPlus]
  rw [AOp_eVec]
  have hN1 := fun k => (NOp_coeff p (eVec p) k).1
  have hN2 := fun k => (NOp_coeff p (eVec p) k).2
  have hdef : AStarInvOp p (eVec p) =
      ((4 : ZMod p)⁻¹ • (-(NOp p (eVec p)).1 + Polynomial.C (mon1 p (-1) * fPlus p)),
       (4 : ZMod p)⁻¹ • (-(NOp p (eVec p)).2)) := by simp [AStarInvOp, NOp, hip]
  rw [hdef]
  refine F_ext (fun j => ?_) (fun j => ?_)
  · rcases j with _ | _ | k
    · simp only [Polynomial.coeff_smul, Polynomial.coeff_add, Polynomial.coeff_neg,
        Polynomial.coeff_C_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero, sub_zero, hN1 0]
      simp [eVec, Polynomial.coeff_one_zero, Polynomial.coeff_one, Polynomial.coeff_zero]
    · simp only [Polynomial.coeff_smul, Polynomial.coeff_add, Polynomial.coeff_neg,
        Polynomial.coeff_C_succ, Polynomial.coeff_sub, Polynomial.coeff_X_one, zero_sub, add_zero, hN1 1]
      simp [eVec, Polynomial.coeff_one_zero, Polynomial.coeff_one]
    · simp only [Polynomial.coeff_smul, Polynomial.coeff_add, Polynomial.coeff_neg,
        Polynomial.coeff_C_succ, Polynomial.coeff_sub, Polynomial.coeff_X_of_ne_one (by omega : k + 2 ≠ 1),
        sub_zero, add_zero, hN1 (k + 2)]
      simp [eVec, Polynomial.coeff_one, show k + 1 ≠ 0 by omega, show k + 3 ≠ 0 by omega]
  · rcases j with _ | k
    · simp only [Polynomial.coeff_smul, Polynomial.coeff_neg, Polynomial.coeff_C_zero, hN2 0]
      simp [eVec, Polynomial.coeff_one_zero, Polynomial.coeff_one, Polynomial.coeff_zero]
    · simp only [Polynomial.coeff_smul, Polynomial.coeff_neg, Polynomial.coeff_C_succ, hN2 (k + 1)]
      simp [eVec, Polynomial.coeff_one, show k + 1 ≠ 0 by omega, show k + 2 ≠ 0 by omega]

private lemma AOp_mulX2 (p : ℕ) (v : F p) :
    embedF p (AOp p (mulX2 p v)) = Matrix.mulVec (chiralAdjugate p) (embedF p (mulX2 p v)) := by
  have h : AOp p (mulX2 p v) = TOp p (mulX2 p v) :=
    F_ext (fun _ => by simp [AOp, mulX2]) (fun _ => rfl)
  rw [h, TOp_mulX2]

private lemma embedF_smul (p : ℕ) (c : ZMod p) (u : F p) :
    embedF p (c • u.1, c • u.2) = c • embedF p u := by
  funext i; refine ext_slice2 fun j => ?_
  fin_cases i
  · change slice2 p (embedF p (c • u.1, c • u.2) 0) j = slice2 p (c • embedF p u 0) j
    rw [slice2_embedF0, slice2_smul, slice2_embedF0]; split_ifs <;> simp [Polynomial.coeff_smul]
  · change slice2 p (embedF p (c • u.1, c • u.2) 1) j = slice2 p (c • embedF p u 1) j
    rw [slice2_embedF1, slice2_smul, slice2_embedF1]; split_ifs <;> simp [Polynomial.coeff_smul]

private lemma embedF_neg (p : ℕ) (u : F p) :
    embedF p (-u.1, -u.2) = -embedF p u := by
  funext i; refine ext_slice2 fun j => ?_
  fin_cases i
  · change slice2 p (embedF p (-u.1, -u.2) 0) j = slice2 p (-embedF p u 0) j
    rw [slice2_embedF0, slice2_neg, slice2_embedF0]; split_ifs <;> simp [Polynomial.coeff_neg]
  · change slice2 p (embedF p (-u.1, -u.2) 1) j = slice2 p (-embedF p u 1) j
    rw [slice2_embedF1, slice2_neg, slice2_embedF1]; split_ifs <;> simp [Polynomial.coeff_neg]

private lemma AInvOp_mulX2 (p : ℕ) (z : F p) :
    embedF p (AInvOp p (mulX2 p z)) =
      (4 : ZMod p)⁻¹ • Matrix.mulVec (chiral p) (embedF p (mulX2 p z)) := by
  have h : AInvOp p (mulX2 p z) =
      ((4 : ZMod p)⁻¹ • (NOp p (mulX2 p z)).1, (4 : ZMod p)⁻¹ • (NOp p (mulX2 p z)).2) :=
    F_ext (fun _ => by simp [AInvOp, NOp, mulX2]) (fun _ => by simp [AInvOp, NOp, mulX2])
  rw [h, embedF_smul, NOp_mulX2]

private lemma COp_BOp {p : ℕ} (hp : p.Prime) (hodd : Odd p) (z : F p) :
    let ip := innerF p (AStarInvOp p (eVec p)) z
    let ae := AOp p (eVec p)
    COp p (BOp p z) =
      (z.1 - Polynomial.C (mon1 p (-1) * ip) * ae.1,
       z.2 - Polynomial.C (mon1 p (-1) * ip) * ae.2) := by
  intro ip ae
  have hBstar : ∀ v : F p,
      AStarOp p (v.1 - Polynomial.C (mon1 p (-1) * v.1.coeff 0), v.2) =
        (-(BOp p (AOp p v)).1, -(BOp p (AOp p v)).2) := fun v =>
    innerF_eq_of_forall fun w => by
      have hB_adj : innerF p (v.1 - Polynomial.C (mon1 p (-1) * v.1.coeff 0), v.2) (AOp p w) =
          innerF p v (BOp p (AOp p w)) := by
        rw [show (v.1 - Polynomial.C (mon1 p (-1) * v.1.coeff 0), v.2) =
              (v.1 + -(Polynomial.C (mon1 p (-1) * v.1.coeff 0)), v.2 + 0) by ext <;> simp [sub_eq_add_neg],
            show BOp p (AOp p w) =
              ((AOp p w).1 + -(Polynomial.C (mon1 p 1 * (AOp p w).1.coeff 0)), (AOp p w).2 + 0) by
                ext <;> simp [BOp, sub_eq_add_neg],
            innerF_addL p v (-Polynomial.C (mon1 p (-1) * v.1.coeff 0), 0) (AOp p w),
            show (-Polynomial.C (mon1 p (-1) * v.1.coeff 0), (0 : Polynomial (R1 p))) = (-(Polynomial.C (mon1 p (-1) * v.1.coeff 0)), -0) by simp,
            innerF_negL p (Polynomial.C (mon1 p (-1) * v.1.coeff 0), 0) (AOp p w), innerF_CeL,
            innerF_addR p v (AOp p w) (-Polynomial.C (mon1 p 1 * (AOp p w).1.coeff 0), 0),
            show (-(Polynomial.C (mon1 p 1 * (AOp p w).1.coeff 0)), (0 : Polynomial (R1 p))) =
              (-(Polynomial.C (mon1 p 1 * (AOp p w).1.coeff 0) * (eVec p).1),
               -(Polynomial.C (mon1 p 1 * (AOp p w).1.coeff 0) * (eVec p).2)) by simp [eVec],
            innerF_negR p v (Polynomial.C (mon1 p 1 * (AOp p w).1.coeff 0) * (eVec p).1, Polynomial.C (mon1 p 1 * (AOp p w).1.coeff 0) * (eVec p).2),
            innerF_CR, innerF_eR]
        simp only [map_mul, bar1_mon1, neg_neg]; ring
      rw [innerF_AStarOp, hB_adj, ← TOp_eq_BOp_AOp, innerF_negL, ← TOp_eq_BOp_AOp, innerF_TOp_skew, neg_neg]
  have hBstar_inv : AStarInvOp p (BOp p z) =
      (-((AInvOp p z).1 - Polynomial.C (mon1 p (-1) * (AInvOp p z).1.coeff 0)), -(AInvOp p z).2) := by
    have h1 := hBstar (AInvOp p z)
    rw [AOp_AInvOp hp hodd z] at h1
    have h2 := congrArg (AStarInvOp p) h1
    rw [AStarInvOp_AStarOp hp hodd, AStarInvOp_neg] at h2
    exact F_ext (fun j => by simpa using congrArg (fun x : F p => -x.1.coeff j) h2.symm)
                (fun j => by simpa using congrArg (fun x : F p => -x.2.coeff j) h2.symm)
  have hv0 : (AInvOp p z).1.coeff 0 = ip := by
    dsimp only [ip]; rw [innerF_AStarInvOp, innerF_eL]
  rw [COp, hBstar_inv, AOp_neg p ((AInvOp p z).1 - Polynomial.C (mon1 p (-1) * (AInvOp p z).1.coeff 0), (AInvOp p z).2)]
  simp only [neg_neg]
  rw [show ((AInvOp p z).1 - Polynomial.C (mon1 p (-1) * (AInvOp p z).1.coeff 0), (AInvOp p z).2) =
        ((AInvOp p z).1 - Polynomial.C (mon1 p (-1) * ip) * (eVec p).1,
         (AInvOp p z).2 - Polynomial.C (mon1 p (-1) * ip) * (eVec p).2) by simp [eVec, hv0],
      AOp_sub p (AInvOp p z) (Polynomial.C (mon1 p (-1) * ip) * (eVec p).1, Polynomial.C (mon1 p (-1) * ip) * (eVec p).2),
      AOp_C, AOp_AInvOp hp hodd z]

private lemma det_one_add_vecMulVec_fin4 {R : Type*} [CommRing R] (u w : Fin 4 → R) :
    (1 + Matrix.vecMulVec u w).det = 1 + ∑ i : Fin 4, u i * w i := by
  have h1 := Matrix.det_succ_row_zero (1 + Matrix.vecMulVec u w)
  rw [h1, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl,
    show Fin.succAbove (0 : Fin 4) 0 = 1 by decide,
    show Fin.succAbove (0 : Fin 4) 1 = 2 by decide,
    show Fin.succAbove (0 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (1 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (1 : Fin 4) 1 = 2 by decide,
    show Fin.succAbove (1 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (2 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (2 : Fin 4) 1 = 1 by decide,
    show Fin.succAbove (2 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (3 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (3 : Fin 4) 1 = 1 by decide,
    show Fin.succAbove (3 : Fin 4) 2 = 2 by decide,
    show (0 : Fin 3).succ = 1 by decide,
    show (1 : Fin 3).succ = 2 by decide,
    show (2 : Fin 3).succ = 3 by decide]
  simp only [Fin.ext_iff, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, OfNat.ofNat_ne_zero, zero_ne_one, one_ne_zero,
    show (0 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide, show (0 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (1 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 3 by decide,
    ↓reduceIte]
  ring

private lemma not_rat_sq_inv_prime {p : ℕ} (hp : p.Prime) :
    ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ)⁻¹ := by
  rintro ⟨q, hq⟩
  have h1 : (q.num : ℚ) ^ 2 * (p : ℚ) = (q.den : ℚ) ^ 2 := by
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [(Rat.num_div_den q).symm, div_pow] at hq
    field_simp [hden_ne, hp_ne] at hq; linarith
  have h2 : q.num.natAbs ^ 2 * p = q.den ^ 2 := by
    have h1' : (q.num ^ 2 * (p : ℤ) : ℤ) = (q.den ^ 2 : ℤ) := by exact_mod_cast h1
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs h1'
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow (⟨q.num.natAbs ^ 2, by linarith⟩ : p ∣ q.den ^ 2)
  have h3 : q.num.natAbs ^ 2 = p * k ^ 2 :=
    Nat.eq_of_mul_eq_mul_right hp.pos (by rw [hk] at h2; linarith)
  exact hp.not_dvd_one (by rw [← q.reduced.gcd_eq_one]; exact Nat.dvd_gcd (hp.dvd_of_dvd_pow ⟨k ^ 2, h3⟩) ⟨k, hk⟩)

private lemma part6_7 {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (∀ k : ZMod p, k ≠ 0 →
      (∀ a₁ b₁ a₂ b₂ : F p,
        innerF p (rhoOp p k (a₁, b₁)).1 (rhoOp p k (a₂, b₂)).2 -
        innerF p (rhoOp p k (a₁, b₁)).2 (rhoOp p k (a₂, b₂)).1 =
          innerF p a₁ b₂ - innerF p b₁ a₂) ∧
      (∀ a b : F p,
        let E := EMat (2 • chiralM p k) (((2 : ZMod p)⁻¹) • chiralMInv p k)
        let ab2 := (mulX2 p (mulX2 p a), mulX2 p (mulX2 p b))
        let rab := rhoOp p k ab2
        Sum.elim (embedF p rab.1) (embedF p rab.2) =
          Matrix.mulVec E (Sum.elim (embedF p ab2.1) (embedF p ab2.2))) ∧
      (∀ a b : F p, rhoOp p k (rhoOp p k (a, b)) = (COp p a, CStarInvOp p b)) ∧
      (∀ f z : F p, innerF p (CStarInvOp p f) z = innerF p f (CInvOp p z)) ∧
      (∀ v : F p, CInvOp p (COp p v) = v) ∧
      (∀ v : F p, COp p (CInvOp p v) = v) ∧
      (∀ z : F p,
        let ip := innerF p (AStarInvOp p (eVec p)) z
        let ae := AOp p (eVec p)
        COp p (BOp p z) =
          (z.1 - Polynomial.C (mon1 p (-1) * ip) * ae.1,
           z.2 - Polynomial.C (mon1 p (-1) * ip) * ae.2)) ∧
      (∀ v : F p, COp p (mulX2 p (mulX2 p v)) = mulX2 p (mulX2 p v)) ∧
      (∀ v : F p, inFLt2 v → inFLt2 (COp p v) ∧ inFLt2 (CInvOp p v))) ∧
    (let u : Fin 4 → R1 p := fun i => -mon1 p (-1) * coordsLt2 p (AOp p (eVec p)) i
     let w : Fin 4 → R1 p := fun i => bar1 p (coordsLt2 p (AStarInvOp p (eVec p)) i)
     CLt2 p * BLt2 p = 1 + Matrix.vecMulVec u w ∧
     fMinus p * (CLt2 p).det = 1 - mon1 p (-1) ∧
     (CLt2 p).det = -mon1 p (-1) ∧
     ¬ ∃ q : ℚ, q ^ 2 = (p : ℚ)⁻¹) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsDomain (R1 p) := r1_isDomain hp
  have h4ne := four_ne_zero_zmod hp hodd
  have hAStar_R : ∀ f v : F p, innerF p (AOp p f) v = innerF p f (AStarOp p v) := fun f v => by
    have h := congrArg (bar1 p) (innerF_AStarOp p v f)
    rw [← innerF_conj, ← innerF_conj] at h; exact h.symm
  have hAe_lt2 : inFLt2 (AOp p (eVec p)) := fun j hj => by
    rw [AOp_eVec]; simp [Polynomial.coeff_C, show j ≠ 0 by omega]
  have hAse_lt2 : inFLt2 (AStarInvOp p (eVec p)) := fun j hj => by
    rw [AStarInvOp_eVec, AOp_eVec]
    simp [Polynomial.coeff_C, Polynomial.coeff_X, show j ≠ 0 by omega, show j ≠ 1 by omega, show 1 ≠ j by omega]
  have hC_C : ∀ (r : R1 p) (v : F p),
      COp p (Polynomial.C r * v.1, Polynomial.C r * v.2) =
        (Polynomial.C r * (COp p v).1, Polynomial.C r * (COp p v).2) := fun r v => by
    rw [COp, COp, AStarInvOp_C, AOp_C]; exact F_ext (fun _ => by simp) (fun _ => by simp)
  have hC_add : ∀ (a b : F p),
      COp p (a.1 + b.1, a.2 + b.2) = ((COp p a).1 + (COp p b).1, (COp p a).2 + (COp p b).2) := fun a b => by
    rw [COp, COp, COp, AStarInvOp_add, AOp_add]; exact F_ext (fun _ => by simp; ring) (fun _ => by simp; ring)
  have hCInv_COp : ∀ v : F p, CInvOp p (COp p v) = v := fun v => by
    rw [CInvOp, COp, AInvOp_neg, AInvOp_AOp hp hodd, AStarOp_neg, AStarOp_AStarInvOp hp hodd]
    exact F_ext (fun _ => by simp) (fun _ => by simp)
  have hCOp_CInv : ∀ v : F p, COp p (CInvOp p v) = v := fun v => by
    rw [COp, CInvOp, AStarInvOp_neg, AStarInvOp_AStarOp hp hodd, AOp_neg, AOp_AInvOp hp hodd]
    exact F_ext (fun _ => by simp) (fun _ => by simp)
  have hCStar_adj : ∀ f z : F p, innerF p (CStarInvOp p f) z = innerF p f (CInvOp p z) := fun f z => by
    rw [CStarInvOp, CInvOp, innerF_negL, innerF_negR, innerF_AStarInvOp, hAStar_R]
  have hCOp_x22 : ∀ v : F p, COp p (mulX2 p (mulX2 p v)) = mulX2 p (mulX2 p v) := fun v => by
    have hB : BOp p (mulX2 p (mulX2 p v)) = mulX2 p (mulX2 p v) :=
      F_ext (fun _ => by simp [BOp, mulX2]) (fun _ => rfl)
    have hip0 : innerF p (AStarInvOp p (eVec p)) (mulX2 p (mulX2 p v)) = 0 := by
      let N := max v.1.natDegree v.2.natDegree + 4
      rw [innerF_eq_sum_range p _ _ N
        (fun j hj => (hAse_lt2 j (by omega)).1)
        (fun j hj => (hAse_lt2 j (by omega)).2)
        (fun j hj => by
          rcases j with _ | _ | k
          · omega
          · omega
          · dsimp only [mulX2]; rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
        (fun j hj => by
          rcases j with _ | _ | k
          · omega
          · omega
          · dsimp only [mulX2]; rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))]
      have ht1 : ∀ j, bar1 p ((AStarInvOp p (eVec p)).1.coeff j) * (mulX2 p (mulX2 p v)).1.coeff j = 0 := by
        intro j; by_cases h : j < 2
        · interval_cases j <;> simp [mulX2]
        · rw [(hAse_lt2 j (by omega)).1, map_zero, zero_mul]
      have ht2 : ∀ j, bar1 p ((AStarInvOp p (eVec p)).2.coeff j) * (mulX2 p (mulX2 p v)).2.coeff j = 0 := by
        intro j; by_cases h : j < 2
        · interval_cases j <;> simp [mulX2]
        · rw [(hAse_lt2 j (by omega)).2, map_zero, zero_mul]
      simp [ht1, ht2]
    have := COp_BOp hp hodd (mulX2 p (mulX2 p v))
    rw [hB, hip0] at this
    simpa using this
  have hCb_lt2 : ∀ b : Fin 4, inFLt2 (COp p (basisLt2 p b)) := fun b => by
    by_cases hb : b = 0
    · subst hb
      have hBe : BOp p (eVec p) = (Polynomial.C (fMinus p) * (eVec p).1, Polynomial.C (fMinus p) * (eVec p).2) :=
        F_ext (fun j => by rcases j with _ | k <;> simp [BOp, eVec, fMinus]) (fun _ => by simp [BOp, eVec])
      have hCB := COp_BOp hp hodd (eVec p)
      rw [hBe, hC_C] at hCB
      intro j hj
      have h1 := congrArg (fun x : F p => x.1.coeff j) hCB
      have h2 := congrArg (fun x : F p => x.2.coeff j) hCB
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, (hAe_lt2 j hj).1, (hAe_lt2 j hj).2,
        mul_zero, sub_zero, eVec, Polynomial.coeff_one, show j ≠ 0 by omega, ↓reduceIte,
        Polynomial.coeff_zero] at h1 h2
      have hAe1 : (AOp p (1, 0)).1.coeff j = 0 := (hAe_lt2 j hj).1
      have hAe2 : (AOp p (1, 0)).2.coeff j = 0 := (hAe_lt2 j hj).2
      rw [hAe1, mul_zero, sub_zero] at h1
      rw [hAe2, mul_zero, sub_zero] at h2
      exact ⟨(mul_eq_zero.mp h1).resolve_left (fMinus_ne_zero hp),
             (mul_eq_zero.mp h2).resolve_left (fMinus_ne_zero hp)⟩
    · have hB_eq : BOp p (basisLt2 p b) = basisLt2 p b := by
        fin_cases b
        · exact absurd rfl hb
        · exact F_ext (fun _ => by simp [BOp, basisLt2]) (fun _ => by simp [BOp, basisLt2])
        · exact F_ext (fun _ => by simp [BOp, basisLt2]) (fun _ => by simp [BOp, basisLt2])
        · exact F_ext (fun _ => by simp [BOp, basisLt2]) (fun _ => by simp [BOp, basisLt2])
      have hb_lt2 : inFLt2 (basisLt2 p b) := fun k hk => by
        fin_cases b <;> simp [basisLt2, Polynomial.coeff_one, Polynomial.coeff_X,
          show k ≠ 0 by omega, show k ≠ 1 by omega, show 1 ≠ k by omega]
      have hCB := COp_BOp hp hodd (basisLt2 p b)
      rw [hB_eq] at hCB
      intro j hj
      have h1 := congrArg (fun x : F p => x.1.coeff j) hCB
      have h2 := congrArg (fun x : F p => x.2.coeff j) hCB
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, (hAe_lt2 j hj).1, (hAe_lt2 j hj).2,
        (hb_lt2 j hj).1, (hb_lt2 j hj).2, mul_zero, sub_zero] at h1 h2
      exact ⟨h1, h2⟩
  have hlt2_expand : ∀ x : F p, inFLt2 x →
      x = (Polynomial.C (coordsLt2 p x 0) * (basisLt2 p 0).1 +
           Polynomial.C (coordsLt2 p x 1) * (basisLt2 p 1).1 +
           Polynomial.C (coordsLt2 p x 2) * (basisLt2 p 2).1 +
           Polynomial.C (coordsLt2 p x 3) * (basisLt2 p 3).1,
           Polynomial.C (coordsLt2 p x 0) * (basisLt2 p 0).2 +
           Polynomial.C (coordsLt2 p x 1) * (basisLt2 p 1).2 +
           Polynomial.C (coordsLt2 p x 2) * (basisLt2 p 2).2 +
           Polynomial.C (coordsLt2 p x 3) * (basisLt2 p 3).2) := fun x hx =>
    F_ext (fun j => by
      rcases j with _ | _ | k
      · simp [coordsLt2, basisLt2]
      · simp [coordsLt2, basisLt2]
      · simp [coordsLt2, basisLt2, Polynomial.coeff_X, (hx (k + 2) (by omega)).1,
          show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega])
    (fun j => by
      rcases j with _ | _ | k
      · simp [coordsLt2, basisLt2]
      · simp [coordsLt2, basisLt2]
      · simp [coordsLt2, basisLt2, Polynomial.coeff_X, (hx (k + 2) (by omega)).2,
          show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega])
  have hC_add' : ∀ a1 a2 b1 b2 : Polynomial (R1 p),
      COp p (a1 + a2, b1 + b2) = ((COp p (a1, b1)).1 + (COp p (a2, b2)).1, (COp p (a1, b1)).2 + (COp p (a2, b2)).2) :=
    fun a1 a2 b1 b2 => hC_add (a1, b1) (a2, b2)
  have hC_lin : ∀ v : F p, inFLt2 v →
      COp p v =
        (((Polynomial.C (coordsLt2 p v 0) * (COp p (basisLt2 p 0)).1 +
           Polynomial.C (coordsLt2 p v 1) * (COp p (basisLt2 p 1)).1) +
          Polynomial.C (coordsLt2 p v 2) * (COp p (basisLt2 p 2)).1) +
         Polynomial.C (coordsLt2 p v 3) * (COp p (basisLt2 p 3)).1,
         ((Polynomial.C (coordsLt2 p v 0) * (COp p (basisLt2 p 0)).2 +
           Polynomial.C (coordsLt2 p v 1) * (COp p (basisLt2 p 1)).2) +
          Polynomial.C (coordsLt2 p v 2) * (COp p (basisLt2 p 2)).2) +
         Polynomial.C (coordsLt2 p v 3) * (COp p (basisLt2 p 3)).2) := fun v hv => by
    have hv_e := hlt2_expand v hv
    calc COp p v
      _ = COp p ((Polynomial.C (coordsLt2 p v 0) * (basisLt2 p 0).1 +
            Polynomial.C (coordsLt2 p v 1) * (basisLt2 p 1).1 +
            Polynomial.C (coordsLt2 p v 2) * (basisLt2 p 2).1) +
            Polynomial.C (coordsLt2 p v 3) * (basisLt2 p 3).1,
           (Polynomial.C (coordsLt2 p v 0) * (basisLt2 p 0).2 +
            Polynomial.C (coordsLt2 p v 1) * (basisLt2 p 1).2 +
            Polynomial.C (coordsLt2 p v 2) * (basisLt2 p 2).2) +
            Polynomial.C (coordsLt2 p v 3) * (basisLt2 p 3).2) := by rw [← hv_e]
      _ = _ := by
        rw [hC_add', hC_add', hC_add', hC_C, hC_C, hC_C, hC_C]
  have hC_lt2 : ∀ v : F p, inFLt2 v → inFLt2 (COp p v) := fun v hv j hj => by
    rw [hC_lin v hv]

    exact ⟨by simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        (hCb_lt2 0 j hj).1, (hCb_lt2 1 j hj).1, (hCb_lt2 2 j hj).1, (hCb_lt2 3 j hj).1,
        mul_zero, add_zero],
      by simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        (hCb_lt2 0 j hj).2, (hCb_lt2 1 j hj).2, (hCb_lt2 2 j hj).2, (hCb_lt2 3 j hj).2,
        mul_zero, add_zero]⟩
  have hCB_mat :
      let u : Fin 4 → R1 p := fun i => -mon1 p (-1) * coordsLt2 p (AOp p (eVec p)) i
      let w : Fin 4 → R1 p := fun i => bar1 p (coordsLt2 p (AStarInvOp p (eVec p)) i)
      CLt2 p * BLt2 p = 1 + Matrix.vecMulVec u w := by
    intro u w; funext i j
    have hBj : BOp p (basisLt2 p j) =
        (Polynomial.C (BLt2 p j j) * (basisLt2 p j).1, Polynomial.C (BLt2 p j j) * (basisLt2 p j).2) := by
      fin_cases j
      · exact F_ext (fun k => by rcases k with _ | m <;> simp [BOp, basisLt2, BLt2, fMinus]) (fun _ => by simp [BOp, basisLt2, BLt2])
      · exact F_ext (fun _ => by simp [BOp, basisLt2, BLt2]) (fun _ => by simp [BOp, basisLt2, BLt2])
      · exact F_ext (fun _ => by simp [BOp, basisLt2, BLt2]) (fun _ => by simp [BOp, basisLt2, BLt2])
      · exact F_ext (fun _ => by simp [BOp, basisLt2, BLt2]) (fun _ => by simp [BOp, basisLt2, BLt2])
    have hLHS : (CLt2 p * BLt2 p) i j = coordsLt2 p (COp p (BOp p (basisLt2 p j))) i := by
      rw [hBj, hC_C]
      simp only [Matrix.mul_apply, BLt2, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, CLt2, Matrix.of_apply]
      fin_cases i <;> simp [coordsLt2, Polynomial.coeff_C_mul, mul_comm]
    rw [hLHS, COp_BOp hp hodd (basisLt2 p j)]
    have hip_j : innerF p (AStarInvOp p (eVec p)) (basisLt2 p j) = w j := by
      rw [innerF_eq_sum_range p _ _ 2
        (fun k hk => (hAse_lt2 k hk).1) (fun k hk => (hAse_lt2 k hk).2)
        (fun k hk => by fin_cases j <;> simp [basisLt2, Polynomial.coeff_one, Polynomial.coeff_X] <;> omega)
        (fun k hk => by fin_cases j <;> simp [basisLt2, Polynomial.coeff_one, Polynomial.coeff_X] <;> omega)]
      fin_cases j <;> simp [w, coordsLt2, basisLt2, Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X]
    rw [hip_j]
    have hsub : ∀ (a b : F p) (c : R1 p),
        coordsLt2 p (a.1 - Polynomial.C c * b.1, a.2 - Polynomial.C c * b.2) i =
          coordsLt2 p a i - c * coordsLt2 p b i := fun a b c => by
      fin_cases i <;> simp [coordsLt2, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hbas : coordsLt2 p (basisLt2 p j) i = (1 : Matrix (Fin 4) (Fin 4) (R1 p)) i j := by
      fin_cases i <;> fin_cases j <;>
        simp [coordsLt2, basisLt2, Matrix.one_apply, Polynomial.coeff_one, Polynomial.coeff_X, Fin.ext_iff]
    rw [hsub, hbas]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, u]
    ring
  have hf_det : fMinus p * (CLt2 p).det = 1 - mon1 p (-1) := by
    let u : Fin 4 → R1 p := fun i => -mon1 p (-1) * coordsLt2 p (AOp p (eVec p)) i
    let w : Fin 4 → R1 p := fun i => bar1 p (coordsLt2 p (AStarInvOp p (eVec p)) i)
    have hdetM := congrArg Matrix.det hCB_mat
    rw [Matrix.det_mul, show (BLt2 p).det = fMinus p by simp [BLt2, Matrix.det_diagonal, Fin.prod_univ_four],
      det_one_add_vecMulVec_fin4] at hdetM
    have hip : ∑ i : Fin 4, bar1 p (coordsLt2 p (AStarInvOp p (eVec p)) i) *
        coordsLt2 p (AOp p (eVec p)) i = innerF p (AStarInvOp p (eVec p)) (AOp p (eVec p)) := by
      rw [innerF_eq_sum_range p _ _ 2
        (fun k hk => (hAse_lt2 k hk).1) (fun k hk => (hAse_lt2 k hk).2)
        (fun k hk => (hAe_lt2 k hk).1) (fun k hk => (hAe_lt2 k hk).2)]
      simp [coordsLt2, Fin.sum_univ_four, Finset.sum_range_succ]; ring
    have h1 : innerF p (AStarInvOp p (eVec p)) (AOp p (eVec p)) = 1 := by
      rw [innerF_AStarInvOp, AInvOp_AOp hp hodd, innerF_eL]; simp [eVec]
    have hdot : ∑ i : Fin 4, u i * w i = -mon1 p (-1) := by
      rw [show (∑ i : Fin 4, u i * w i) = -mon1 p (-1) *
          ∑ i : Fin 4, bar1 p (coordsLt2 p (AStarInvOp p (eVec p)) i) *
            coordsLt2 p (AOp p (eVec p)) i by
        rw [Finset.mul_sum]; congr 1; ext i; dsimp only [u, w]; ring, hip, h1, mul_one]
    rw [hdot] at hdetM; rw [mul_comm, hdetM]; ring
  have hdetC : (CLt2 p).det = -mon1 p (-1) := by
    have hfac : fMinus p * ((CLt2 p).det + mon1 p (-1)) = 0 := by
      rw [mul_add, hf_det]
      simp only [fMinus]
      linear_combination -(r1_x_mul_xi p)
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (fMinus_ne_zero hp))
  have hCinv_lt2 : ∀ v : F p, inFLt2 v → inFLt2 (CInvOp p v) := fun v hv => by
    have hdet_unit : IsUnit (CLt2 p).det := by
      rw [hdetC]; exact ⟨⟨-mon1 p (-1), -mon1 p 1, by simp [r1_xi_mul_x], by simp [r1_x_mul_xi]⟩, rfl⟩
    let d := Matrix.mulVec (CLt2 p)⁻¹ (coordsLt2 p v)
    let w : F p := (Polynomial.C (d 0) + Polynomial.C (d 2) * Polynomial.X,
                    Polynomial.C (d 1) + Polynomial.C (d 3) * Polynomial.X)
    have hw_lt2 : inFLt2 w := fun j hj => by
      simp [w, Polynomial.coeff_C, Polynomial.coeff_X, show j ≠ 0 by omega, show j ≠ 1 by omega, show 1 ≠ j by omega]
    have hCw : COp p w = v := by
      have hcw_lt2 := hC_lt2 w hw_lt2
      have hcoord : coordsLt2 p (COp p w) = Matrix.mulVec (CLt2 p) (coordsLt2 p w) := by
        funext i; rw [hC_lin w hw_lt2]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, CLt2, Matrix.of_apply]
        fin_cases i <;> simp [coordsLt2, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc] <;> ring
      have hco : coordsLt2 p (COp p w) = coordsLt2 p v := by
        rw [hcoord, show coordsLt2 p w = d from by funext i; fin_cases i <;> simp [coordsLt2, w],
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (CLt2 p) hdet_unit, Matrix.one_mulVec]
      exact F_ext
        (fun j => by
          rcases j with _ | _ | k
          · exact congrFun hco 0
          · exact congrFun hco 2
          · rw [(hcw_lt2 (k + 2) (by omega)).1, (hv (k + 2) (by omega)).1])
        (fun j => by
          rcases j with _ | _ | k
          · exact congrFun hco 1
          · exact congrFun hco 3
          · rw [(hcw_lt2 (k + 2) (by omega)).2, (hv (k + 2) (by omega)).2])
    rw [← hCw, hCInv_COp]; exact hw_lt2
  constructor
  · intro k hk
    have h4k_ne : (4 * k : ZMod p) ≠ 0 := mul_ne_zero h4ne hk
    have hsk : -((4 * k)⁻¹) * (4 * k) = -1 := by rw [neg_mul, inv_mul_cancel₀ h4k_ne]
    have hsk' : (4 * k) * -((4 * k)⁻¹) = -1 := by rw [mul_neg, mul_inv_cancel₀ h4k_ne]
    refine ⟨?_, ?_, ?_, hCStar_adj, hCInv_COp, hCOp_CInv, COp_BOp hp hodd, hCOp_x22,
      fun v hv => ⟨hC_lt2 v hv, hCinv_lt2 v hv⟩⟩
    · intro a₁ b₁ a₂ b₂
      simp only [rhoOp, innerF_smulL, innerF_smulR, smul_smul, hsk, hsk', neg_one_smul]
      rw [hAStar_R, AStarOp_AStarInvOp hp hodd,
          innerF_AStarInvOp p a₁ (AOp p b₂), AInvOp_AOp hp hodd]
      ring
    · intro a b
      obtain ⟨_, _, _, hEeq, _, _, _, _, _, _⟩ := part3_Zp_isa_one_copy hp hodd k hk
      have hAs_x2 : embedF p (AStarInvOp p (mulX2 p (mulX2 p a))) =
          -((4 : ZMod p)⁻¹ • Matrix.mulVec (chiral p) (embedF p (mulX2 p (mulX2 p a)))) := by
        have h1 : AStarInvOp p (mulX2 p (mulX2 p a)) =
            (-((4 : ZMod p)⁻¹ • (NOp p (mulX2 p (mulX2 p a))).1),
             -((4 : ZMod p)⁻¹ • (NOp p (mulX2 p (mulX2 p a))).2)) := by
          have hip0 : innerF p (hAinv p) (mulX2 p (mulX2 p a)) = 0 := by
            let N := max a.1.natDegree a.2.natDegree + 4
            rw [innerF_eq_sum_range p _ _ N
              (fun j hj => by simp [hAinv, Polynomial.coeff_C, Polynomial.coeff_X, show j ≠ 0 by omega, show j ≠ 1 by omega, show 1 ≠ j by omega])
              (fun j hj => by simp [hAinv, Polynomial.coeff_C, show j ≠ 0 by omega])
              (fun j hj => by
                rcases j with _ | _ | k
                · omega
                · omega
                · dsimp only [mulX2]; rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
                  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
              (fun j hj => by
                rcases j with _ | _ | k
                · omega
                · omega
                · dsimp only [mulX2]; rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
                  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))]
            have ht1 : ∀ j, bar1 p ((hAinv p).1.coeff j) * (mulX2 p (mulX2 p a)).1.coeff j = 0 := by
              intro j; by_cases h : j < 2
              · interval_cases j <;> simp [mulX2]
              · simp [hAinv, Polynomial.coeff_C, Polynomial.coeff_X, show j ≠ 0 by omega, show j ≠ 1 by omega, show 1 ≠ j by omega]
            have ht2 : ∀ j, bar1 p ((hAinv p).2.coeff j) * (mulX2 p (mulX2 p a)).2.coeff j = 0 := by
              intro j; by_cases h : j < 2
              · interval_cases j <;> simp [mulX2]
              · simp [hAinv, Polynomial.coeff_C, show j ≠ 0 by omega]
            simp [ht1, ht2]
          exact F_ext (fun _ => by simp [AStarInvOp, NOp, hip0]) (fun _ => by simp [AStarInvOp, NOp])
        rw [h1, embedF_neg p ((4 : ZMod p)⁻¹ • (NOp p (mulX2 p (mulX2 p a))).1, (4 : ZMod p)⁻¹ • (NOp p (mulX2 p (mulX2 p a))).2), embedF_smul p (4 : ZMod p)⁻¹ (NOp p (mulX2 p (mulX2 p a))), NOp_mulX2]
      simp only [rhoOp, hEeq, embedF_smul, AOp_mulX2, hAs_x2]
      funext i; cases i with
      | inl x =>
        fin_cases x <;>
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
            Matrix.zero_apply, Matrix.smul_apply, Matrix.neg_apply, Pi.smul_apply, Pi.neg_apply,
            Sum.elim_inl, Sum.elim_inr, Fin.isValue, Fin.zero_eta, Fin.mk_one,
            one_mul, zero_mul, add_zero, zero_add, ↓reduceIte,
            show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] <;>
          simp only [smul_neg, neg_smul, smul_add, neg_add, smul_mul_assoc, mul_neg, neg_mul, smul_smul] <;>
          try ring
      | inr x =>
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          add_zero, zero_add, Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.smul_apply,
          Pi.smul_apply, Pi.neg_apply]
        simp only [mul_neg, neg_mul, smul_mul_assoc, smul_add, smul_neg, smul_smul,
          show (4 * k : ZMod p) * (4 : ZMod p)⁻¹ = k by field_simp [h4ne]]
        abel
    · intro a b
      simp only [rhoOp, AOp_smul, AStarInvOp_smul, smul_smul, hsk, hsk', neg_one_smul, COp, CStarInvOp]
  · exact ⟨hCB_mat, hf_det, hdetC, not_rat_sq_inv_prime hp⟩

end OMA.P_arxiv_2610_40235_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40235_c2.main := by
  intro p hp hodd
  obtain ⟨h6, h7⟩ := OMA.P_arxiv_2610_40235_c2.part6_7 hp hodd
  refine ⟨OMA.P_arxiv_2610_40235_c2.chiral_mul_adj p,
    fun n M Minv hanti hMM hMMinv => OMA.P_arxiv_2610_40235_c2.part2_matrix_isa hp hodd n M Minv hanti hMM hMMinv,
    fun k hk => OMA.P_arxiv_2610_40235_c2.part3_Zp_isa_one_copy hp hodd k hk,
    ⟨OMA.P_arxiv_2610_40235_c2.TOp_coeff p,
     OMA.P_arxiv_2610_40235_c2.TOp_mulX2 p,
     OMA.P_arxiv_2610_40235_c2.innerF_TOp_skew p,
     OMA.P_arxiv_2610_40235_c2.TOp_injective hp hodd,
     OMA.P_arxiv_2610_40235_c2.TOp_image_iff hp hodd,
     fun w r hr => OMA.P_arxiv_2610_40235_c2.TOp_right_inv hp hodd w r hr,
     OMA.P_arxiv_2610_40235_c2.coker_TOp_equiv hp hodd⟩,
    ⟨OMA.P_arxiv_2610_40235_c2.TOp_eq_BOp_AOp p,
     OMA.P_arxiv_2610_40235_c2.AInvOp_AOp hp hodd,
     OMA.P_arxiv_2610_40235_c2.AOp_AInvOp hp hodd,
     OMA.P_arxiv_2610_40235_c2.AOp_mulX2 p,
     OMA.P_arxiv_2610_40235_c2.AInvOp_mulX2 p,
     OMA.P_arxiv_2610_40235_c2.innerF_AStarOp p,
     OMA.P_arxiv_2610_40235_c2.innerF_AStarInvOp p,
     OMA.P_arxiv_2610_40235_c2.AOp_eVec p,
     OMA.P_arxiv_2610_40235_c2.AStarInvOp_eVec p,
     fun j hj => by rw [OMA.P_arxiv_2610_40235_c2.AOp_eVec]; simp [Polynomial.coeff_C, show j ≠ 0 by omega],
     fun j hj => by rw [OMA.P_arxiv_2610_40235_c2.AStarInvOp_eVec, OMA.P_arxiv_2610_40235_c2.AOp_eVec]; simp [Polynomial.coeff_C, Polynomial.coeff_X, show j ≠ 0 by omega, show j ≠ 1 by omega, show 1 ≠ j by omega]⟩,
    h6,
    h7⟩
