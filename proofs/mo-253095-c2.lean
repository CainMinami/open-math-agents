import OMAStatements.S_mo_253095_c2

/-!
# 实正交设计与 Hurwitz–Radon 矩阵族

以下矩阵族的构造、正规化及维数整除证明节选并修改自
Samuel Schlesinger, CslibFrontier/Foundations/Algebra/HurwitzRadon/
Basic.lean and RadonHurwitz.lean
https://github.com/cslib-community/cslib-frontier/tree/57deffba5aa1438aa6968467c097315681bf5033
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license (full text below).
修改包括合并依赖、精简至所需引理、适配 Mathlib 和直接使用复数域。
另证设计与矩阵族之间的双向转换，特别是构造中每个条目的符号及下标限制。
-/

namespace OrthogonalDesign253095

open OMA.S_mo_253095_c2

universe u

/-- A Hurwitz matrix system of size `s` in `M_n(R)`: pairwise anticommuting skew-symmetric
matrices whose squares all equal `-1`. -/
structure IsHurwitzSystem {R : Type u} [CommRing R] {s n : ℕ}
    (A : Fin s → Matrix (Fin n) (Fin n) R) : Prop where
  /-- Each matrix in the system is skew-symmetric (`A_iᵀ = -A_i`). -/
  transpose_eq_neg : ∀ i : Fin s, (A i).transpose = -A i
  /-- Each matrix in the system squares to `-1` (`A_i² = -1`). -/
  mul_self : ∀ i : Fin s, A i * A i = -1
  /-- Distinct matrices in the system anticommute (`A_i A_j = -A_j A_i`). -/
  anticomm : ∀ i j : Fin s, i ≠ j → A i * A j = -(A j * A i)

/-- Base change of a Hurwitz system along any ring homomorphism `f : R →+* S`. -/
theorem IsHurwitzSystem.map {R S : Type*} [CommRing R] [CommRing S] {s n : ℕ}
    {A : Fin s → Matrix (Fin n) (Fin n) R} (hA : IsHurwitzSystem A) (f : R →+* S) :
    IsHurwitzSystem (fun i => (A i).map f) where
  transpose_eq_neg i := by
    calc
      ((A i).map f).transpose = (A i).transpose.map f := rfl
      _ = (-A i).map f := by rw [hA.transpose_eq_neg i]
      _ = -((A i).map f) := Matrix.map_neg f (map_neg f) (A i)
  mul_self i := by
    calc
      (A i).map f * (A i).map f = (A i * A i).map f := (Matrix.map_mul (f := f)).symm
      _ = (-1 : Matrix (Fin n) (Fin n) R).map f := by rw [hA.mul_self i]
      _ = -1 := by
        rw [Matrix.map_neg f (map_neg f), Matrix.map_one f (map_zero f) (map_one f)]
  anticomm i j hij := by
    calc
      (A i).map f * (A j).map f = (A i * A j).map f := (Matrix.map_mul (f := f)).symm
      _ = (-(A j * A i)).map f := by rw [hA.anticomm i j hij]
      _ = -((A j).map f * (A i).map f) := by
        rw [Matrix.map_neg f (map_neg f), Matrix.map_mul]

/-- Minimal `2`-adic exponent of `n` required for a Hurwitz system of `s` matrices:
`4 (s / 8) + [0, 1, 2, 2, 3, 3, 3, 3][s % 8]`. -/
def hurwitzMinExp (s : ℕ) : ℕ :=
  4 * (s / 8) +
    if s % 8 = 0 then 0
    else if s % 8 = 1 then 1
    else if s % 8 ≤ 3 then 2
    else 3

private theorem hurwitzMinExp_le_iff (s v : ℕ) :
    hurwitzMinExp s ≤ v ↔ s + 1 ≤ 8 * (v / 4) + 2 ^ (v % 4) := by
  unfold hurwitzMinExp
  have hs_div : s = 8 * (s / 8) + s % 8 := (Nat.div_add_mod s 8).symm
  have hv_div : v = 4 * (v / 4) + v % 4 := (Nat.div_add_mod v 4).symm
  have hs_lt : s % 8 < 8 := Nat.mod_lt s (by decide)
  have hv_lt : v % 4 < 4 := Nat.mod_lt v (by decide)
  have hc : s % 8 = 0 ∨ s % 8 = 1 ∨ s % 8 = 2 ∨ s % 8 = 3 ∨
      s % 8 = 4 ∨ s % 8 = 5 ∨ s % 8 = 6 ∨ s % 8 = 7 := by omega
  have hb : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc <;>
    rcases hb with hb | hb | hb | hb <;>
    rw [hc, hb] <;> norm_num <;> omega

/-! ### 用 Kronecker 积构造整数矩阵族 -/

private def j2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
private def p2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
private def q2Int : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

private theorem j2Int_transpose : j2Int.transpose = -j2Int := by decide
private theorem j2Int_mul_self : j2Int * j2Int = -1 := by decide
private theorem p2Int_transpose : p2Int.transpose = p2Int := by decide
private theorem p2Int_mul_self : p2Int * p2Int = 1 := by decide
private theorem q2Int_transpose : q2Int.transpose = q2Int := by decide
private theorem q2Int_mul_self : q2Int * q2Int = 1 := by decide
private theorem j2Int_mul_p2Int : j2Int * p2Int = -(p2Int * j2Int) := by decide
private theorem j2Int_mul_q2Int : j2Int * q2Int = -(q2Int * j2Int) := by decide
private theorem p2Int_mul_q2Int : p2Int * q2Int = -(q2Int * p2Int) := by decide

section KroneckerInt

variable {m n : ℕ}

private def kronFin (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℤ :=
  (Matrix.kroneckerMap (· * ·) A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

private theorem kronFin_transpose (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    (kronFin A B).transpose = kronFin A.transpose B.transpose := rfl

private theorem kronFin_neg_left (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    kronFin (-A) B = -kronFin A B := by
  ext i j
  simp [kronFin]

private theorem kronFin_neg_right (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) :
    kronFin A (-B) = -kronFin A B := by
  ext i j
  simp [kronFin]

private theorem kronFin_one :
    kronFin (1 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  unfold kronFin
  rw [Matrix.one_kronecker_one]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

private theorem kronFin_mul (A₁ A₂ : Matrix (Fin m) (Fin m) ℤ) (B₁ B₂ : Matrix (Fin n) (Fin n) ℤ) :
    kronFin A₁ B₁ * kronFin A₂ B₂ = kronFin (A₁ * A₂) (B₁ * B₂) := by
  unfold kronFin
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

private def reindexMat (h : m = n) (M : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  M.submatrix (finCongr h.symm) (finCongr h.symm)

private theorem isHurwitzSystem_reindex {s : ℕ} (h : m = n)
    {A : Fin s → Matrix (Fin m) (Fin m) ℤ} (hA : IsHurwitzSystem A) :
    IsHurwitzSystem (fun i => reindexMat h (A i)) := by
  subst h
  simpa only [reindexMat, finCongr_refl, Equiv.coe_refl, Matrix.submatrix_id_id] using hA

private theorem isHurwitzSystem_kron_one {s : ℕ}
    {A : Fin s → Matrix (Fin m) (Fin m) ℤ} (hA : IsHurwitzSystem A) :
    IsHurwitzSystem (fun i => kronFin (A i) (1 : Matrix (Fin n) (Fin n) ℤ)) where
  transpose_eq_neg i := by
    rw [kronFin_transpose, hA.transpose_eq_neg i, Matrix.transpose_one, kronFin_neg_left]
  mul_self i := by
    rw [kronFin_mul, hA.mul_self i, Matrix.one_mul, kronFin_neg_left, kronFin_one]
  anticomm i j hij := by
    rw [kronFin_mul, kronFin_mul, hA.anticomm i j hij, Matrix.one_mul, kronFin_neg_left]

end KroneckerInt

private def a4Int : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
  ![kronFin j2Int 1, kronFin p2Int j2Int, kronFin q2Int j2Int]

private def b4Int : Fin 3 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
  ![kronFin 1 j2Int, kronFin j2Int p2Int, kronFin j2Int q2Int]

private theorem a4Int_isHurwitz : IsHurwitzSystem a4Int where
  transpose_eq_neg i := by
    fin_cases i <;>
      simp [-Nat.reduceMul, a4Int, kronFin_transpose, kronFin_neg_left, kronFin_neg_right,
        j2Int_transpose, p2Int_transpose, q2Int_transpose]
  mul_self i := by
    fin_cases i <;>
      simp [-Nat.reduceMul, a4Int, kronFin_mul, kronFin_neg_left, kronFin_neg_right, kronFin_one,
        j2Int_mul_self, p2Int_mul_self, q2Int_mul_self]
  anticomm i j hij := by
    fin_cases i <;> fin_cases j <;>
      simp_all [-Nat.reduceMul, a4Int, kronFin_mul, kronFin_neg_left,
        j2Int_mul_p2Int, j2Int_mul_q2Int, p2Int_mul_q2Int]

private theorem b4Int_isHurwitz : IsHurwitzSystem b4Int where
  transpose_eq_neg i := by
    fin_cases i <;>
      simp [-Nat.reduceMul, b4Int, kronFin_transpose, kronFin_neg_left, kronFin_neg_right,
        j2Int_transpose, p2Int_transpose, q2Int_transpose]
  mul_self i := by
    fin_cases i <;>
      simp [-Nat.reduceMul, b4Int, kronFin_mul, kronFin_neg_left, kronFin_neg_right, kronFin_one,
        j2Int_mul_self, p2Int_mul_self, q2Int_mul_self]
  anticomm i j hij := by
    fin_cases i <;> fin_cases j <;>
      simp_all [-Nat.reduceMul, b4Int, kronFin_mul, kronFin_neg_right,
        j2Int_mul_p2Int, j2Int_mul_q2Int, p2Int_mul_q2Int]

private theorem a4Int_comm_b4Int (i j : Fin 3) : a4Int i * b4Int j = b4Int j * a4Int i := by
  fin_cases i <;> fin_cases j <;>
    simp [-Nat.reduceMul, a4Int, b4Int, kronFin_mul, kronFin_neg_left, kronFin_neg_right,
      j2Int_mul_p2Int, j2Int_mul_q2Int]

private def c8Int : Fin 7 → Matrix (Fin (2 * (2 * 2))) (Fin (2 * (2 * 2))) ℤ :=
  Fin.cases (kronFin j2Int 1)
    (fun k => Fin.addCases (m := 3) (n := 3)
      (fun i => kronFin p2Int (a4Int i)) (fun i => kronFin q2Int (b4Int i)) (finCongr rfl k))

private theorem c8Int_isHurwitz : IsHurwitzSystem c8Int where
  transpose_eq_neg i := by
    induction i using Fin.cases with
    | zero => simp [-Nat.reduceMul, c8Int, kronFin_transpose, j2Int_transpose, kronFin_neg_left]
    | succ k =>
      simp only [c8Int, Fin.cases_succ]
      generalize (finCongr rfl k : Fin (3 + 3)) = k'
      induction k' using Fin.addCases with
      | left a =>
        simp [-Nat.reduceMul, kronFin_transpose, p2Int_transpose,
          a4Int_isHurwitz.transpose_eq_neg a, kronFin_neg_right]
      | right b =>
        simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_transpose, q2Int_transpose,
          b4Int_isHurwitz.transpose_eq_neg b, kronFin_neg_right]
  mul_self i := by
    induction i using Fin.cases with
    | zero => simp [-Nat.reduceMul, c8Int, kronFin_mul, j2Int_mul_self, kronFin_neg_left,
        kronFin_one]
    | succ k =>
      simp only [c8Int, Fin.cases_succ]
      generalize (finCongr rfl k : Fin (3 + 3)) = k'
      induction k' using Fin.addCases with
      | left a =>
        simp [-Nat.reduceMul, kronFin_mul, p2Int_mul_self, a4Int_isHurwitz.mul_self a,
          kronFin_neg_right, kronFin_one]
      | right b =>
        simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, q2Int_mul_self,
          b4Int_isHurwitz.mul_self b, kronFin_neg_right, kronFin_one]
  anticomm i j hij := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ l =>
        simp only [c8Int, Fin.cases_zero, Fin.cases_succ]
        generalize (finCongr rfl l : Fin (3 + 3)) = l'
        induction l' using Fin.addCases with
        | left a => simp [-Nat.reduceMul, kronFin_mul, j2Int_mul_p2Int, kronFin_neg_left]
        | right b =>
          simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, j2Int_mul_q2Int,
            kronFin_neg_left]
    | succ k =>
      induction j using Fin.cases with
      | zero =>
        simp only [c8Int, Fin.cases_zero, Fin.cases_succ]
        generalize (finCongr rfl k : Fin (3 + 3)) = k'
        induction k' using Fin.addCases with
        | left a => simp [-Nat.reduceMul, kronFin_mul, j2Int_mul_p2Int, kronFin_neg_left]
        | right b =>
          simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, j2Int_mul_q2Int,
            kronFin_neg_left]
      | succ l =>
        have hkl : (finCongr rfl k : Fin (3 + 3)) ≠ finCongr rfl l := fun h =>
          hij (by rw [(finCongr rfl).injective h])
        simp only [c8Int, Fin.cases_succ]
        generalize (finCongr rfl k : Fin (3 + 3)) = k' at hkl ⊢
        generalize (finCongr rfl l : Fin (3 + 3)) = l' at hkl ⊢
        induction k' using Fin.addCases with
        | left a =>
          induction l' using Fin.addCases with
          | left a' =>
            have ha : a ≠ a' := fun h => hkl (by rw [h])
            simp [-Nat.reduceMul, kronFin_mul, p2Int_mul_self, a4Int_isHurwitz.anticomm a a' ha,
              kronFin_neg_right]
          | right b' =>
            simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, p2Int_mul_q2Int,
              a4Int_comm_b4Int a b', kronFin_neg_left]
        | right b =>
          induction l' using Fin.addCases with
          | left a' =>
            simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, p2Int_mul_q2Int,
              ← a4Int_comm_b4Int a' b, kronFin_neg_left]
          | right b' =>
            have hb : b ≠ b' := fun h => hkl (by rw [h])
            simp [-Nat.reduceMul, -Fin.natAdd_eq_addNat, kronFin_mul, q2Int_mul_self,
              b4Int_isHurwitz.anticomm b b' hb, kronFin_neg_right]

private def d16Int : Fin 8 → Matrix (Fin (2 * (2 * (2 * 2)))) (Fin (2 * (2 * (2 * 2)))) ℤ :=
  Fin.cases (kronFin j2Int 1) (fun c => kronFin p2Int (c8Int c))

private def e16Int : Matrix (Fin (2 * (2 * (2 * 2)))) (Fin (2 * (2 * (2 * 2)))) ℤ :=
  kronFin q2Int 1

private theorem d16Int_isHurwitz : IsHurwitzSystem d16Int where
  transpose_eq_neg a := by
    induction a using Fin.cases with
    | zero => simp [-Nat.reduceMul, d16Int, kronFin_transpose, j2Int_transpose, kronFin_neg_left]
    | succ c =>
      simp [-Nat.reduceMul, d16Int, kronFin_transpose, p2Int_transpose,
        c8Int_isHurwitz.transpose_eq_neg c, kronFin_neg_right]
  mul_self a := by
    induction a using Fin.cases with
    | zero =>
      simp [-Nat.reduceMul, d16Int, kronFin_mul, j2Int_mul_self, kronFin_neg_left, kronFin_one]
    | succ c =>
      simp [-Nat.reduceMul, d16Int, kronFin_mul, p2Int_mul_self, c8Int_isHurwitz.mul_self c,
        kronFin_neg_right, kronFin_one]
  anticomm a b hab := by
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ c' => simp [-Nat.reduceMul, d16Int, kronFin_mul, j2Int_mul_p2Int, kronFin_neg_left]
    | succ c =>
      induction b using Fin.cases with
      | zero => simp [-Nat.reduceMul, d16Int, kronFin_mul, j2Int_mul_p2Int, kronFin_neg_left]
      | succ c' =>
        have hcc' : c ≠ c' := fun h => hab (by rw [h])
        simp [-Nat.reduceMul, d16Int, kronFin_mul, p2Int_mul_self,
          c8Int_isHurwitz.anticomm c c' hcc', kronFin_neg_right]

private theorem e16Int_transpose : e16Int.transpose = e16Int := by
  simp [-Nat.reduceMul, e16Int, kronFin_transpose, q2Int_transpose]

private theorem e16Int_mul_self : e16Int * e16Int = 1 := by
  simp [-Nat.reduceMul, e16Int, kronFin_mul, q2Int_mul_self, kronFin_one]

private theorem d16Int_anticomm_e16Int (a : Fin 8) :
    d16Int a * e16Int = -(e16Int * d16Int a) := by
  induction a using Fin.cases with
  | zero => simp [-Nat.reduceMul, d16Int, e16Int, kronFin_mul, j2Int_mul_q2Int, kronFin_neg_left]
  | succ c => simp [-Nat.reduceMul, d16Int, e16Int, kronFin_mul, p2Int_mul_q2Int, kronFin_neg_left]

private theorem exists_int_isHurwitzSystem_two_pow :
    ∀ v : ℕ, ∃ A : Fin (8 * (v / 4) + 2 ^ (v % 4) - 1) →
      Matrix (Fin (2 ^ v)) (Fin (2 ^ v)) ℤ, IsHurwitzSystem A := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    match v with
    | 0 => exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
    | 1 =>
      refine ⟨fun _ => j2Int,
        ⟨fun _ => j2Int_transpose, fun _ => j2Int_mul_self, fun i j hij => ?_⟩⟩
      fin_cases i
      fin_cases j
      exact absurd rfl hij
    | 2 => exact ⟨fun i => reindexMat rfl (a4Int i), isHurwitzSystem_reindex rfl a4Int_isHurwitz⟩
    | 3 => exact ⟨fun i => reindexMat rfl (c8Int i), isHurwitzSystem_reindex rfl c8Int_isHurwitz⟩
    | k + 4 =>
      -- Bott periodicity step: tensor `(d16Int, e16Int)` with a `2^k`-size system
      set s := 8 * (k / 4) + 2 ^ (k % 4) - 1
      obtain ⟨M, hM⟩ := ih k (by omega)
      have hcard : 8 * ((k + 4) / 4) + 2 ^ ((k + 4) % 4) - 1 = 8 + s := by
        have hpos : 1 ≤ 2 ^ (k % 4) := Nat.one_le_two_pow
        have h1 : (k + 4) / 4 = k / 4 + 1 := by omega
        have h2 : (k + 4) % 4 = k % 4 := by omega
        rw [h1, h2]
        omega
      have hdim : 2 * (2 * (2 * 2)) * 2 ^ k = 2 ^ (k + 4) := by
        rw [pow_add]
        ring
      let B : Fin (8 + s) → Matrix (Fin (2 * (2 * (2 * 2)) * 2 ^ k))
          (Fin (2 * (2 * (2 * 2)) * 2 ^ k)) ℤ :=
        Fin.addCases (fun a => kronFin (d16Int a) 1) (fun t => kronFin e16Int (M t))
      have hB : IsHurwitzSystem B :=
        { transpose_eq_neg := fun i => by
            induction i using Fin.addCases with
            | left a => simp [-Nat.reduceMul, B, kronFin_transpose,
                d16Int_isHurwitz.transpose_eq_neg a, kronFin_neg_left]
            | right t => simp [-Nat.reduceMul, B, kronFin_transpose, e16Int_transpose,
                hM.transpose_eq_neg t, kronFin_neg_right]
          mul_self := fun i => by
            induction i using Fin.addCases with
            | left a => simp [-Nat.reduceMul, B, kronFin_mul, d16Int_isHurwitz.mul_self a,
                kronFin_neg_left, kronFin_one]
            | right t => simp [-Nat.reduceMul, B, kronFin_mul, e16Int_mul_self, hM.mul_self t,
                kronFin_neg_right, kronFin_one]
          anticomm := fun i j hij => by
            induction i using Fin.addCases with
            | left a =>
              induction j using Fin.addCases with
              | left b => simp [-Nat.reduceMul, B, kronFin_mul,
                  d16Int_isHurwitz.anticomm a b (fun h => hij (by rw [h])), kronFin_neg_left]
              | right _ => simp [-Nat.reduceMul, B, kronFin_mul, d16Int_anticomm_e16Int a,
                  kronFin_neg_left]
            | right t =>
              induction j using Fin.addCases with
              | left b => simp [-Nat.reduceMul, B, kronFin_mul, d16Int_anticomm_e16Int b,
                  kronFin_neg_left]
              | right u => simp [-Nat.reduceMul, B, kronFin_mul, e16Int_mul_self,
                  hM.anticomm t u (fun h => hij (by rw [h])), kronFin_neg_right] }
      have hB' := isHurwitzSystem_reindex hdim hB
      refine ⟨fun i => reindexMat hdim (B (finCongr hcard i)),
        ⟨fun i => hB'.transpose_eq_neg _, fun i => hB'.mul_self _, fun i j hij =>
          hB'.anticomm _ _ (fun h => hij ((finCongr hcard).injective h))⟩⟩

private theorem eq_zero_of_symm_quad_zero {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    {S : Matrix (Fin n) (Fin n) K} (hS : S.transpose = S)
    (hquad : ∀ y : Fin n → K, dotProduct y (S.mulVec y) = 0) : S = 0 := by
  have hbilin : ∀ u v : Fin n → K, dotProduct u (S.mulVec v) = 0 := by
    intro u v
    have hsum := hquad (u + v)
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hquad u, hquad v,
      zero_add, add_zero] at hsum
    have hsym : dotProduct v (S.mulVec u) = dotProduct u (S.mulVec v) := by
      rw [← Matrix.dotProduct_transpose_mulVec, hS]
    rw [hsym, ← two_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left h2
  ext a b
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hbilin (Pi.single a 1) (Pi.single b 1)

/-! ### 通过四次 Bott 降维得到维数的整除条件 -/

private def signScalar (K : Type u) [Ring K] (b : Bool) : K :=
  if b then 1 else -1

private theorem signScalar_mul_self (K : Type u) [Ring K] (b : Bool) :
    signScalar K b * signScalar K b = 1 := by
  cases b <;> simp [signScalar]

private theorem signScalar_beq (K : Type u) [Ring K] (b c : Bool) :
    signScalar K (b == c) = signScalar K b * signScalar K c := by
  cases b <;> cases c <;> simp [signScalar]

private theorem signScalar_not (K : Type u) [Ring K] (b : Bool) :
    signScalar K (!b) = -signScalar K b := by
  cases b <;> simp [signScalar]

section BottClock

variable {K : Type u} [Field K]

/-- A nondegenerate bilinear form `M` of symmetry sign `ε` together with `s` pairwise anticommuting
operators `X_i` satisfying `X_i² = -1` and `X_iᵀ M = δ M X_i`. -/
private structure SignedHurwitzSystem (K : Type u) [Field K] (ε δ : Bool) (s n : ℕ) where
  M : Matrix (Fin n) (Fin n) K
  X : Fin s → Matrix (Fin n) (Fin n) K
  det_unit : IsUnit M.det
  transpose_eq : M.transpose = signScalar K ε • M
  mul_self : ∀ i : Fin s, X i * X i = -1
  adjoint : ∀ i : Fin s, (X i).transpose * M = signScalar K δ • (M * X i)
  anticomm : ∀ i j : Fin s, i ≠ j → X i * X j = -(X j * X i)

private def signedHurwitzSystem_of_isHurwitzSystem {s n : ℕ}
    {A : Fin s → Matrix (Fin n) (Fin n) K} (hA : IsHurwitzSystem A) :
    SignedHurwitzSystem K true false s n where
  M := 1
  X := A
  det_unit := by
    rw [Matrix.det_one]
    exact isUnit_one
  transpose_eq := by simp [signScalar]
  mul_self := hA.mul_self
  adjoint i := by simp [hA.transpose_eq_neg i, signScalar]
  anticomm := hA.anticomm

private theorem even_of_skew_det_unit (h2 : (2 : K) ≠ 0) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hdet : IsUnit M.det) (hskew : M.transpose = -M) : 2 ∣ n := by
  by_contra hndvd
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have h1 : M.det = -M.det := by
    conv_lhs =>
      rw [← Matrix.det_transpose, hskew, Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow,
        neg_one_mul]
  exact hdet.ne_zero
    ((mul_eq_zero.mp (two_mul M.det ▸ eq_neg_iff_add_eq_zero.mp h1)).resolve_left h2)

private theorem two_dvd_of_signedHurwitz_false (h2 : (2 : K) ≠ 0) {δ : Bool} {s n : ℕ}
    (S : SignedHurwitzSystem K false δ s n) : 2 ∣ n :=
  even_of_skew_det_unit h2 S.det_unit (by simpa [signScalar] using S.transpose_eq)

private theorem two_dvd_of_signedHurwitz_true_false_succ (h2 : (2 : K) ≠ 0) {s n : ℕ}
    (S : SignedHurwitzSystem K true false (s + 1) n) : 2 ∣ n := by
  have hMt : S.M.transpose = S.M := by simpa [signScalar] using S.transpose_eq
  have hX0M : (S.X 0).transpose * S.M = -(S.M * S.X 0) := by
    simpa [signScalar] using S.adjoint 0
  have hX0det : IsUnit (S.X 0).det := by
    have hsq : (S.X 0).det * (S.X 0).det = (-1 : K) ^ n := by
      rw [← Matrix.det_mul, S.mul_self 0, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, mul_one]
    exact isUnit_of_mul_isUnit_left (hsq.symm ▸ isUnit_one.neg.pow n)
  exact even_of_skew_det_unit h2 (Matrix.det_mul S.M (S.X 0) ▸ S.det_unit.mul hX0det)
    (by rw [Matrix.transpose_mul, hMt, hX0M])

set_option maxHeartbeats 2000000 in
private theorem bott_descent (h2 : (2 : K) ≠ 0) {ι : K} (hι : ι ^ 2 = -1) {ε δ : Bool} {t n : ℕ}
    (S : SignedHurwitzSystem K ε δ (t + 2) n) :
    ∃ m : ℕ, n = 2 * m ∧ Nonempty (SignedHurwitzSystem K (ε == δ) (!δ) t m) := by
  set M := S.M
  set X := S.X
  set X0 := X 0
  set X1 := X 1
  have h01 : (0 : Fin (t + 2)) ≠ 1 := fun h => zero_ne_one (congrArg Fin.val h)
  have hX10 : X1 * X0 = -(X0 * X1) := by rw [S.anticomm 0 1 h01, neg_neg]
  -- Phase 1: Build the involution `E = ι • (X0 * X1)` and its commutation relations
  set E : Matrix (Fin n) (Fin n) K := ι • (X0 * X1)
  have hE2 : E * E = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hι, Matrix.mul_assoc,
      ← Matrix.mul_assoc X1, hX10, neg_mul, mul_neg, Matrix.mul_assoc X0, ← Matrix.mul_assoc X0,
      S.mul_self 0, S.mul_self 1]
    simp
  have hEM : E.transpose * M = -(M * E) := by
    simp only [E, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [S.adjoint 0, Matrix.mul_smul, ← Matrix.mul_assoc, S.adjoint 1, Matrix.smul_mul,
      Matrix.mul_assoc, smul_smul, smul_smul, mul_assoc, signScalar_mul_self, mul_one,
      hX10, mul_neg, smul_neg, Matrix.mul_smul]
  have hEX0 : E * X0 = -(X0 * E) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, hX10, mul_neg, smul_neg, Matrix.mul_smul]
  have hEXk : ∀ k : Fin t, E * X k.succ.succ = X k.succ.succ * E := fun k => by
    have hk0 : (0 : Fin (t + 2)) ≠ k.succ.succ := (Fin.succ_ne_zero _).symm
    have hk1 : (1 : Fin (t + 2)) ≠ k.succ.succ := fun h => by
      have hv := congrArg Fin.val h
      simp only [Fin.val_one, Fin.val_succ] at hv
      omega
    rw [Matrix.smul_mul, Matrix.mul_assoc, S.anticomm 1 _ hk1, mul_neg, ← Matrix.mul_assoc,
      S.anticomm 0 _ hk0, neg_mul, neg_neg, Matrix.mul_assoc, Matrix.mul_smul]
  -- Phase 2: Split `Kⁿ = Vpos ⊕ Vneg` via `E` and show `X0 : Vpos ≃ₗ Vneg`, so `n = 2 m`
  let Vpos : Submodule K (Fin n → K) := LinearMap.ker (E - 1).mulVecLin
  let Vneg : Submodule K (Fin n → K) := LinearMap.ker (E + 1).mulVecLin
  have hmem_pos : ∀ v : Fin n → K, v ∈ Vpos ↔ E.mulVec v = v := fun v => by
    simp only [Vpos, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
  have hmem_neg : ∀ v : Fin n → K, v ∈ Vneg ↔ E.mulVec v = -v := fun v => by
    simp only [Vneg, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec,
      Matrix.one_mulVec, add_eq_zero_iff_eq_neg]
  have hdisj : Vpos ⊓ Vneg = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv_eq : v = -v := ((hmem_pos v).mp hv.left).symm.trans ((hmem_neg v).mp hv.right)
    exact (smul_eq_zero.mp (two_smul K v ▸ eq_neg_iff_add_eq_zero.mp hv_eq)).resolve_left h2
  have hsup : Vpos ⊔ Vneg = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    let vp : Fin n → K := (2 : K)⁻¹ • (v + E.mulVec v)
    let vn : Fin n → K := (2 : K)⁻¹ • (v - E.mulVec v)
    have hvp : vp ∈ Vpos := by
      simp only [hmem_pos, vp, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hE2,
        Matrix.one_mulVec, add_comm]
    have hvn : vn ∈ Vneg := by
      rw [hmem_neg]
      simp only [vn, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hE2,
        Matrix.one_mulVec, ← smul_neg, neg_sub]
    have hsum : vp + vn = v := by
      simp [vp, vn, ← smul_add, ← two_smul K v, smul_smul, inv_mul_cancel₀ h2]
    exact hsum ▸ Submodule.add_mem_sup hvp hvn
  have hX0_pos_to_neg : ∀ v : Fin n → K, v ∈ Vpos → X0.mulVec v ∈ Vneg := fun v hv => by
    rw [hmem_neg, Matrix.mulVec_mulVec, hEX0, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      (hmem_pos v).mp hv]
  have hX0_neg_to_pos : ∀ v : Fin n → K, v ∈ Vneg → X0.mulVec v ∈ Vpos := fun v hv => by
    rw [hmem_pos, Matrix.mulVec_mulVec, hEX0, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      (hmem_neg v).mp hv, Matrix.mulVec_neg, neg_neg]
  let eX0 : Vpos ≃ₗ[K] Vneg :=
    { toFun := fun v => ⟨X0.mulVec v.val, hX0_pos_to_neg v.val v.property⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add X0 u.val v.val)
      map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul X0 c v.val)
      invFun := fun v =>
        ⟨-(X0.mulVec v.val), Submodule.neg_mem Vpos (hX0_neg_to_pos v.val v.property)⟩
      left_inv := fun v => Subtype.ext <| by
        dsimp only
        rw [Matrix.mulVec_mulVec, S.mul_self 0, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
      right_inv := fun v => Subtype.ext <| by
        dsimp only
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, S.mul_self 0, Matrix.neg_mulVec,
          Matrix.one_mulVec, neg_neg] }
  set m := Module.finrank K Vpos
  have hn_eq : n = 2 * m := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Vpos Vneg
    rw [hsup, hdisj, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun,
      eX0.finrank_eq.symm] at hsum
    omega
  refine ⟨m, hn_eq, ?_⟩
  -- Phase 3: Induce the nondegenerate `(ε == δ)`-symmetric form `Z0` on a basis of `Vpos`
  let bPos : Module.Basis (Fin m) K Vpos := Module.finBasisOfFinrankEq K Vpos rfl
  let vPos : Fin m → (Fin n → K) := fun p => (bPos p).val
  let Z0 : Matrix (Fin m) (Fin m) K := Matrix.of fun p q =>
    dotProduct (vPos p) ((M * X0).mulVec (vPos q))
  have hVneg_iso : ∀ y u : Fin n → K, y ∈ Vneg → u ∈ Vneg → dotProduct y (M.mulVec u) = 0 := by
    intro y u hy hu
    have hstep : dotProduct y (M.mulVec u) = -dotProduct y (M.mulVec u) := by
      calc dotProduct y (M.mulVec u)
          = dotProduct (-(E.mulVec y)) (M.mulVec u) := by rw [(hmem_neg y).mp hy, neg_neg]
        _ = -dotProduct y ((E.transpose * M).mulVec u) := by
            rw [neg_dotProduct, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
              Matrix.mulVec_mulVec]
        _ = -dotProduct y (M.mulVec u) := by
            rw [hEM, Matrix.neg_mulVec, dotProduct_neg, neg_neg, ← Matrix.mulVec_mulVec,
              (hmem_neg u).mp hu, Matrix.mulVec_neg, dotProduct_neg]
    exact (mul_eq_zero.mp
      (two_mul (dotProduct y (M.mulVec u)) ▸ eq_neg_iff_add_eq_zero.mp hstep)).resolve_left h2
  have hZ0_det : IsUnit Z0.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro u v huv
    apply sub_eq_zero.mp
    set c : Fin m → K := u - v
    have hc : Z0.mulVec c = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    let wSub : Vpos := ∑ q : Fin m, c q • bPos q
    let w : Fin n → K := wSub.val
    let x : Fin n → K := X0.mulVec w
    have hw_eq : w = ∑ q : Fin m, c q • vPos q := by
      simp only [w, wSub, Submodule.coe_sum, Submodule.coe_smul_of_tower, vPos]
    have hx_neg : x ∈ Vneg := hX0_pos_to_neg w wSub.property
    have horth_pos : ∀ y : Fin n → K, y ∈ Vpos → dotProduct y (M.mulVec x) = 0 := by
      intro y hy
      have hy_exp : y = ∑ p : Fin m, bPos.repr ⟨y, hy⟩ p • vPos p := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, vPos] using
          (congrArg Subtype.val (bPos.sum_repr ⟨y, hy⟩)).symm
      rw [hy_exp, sum_dotProduct]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [smul_dotProduct]
      have hcp : ∑ q : Fin m, dotProduct (vPos p) ((M * X0).mulVec (vPos q)) * c q = 0 := by
        simpa only [Matrix.mulVec, dotProduct, Z0, Matrix.of_apply, Pi.zero_apply] using
          congrFun hc p
      have hp0 : dotProduct (vPos p) (M.mulVec x) = 0 := by
        rw [← hcp]
        dsimp only [x]
        rw [hw_eq, Matrix.mulVec_mulVec, Matrix.mulVec_sum, dotProduct_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
      rw [hp0, smul_zero]
    have horth_all : ∀ y : Fin n → K, dotProduct y (M.mulVec x) = 0 := fun y => by
      rcases Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top (x := y)) with
        ⟨yp, hyp, yn, hyn, rfl⟩
      rw [add_dotProduct, horth_pos yp hyp, hVneg_iso yn x hyn hx_neg, add_zero]
    have hMx : M.mulVec x = 0 := by
      ext i
      simpa [dotProduct, Pi.single_apply] using horth_all (Pi.single i 1)
    have hx0 : x = 0 := by
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M S.det_unit] using
        congrArg (M⁻¹.mulVec) hMx
    have hw0 : w = 0 := by
      have hX0sq : X0 * X0 = -1 := S.mul_self 0
      simpa only [x, Matrix.mulVec_mulVec, hX0sq, Matrix.neg_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero, neg_eq_zero] using congrArg X0.mulVec hx0
    ext q
    exact Fintype.linearIndependent_iff.mp bPos.linearIndependent c (Subtype.ext hw0) q
  have hMX0t : (M * X0).transpose = signScalar K (ε == δ) • (M * X0) := by
    rw [Matrix.transpose_mul, S.transpose_eq, Matrix.mul_smul, S.adjoint 0, smul_smul,
      signScalar_beq]
  have hZ0t : Z0.transpose = signScalar K (ε == δ) • Z0 := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Z0, Matrix.of_apply]
    rw [← Matrix.dotProduct_transpose_mulVec, hMX0t, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  -- Phase 4: Restrict the remaining `t` operators `X_{k+2}` to `Vpos`
  let f : Fin t → (Vpos →ₗ[K] Vpos) := fun k =>
    { toFun := fun v => ⟨(X k.succ.succ).mulVec v.val, by
        rw [hmem_pos, Matrix.mulVec_mulVec, hEXk k, ← Matrix.mulVec_mulVec,
          (hmem_pos v.val).mp v.property]⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add _ u.val v.val)
      map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul _ c v.val) }
  let U : Fin t → Matrix (Fin m) (Fin m) K := fun k => LinearMap.toMatrix bPos bPos (f k)
  have hU_apply : ∀ (k : Fin t) (p : Fin m),
      (∑ r : Fin m, U k r p • vPos r) = (X k.succ.succ).mulVec (vPos p) := fun k p => by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, vPos, U, LinearMap.toMatrix_apply,
      f, LinearMap.coe_mk, AddHom.coe_mk] using congrArg Subtype.val (bPos.sum_repr (f k (bPos p)))
  refine ⟨⟨Z0, U, hZ0_det, hZ0t, fun k => ?_, fun k => ?_, fun k l hkl => ?_⟩⟩
  · have hcomp : (f k).comp (f k) = -LinearMap.id := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
        Submodule.coe_neg, f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.mulVec_mulVec, S.mul_self k.succ.succ, Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [← LinearMap.toMatrix_comp bPos bPos bPos, hcomp, map_neg (LinearMap.toMatrix bPos bPos),
      LinearMap.toMatrix_id]
  · ext p q
    have hXkM0 : (X k.succ.succ).transpose * (M * X0) =
        signScalar K (!δ) • ((M * X0) * X k.succ.succ) := by
      rw [← Matrix.mul_assoc, S.adjoint k.succ.succ, Matrix.smul_mul, Matrix.mul_assoc,
        S.anticomm _ 0 (Fin.succ_ne_zero _), mul_neg, smul_neg, ← neg_smul, ← signScalar_not,
        Matrix.mul_assoc]
    have hLHS : ((U k).transpose * Z0) p q =
        dotProduct (vPos p) (((X k.succ.succ).transpose * (M * X0)).mulVec (vPos q)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Z0, Matrix.of_apply]
      have hsum : ∑ r : Fin m, U k r p * dotProduct (vPos r) ((M * X0).mulVec (vPos q)) =
          dotProduct (∑ r : Fin m, U k r p • vPos r) ((M * X0).mulVec (vPos q)) := by
        rw [sum_dotProduct]
        exact Finset.sum_congr rfl fun r _ => by rw [smul_dotProduct, smul_eq_mul]
      rw [hsum, hU_apply k p, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
        Matrix.mulVec_mulVec]
    have hRHS : (Z0 * U k) p q =
        dotProduct (vPos p) (((M * X0) * X k.succ.succ).mulVec (vPos q)) := by
      simp only [Matrix.mul_apply, Z0, Matrix.of_apply]
      rw [← Matrix.mulVec_mulVec, ← hU_apply k q, Matrix.mulVec_sum, dotProduct_sum]
      exact Finset.sum_congr rfl fun r _ => by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hLHS, hRHS, hXkM0, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  · have hkl' : k.succ.succ ≠ l.succ.succ :=
      fun h => hkl (Fin.succ_injective _ (Fin.succ_injective _ h))
    have hcomp : (f k).comp (f l) = -((f l).comp (f k)) := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, Submodule.coe_neg,
        f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, S.anticomm _ _ hkl', Matrix.neg_mulVec]
    rw [← LinearMap.toMatrix_comp bPos bPos bPos, hcomp, map_neg (LinearMap.toMatrix bPos bPos),
      LinearMap.toMatrix_comp bPos bPos bPos]

private theorem two_pow_hurwitzMinExp_dvd_of_signed_with_i (h2 : (2 : K) ≠ 0) {ι : K}
    (hι : ι ^ 2 = -1) :
    ∀ s : ℕ, ∀ {n : ℕ}, 1 ≤ n → SignedHurwitzSystem K true false s n →
      2 ^ hurwitzMinExp s ∣ n := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro n hn S
    match s with
    | 0 =>
      rw [show hurwitzMinExp 0 = 0 by decide, pow_zero]
      exact one_dvd n
    | 1 =>
      rw [show hurwitzMinExp 1 = 1 by decide, pow_one]
      exact two_dvd_of_signedHurwitz_true_false_succ h2 S
    | 2 | 3 =>
      obtain ⟨m1, hm1, ⟨S1⟩⟩ := bott_descent h2 hι S
      obtain ⟨k, hk⟩ := two_dvd_of_signedHurwitz_false h2 S1
      rw [show hurwitzMinExp _ = 2 by decide]
      exact ⟨k, by omega⟩
    | 4 | 5 | 6 | 7 =>
      obtain ⟨m1, hm1, ⟨S1⟩⟩ := bott_descent h2 hι S
      obtain ⟨m2, hm2, ⟨S2⟩⟩ := bott_descent h2 hι S1
      obtain ⟨k, hk⟩ := two_dvd_of_signedHurwitz_false h2 S2
      rw [show hurwitzMinExp _ = 3 by decide]
      exact ⟨k, by omega⟩
    | t + 8 =>
      obtain ⟨m1, hm1, ⟨S1⟩⟩ := bott_descent h2 hι S
      obtain ⟨m2, hm2, ⟨S2⟩⟩ := bott_descent h2 hι S1
      obtain ⟨m3, hm3, ⟨S3⟩⟩ := bott_descent h2 hι S2
      obtain ⟨m4, hm4, ⟨S4⟩⟩ := bott_descent h2 hι S3
      obtain ⟨q, hq⟩ := ih t (by omega) (by omega) S4
      have hexp : hurwitzMinExp (t + 8) = hurwitzMinExp t + 4 := by
        unfold hurwitzMinExp
        rw [show (t + 8) / 8 = t / 8 + 1 by omega, show (t + 8) % 8 = t % 8 by omega]
        ring
      rw [hexp, pow_add]
      refine ⟨q, ?_⟩
      rw [show n = 16 * m4 by omega, hq]
      ring

end BottClock

/-! ### 从任意设计导出行数上界 -/

private theorem normalized {r n : ℕ} (hr : 1 ≤ r) (hd : Design n r) :
    ∃ A : Fin (r - 1) → Matrix (Fin n) (Fin n) ℝ, IsHurwitzSystem A := by
  obtain ⟨s, σ, _, h⟩ := hd
  let B : Fin r → Matrix (Fin n) (Fin n) ℝ :=
    fun i => Matrix.of fun j k => if k = s i j then (σ i j : ℝ) else 0
  have heval (i : Fin r) (x : Fin n → ℝ) (j : Fin n) :
      (B i).mulVec x j = (σ i j : ℝ) * x (s i j) := by
    simp [B, Matrix.mulVec, dotProduct, ite_mul]
  have hq (i j : Fin r) (x : Fin n → ℝ) :
      dotProduct x (((B i).transpose * B j).mulVec x) =
        if i = j then dotProduct x x else 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    simpa only [dotProduct, heval, sq] using h x i j
  have horth (i : Fin r) : (B i).transpose * B i = 1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_symm_quad_zero (by norm_num) (by simp)
    intro x
    rw [Matrix.sub_mulVec, dotProduct_sub, hq, Matrix.one_mulVec, if_pos rfl, sub_self]
  have horth_right (i : Fin r) : B i * (B i).transpose = 1 :=
    mul_eq_one_comm.mp (horth i)
  have hanti (i j : Fin r) (hij : i ≠ j) :
      (B i).transpose * B j + (B j).transpose * B i = 0 := by
    apply eq_zero_of_symm_quad_zero (by norm_num) (by simp [add_comm])
    intro x
    rw [Matrix.add_mulVec, dotProduct_add, hq, hq, if_neg hij, if_neg (Ne.symm hij), add_zero]
  -- 以首个矩阵的转置左乘其余矩阵。
  let i0 : Fin r := ⟨0, hr⟩
  let idx : Fin (r - 1) → Fin r := fun t => ⟨t.val + 1, by omega⟩
  let A : Fin (r - 1) → Matrix (Fin n) (Fin n) ℝ := fun t => (B i0).transpose * B (idx t)
  have hne0 : ∀ t : Fin (r - 1), i0 ≠ idx t := fun t h => by
    have hv : (0 : ℕ) = t.val + 1 := congrArg Fin.val h
    omega
  have hskew : ∀ t : Fin (r - 1), (A t).transpose = -A t := fun t => by
    have hAt : (A t).transpose = (B (idx t)).transpose * B i0 := by
      simp [A]
    rw [hAt]
    exact eq_neg_of_add_eq_zero_right (hanti i0 (idx t) (hne0 t))
  have hprod : ∀ p q : Fin (r - 1),
      A p * A q = -((B (idx p)).transpose * B (idx q)) := fun p q => by
    have hskew_p : A p = -((B (idx p)).transpose * B i0) :=
      eq_neg_of_add_eq_zero_left (hanti i0 (idx p) (hne0 p))
    calc
      A p * A q = -((B (idx p)).transpose * B i0) * ((B i0).transpose * B (idx q)) := by
        rw [hskew_p]
      _ = -((B (idx p)).transpose * ((B i0 * (B i0).transpose) * B (idx q))) := by
        simp [Matrix.mul_assoc]
      _ = -((B (idx p)).transpose * B (idx q)) := by rw [horth_right i0, Matrix.one_mul]
  refine ⟨A, ⟨hskew, fun t => ?_, fun t u htu => ?_⟩⟩
  · rw [hprod t t, horth (idx t)]
  · have htu' : idx t ≠ idx u := fun h => htu (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    rw [hprod t u, hprod u t, neg_neg]
    exact (eq_neg_of_add_eq_zero_right (hanti (idx t) (idx u) htu')).symm

private theorem design_bound {m v u : ℕ} (hu : Odd u) (hd : Design (2 ^ v * u) m) :
    m ≤ 8 * (v / 4) + 2 ^ (v % 4) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  obtain ⟨A, hA⟩ := normalized hm hd
  have hn : 1 ≤ 2 ^ v * u := Nat.mul_pos (Nat.two_pow_pos v) hu.pos
  have hdvd := two_pow_hurwitzMinExp_dvd_of_signed_with_i
    (by norm_num : (2 : ℂ) ≠ 0) Complex.I_sq (m - 1) hn
    (signedHurwitzSystem_of_isHurwitzSystem (hA.map (algebraMap ℝ ℂ)))
  have hle : hurwitzMinExp (m - 1) ≤ v := by
    by_contra! hlt
    have hdiv := dvd_trans (Nat.pow_dvd_pow 2 hlt) hdvd
    rw [pow_succ] at hdiv
    have heven : 2 ∣ u := (mul_dvd_mul_iff_left (Nat.two_pow_pos v).ne').mp hdiv
    obtain ⟨k, hk⟩ := hu
    omega
  simpa only [Nat.sub_add_cancel hm] using (hurwitzMinExp_le_iff (m - 1) v).mp hle

/-! ### 整数正交矩阵的每一行恰好选择一个带符号的变量 -/

private theorem signed_row {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : M * M.transpose = 1) (j : Fin n) :
    ∃ k : Fin n, (M j k = 1 ∨ M j k = -1) ∧ ∀ l, l ≠ k → M j l = 0 := by
  have hsum : ∑ k, M j k ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq]
      using congrArg (fun N : Matrix (Fin n) (Fin n) ℤ => N j j) hM
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hk1 : M j k ^ 2 = 1 := by
    have hpos : 0 < M j k ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hk)
    have hle : M j k ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun l => M j l ^ 2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ k)
    omega
  refine ⟨k, sq_eq_one_iff.mp hk1, fun l hl => ?_⟩
  have hrest : ∑ t ∈ Finset.univ.erase k, M j t ^ 2 = 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), hk1] at hsum
    omega
  have hl0 : M j l ^ 2 ≤ 0 := by
    rw [← hrest]
    exact Finset.single_le_sum (f := fun t => M j t ^ 2)
      (fun t _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
  nlinarith

private def withId {R : Type} [CommRing R] {s n : ℕ}
    (A : Fin s → Matrix (Fin n) (Fin n) R) :
    Fin (s + 1) → Matrix (Fin n) (Fin n) R := Fin.cases 1 A

private theorem withId_orth {R : Type} [CommRing R] {s n : ℕ}
    {A : Fin s → Matrix (Fin n) (Fin n) R} (hA : IsHurwitzSystem A) (i : Fin (s + 1)) :
    (withId A i).transpose * withId A i = 1 := by
  induction i using Fin.cases with
  | zero => simp [withId]
  | succ i => simp [withId, hA.transpose_eq_neg, hA.mul_self]

private theorem withId_cross {s n : ℕ} {A : Fin s → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsHurwitzSystem A) (i j : Fin (s + 1)) (h : i ≠ j) :
    (withId A i).transpose * withId A j + (withId A j).transpose * withId A i = 0 := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact (h rfl).elim
    | succ j => simp [withId, hA.transpose_eq_neg]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [withId, hA.transpose_eq_neg]
    | succ j =>
      have hij : i ≠ j := fun e => h (congrArg Fin.succ e)
      simp [withId, hA.transpose_eq_neg, hA.anticomm i j hij]

private theorem realize {s n : ℕ} {A : Fin s → Matrix (Fin n) (Fin n) ℤ}
    (hA : IsHurwitzSystem A) : Design n (s + 1) := by
  let B := withId A
  have hrows (i : Fin (s + 1)) (j : Fin n) :=
    signed_row (B i) (mul_eq_one_comm.mp (withId_orth hA i)) j
  choose t ht using hrows
  refine ⟨t, fun i j => B i j (t i j), fun i j => (ht i j).1, ?_⟩
  let f := Int.castRingHom ℝ
  let C := withId (fun i => (A i).map f)
  have hC (i : Fin (s + 1)) : C i = (B i).map f := by
    induction i using Fin.cases with
    | zero => simp only [C, B, withId, Fin.cases_zero, Matrix.map_one f (map_zero f) (map_one f)]
    | succ i => rfl
  intro x i k
  have heval (a : Fin (s + 1)) (j : Fin n) :
      (C a).mulVec x j = (B a j (t a j) : ℝ) * x (t a j) := by
    rw [hC, Matrix.mulVec, dotProduct, Finset.sum_eq_single (t a j)]
    · rfl
    · intro b _ hb
      simp [Matrix.map_apply, (ht a j).2 b hb]
    · simp
  have hd (a b : Fin (s + 1)) :
      dotProduct x (((C a).transpose * C b).mulVec x) =
        dotProduct ((C a).mulVec x) ((C b).mulVec x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  simp only [← heval]
  change dotProduct ((C i).mulVec x) ((C k).mulVec x) = _
  by_cases hik : i = k
  · subst k
    rw [if_pos rfl, ← hd, show (C i).transpose * C i = 1 from withId_orth (hA.map f) i,
      Matrix.one_mulVec]
    simp only [dotProduct, sq]
  · rw [if_neg hik]
    have hz : (C i).transpose * C k + (C k).transpose * C i = 0 :=
      withId_cross (hA.map f) i k hik
    have hsum : dotProduct x (((C i).transpose * C k + (C k).transpose * C i).mulVec x) = 0 := by
      rw [hz, Matrix.zero_mulVec, dotProduct_zero]
    rw [Matrix.add_mulVec, dotProduct_add, hd, hd, dotProduct_comm ((C k).mulVec x)] at hsum
    linarith

end OrthogonalDesign253095

open OrthogonalDesign253095

theorem OMA.solution : type_of% @OMA.S_mo_253095_c2.main := by
  intro v u hu
  constructor
  · obtain ⟨A, hA⟩ := exists_int_isHurwitzSystem_two_pow v
    have h := realize (isHurwitzSystem_kron_one (n := u) hA)
    have hpos : 1 ≤ 8 * (v / 4) + 2 ^ (v % 4) :=
      le_trans Nat.one_le_two_pow (Nat.le_add_left _ _)
    rw [Nat.sub_add_cancel hpos] at h
    exact h
  · intro m hm
    exact design_bound hu hm

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
