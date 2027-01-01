import OMAStatements.S_mo_279406_c2
import Mathlib

/-!
Proof of the completed edition of mo-279406.

The first conjunct is the parent's proof on upstream (@faddat, pull request #207711), unchanged,
as `parent`. The rest is new. With `W_n = preΨ_(n-1)^2 preΨ_(n+2) - preΨ_(n-2) preΨ_(n+1)^2`, one
has `preΨ_(2n) = preΨ_n W_n`, so `Ψ_n η₀ = Ψ_(2n)` for `η₀ = W_n` (even `n`) or `W_n ψ₂` (odd
`n`); hence on the curve `2 ω_n + a_1 φ_n ψ_n + a_3 ψ_n^3 = η₀`. Then `U = W_n`, `V = preΨ_n^3`
for odd `n` and `U = W_n/2`, `V = preΨ_n^3 Ψ₂Sq^2/2` for even `n`, and the degrees come from
Mathlib's degree bounds and top coefficients of `preΨ`.
-/

namespace OMA.P_mo_279406_c2

open Polynomial
open scoped Polynomial.Bivariate
open WeierstrassCurve

section

variable {K : Type} [Field K] (W : WeierstrassCurve K)

/-- The coordinate ring map. -/
noncomputable abbrev mkc : K[X][Y] →+* W.toAffine.CoordinateRing :=
  Affine.CoordinateRing.mk W.toAffine

/-- `W_n`, the cofactor of `preΨ_n` in `preΨ_(2n)`. -/
noncomputable def Wn (n : ℤ) : K[X] :=
  W.preΨ (n - 1) ^ 2 * W.preΨ (n + 2) - W.preΨ (n - 2) * W.preΨ (n + 1) ^ 2

theorem preΨ_two_mul (n : ℤ) : W.preΨ (2 * n) = W.preΨ n * Wn W n := by
  rw [preΨ_even, Wn]; ring

/-- The value of `2 ω_n + a_1 φ_n ψ_n + a_3 ψ_n^3` on the curve. -/
noncomputable def eta0 (n : ℤ) : K[X][Y] :=
  C (Wn W n) * (if Even n then 1 else W.ψ₂)

theorem Ψ_mul_eta0 (n : ℤ) : W.Ψ n * eta0 W n = W.Ψ (2 * n) := by
  have h2n : Even (2 * n) := even_two_mul n
  simp only [WeierstrassCurve.Ψ, eta0, if_pos h2n, preΨ_two_mul, map_mul]
  by_cases h : Even n
  · simp only [if_pos h]; ring
  · simp only [if_neg h]; ring

theorem mkc_C_ne_zero {p : K[X]} (hp : p ≠ 0) : mkc W (C p) ≠ 0 := by
  intro h
  have h' : p • (1 : W.toAffine.CoordinateRing) + (0 : K[X]) • mkc W Y = 0 := by
    rw [zero_smul, add_zero, Affine.CoordinateRing.smul, mul_one]; exact h
  exact hp (Affine.CoordinateRing.smul_basis_eq_zero h').1

theorem mkc_ψ₂_ne_zero (h2 : (2 : K) ≠ 0) : mkc W W.ψ₂ ≠ 0 := by
  intro h
  have h' : (C W.a₁ * X + C W.a₃) • (1 : W.toAffine.CoordinateRing) + (C 2 : K[X]) • mkc W Y
      = 0 := by
    rw [Affine.CoordinateRing.smul, Affine.CoordinateRing.smul, mul_one, ← map_mul, ← map_add]
    rw [← h, ψ₂, Affine.polynomialY, add_comm]
  have := (Affine.CoordinateRing.smul_basis_eq_zero h').2
  exact h2 (by simpa using congrArg (Polynomial.coeff · 0) this)

theorem mkc_ψ_ne_zero (h2 : (2 : K) ≠ 0) {n : ℤ} (hn : (n : K) ≠ 0) : mkc W (W.ψ n) ≠ 0 := by
  rw [Affine.CoordinateRing.mk_ψ, WeierstrassCurve.Ψ, map_mul]
  refine mul_ne_zero (mkc_C_ne_zero W (W.preΨ_ne_zero hn)) ?_
  split_ifs
  · exact mkc_ψ₂_ne_zero W h2
  · simp

/-- `2 Ω + a_1 φ_n ψ_n + a_3 ψ_n^3`. -/
noncomputable def etaOf (n : ℤ) (Ω : K[X][Y]) : K[X][Y] :=
  2 * Ω + C (C W.a₁) * W.φ n * W.ψ n + C (C W.a₃) * W.ψ n ^ 3

theorem mkc_ψ_two_mul (n : ℤ) : mkc W (W.ψ (2 * n)) = mkc W (W.ψ n) * mkc W (eta0 W n) := by
  rw [Affine.CoordinateRing.mk_ψ, Affine.CoordinateRing.mk_ψ, ← Ψ_mul_eta0, map_mul]

theorem eta_eq (h2 : (2 : K) ≠ 0) {n : ℤ} (hn : (n : K) ≠ 0) {Ω : K[X][Y]}
    (h : OMA.S_mo_279406_c2.IsOmega W n Ω) : mkc W (etaOf W n Ω) = mkc W (eta0 W n) := by
  unfold OMA.S_mo_279406_c2.IsOmega at h
  rw [map_mul, mkc_ψ_two_mul] at h
  exact mul_left_cancel₀ (mkc_ψ_ne_zero W h2 hn) h

theorem two_eq_CC : (2 : K[X][Y]) = C (C 2) := by
  rw [map_ofNat C, map_ofNat C]

theorem two_mul_C_inv (h2 : (2 : K) ≠ 0) : (2 : K[X][Y]) * C (C 2⁻¹) = 1 := by
  rw [two_eq_CC, ← map_mul, ← map_mul, mul_inv_cancel₀ h2, map_one, map_one]

/-- A numerator `ω_n`. -/
noncomputable def Ω0 (n : ℤ) : K[X][Y] :=
  C (C 2⁻¹) * (eta0 W n - C (C W.a₁) * W.φ n * W.ψ n - C (C W.a₃) * W.ψ n ^ 3)

theorem etaOf_Ω0 (h2 : (2 : K) ≠ 0) (n : ℤ) : etaOf W n (Ω0 W n) = eta0 W n := by
  unfold etaOf Ω0
  rw [← mul_assoc, two_mul_C_inv h2]; ring

theorem isOmega_Ω0 (h2 : (2 : K) ≠ 0) (n : ℤ) : OMA.S_mo_279406_c2.IsOmega W n (Ω0 W n) := by
  unfold OMA.S_mo_279406_c2.IsOmega
  have := etaOf_Ω0 W h2 n
  unfold etaOf at this
  rw [this, map_mul, mkc_ψ_two_mul]

theorem unique (h2 : (2 : K) ≠ 0) {n : ℤ} (hn : (n : K) ≠ 0) {Ω Ω' : K[X][Y]}
    (h : OMA.S_mo_279406_c2.IsOmega W n Ω) (h' : OMA.S_mo_279406_c2.IsOmega W n Ω') :
    mkc W Ω = mkc W Ω' := by
  have e := (eta_eq W h2 hn h).trans (eta_eq W h2 hn h').symm
  unfold etaOf at e
  have e2 : mkc W (2 * Ω) = mkc W (2 * Ω') := by
    simp only [map_add] at e
    rw [add_assoc, add_assoc] at e
    exact add_right_cancel e
  rw [map_mul, map_mul, two_eq_CC] at e2
  exact mul_left_cancel₀ (mkc_C_ne_zero W (Polynomial.C_ne_zero.mpr h2)) e2

/-- The numerator `U`. -/
noncomputable def Uof (n : ℤ) : K[X] := if Even n then C 2⁻¹ * Wn W n else Wn W n

/-- The denominator `V_n` of the statement. -/
noncomputable abbrev Vof (n : ℤ) : K[X] := OMA.S_mo_279406_c2.Vn W n

theorem eta_identity (h2 : (2 : K) ≠ 0) {n : ℤ} (hn : (n : K) ≠ 0) {Ω : K[X][Y]}
    (h : OMA.S_mo_279406_c2.IsOmega W n Ω) :
    mkc W (C (Vof W n) * etaOf W n Ω) = mkc W (C (Uof W n) * W.ψ₂ * W.ψ n ^ 3) := by
  rw [map_mul, eta_eq W h2 hn h, map_mul, map_mul, map_pow, Affine.CoordinateRing.mk_ψ]
  unfold Vof OMA.S_mo_279406_c2.Vn Uof eta0 WeierstrassCurve.Ψ
  by_cases he : Even n
  · simp only [if_pos he, map_mul, map_pow, mul_one]
    rw [← Affine.CoordinateRing.mk_ψ₂_sq]
    ring
  · simp only [if_neg he, map_mul, map_pow, mul_one]
    ring

theorem ψ₂_of_zero (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0) : W.ψ₂ = 2 * Y := by
  rw [ψ₂, Affine.polynomialY, ha1, ha3, two_eq_CC]; simp

theorem y_identity (h2 : (2 : K) ≠ 0) {n : ℤ} (hn : (n : K) ≠ 0) (ha1 : W.a₁ = 0)
    (ha3 : W.a₃ = 0) {Ω : K[X][Y]} (h : OMA.S_mo_279406_c2.IsOmega W n Ω) :
    mkc W (C (Vof W n) * Ω) = mkc W (C (Uof W n) * Y * W.ψ n ^ 3) := by
  have e := eta_identity W h2 hn h
  unfold etaOf at e
  rw [ψ₂_of_zero W ha1 ha3, ha1, ha3] at e
  simp only [map_zero, zero_mul, add_zero] at e
  have e' : mkc W (C (C 2)) * mkc W (C (Vof W n) * Ω) =
      mkc W (C (C 2)) * mkc W (C (Uof W n) * Y * W.ψ n ^ 3) := by
    rw [← map_mul, ← map_mul, ← two_eq_CC]
    rw [show 2 * (C (Vof W n) * Ω) = C (Vof W n) * (2 * Ω) by ring,
      show 2 * (C (Uof W n) * Y * W.ψ n ^ 3) = C (Uof W n) * (2 * Y) * W.ψ n ^ 3 by ring]
    exact e
  exact mul_left_cancel₀ (mkc_C_ne_zero W (Polynomial.C_ne_zero.mpr h2)) e'

theorem po (j : ℕ) : (W.preΨ' (2 * j + 1)).natDegree ≤ 2 * j ^ 2 + 2 * j ∧
    (W.preΨ' (2 * j + 1)).coeff (2 * j ^ 2 + 2 * j) = ((2 * j + 1 : ℕ) : K) := by
  have hne : ¬ Even (2 * j + 1) := Nat.not_even_two_mul_add_one j
  have hd : ((2 * j + 1) ^ 2 - if Even (2 * j + 1) then 4 else 1) / 2 = 2 * j ^ 2 + 2 * j := by
    rw [if_neg hne]; ring_nf; omega
  have h1 := W.natDegree_preΨ'_le (2 * j + 1)
  have h2 := W.coeff_preΨ' (R := K) (2 * j + 1)
  rw [hd] at h1 h2
  rw [if_neg hne] at h2
  exact ⟨h1, h2⟩

theorem pe (j : ℕ) : (W.preΨ' (2 * (j + 1))).natDegree ≤ 2 * j ^ 2 + 4 * j ∧
    (W.preΨ' (2 * (j + 1))).coeff (2 * j ^ 2 + 4 * j) = ((j + 1 : ℕ) : K) := by
  have he : Even (2 * (j + 1)) := even_two_mul _
  have hd : ((2 * (j + 1)) ^ 2 - if Even (2 * (j + 1)) then 4 else 1) / 2 = 2 * j ^ 2 + 4 * j := by
    rw [if_pos he]; ring_nf; omega
  have h1 := W.natDegree_preΨ'_le (2 * (j + 1))
  have h2 := W.coeff_preΨ' (R := K) (2 * (j + 1))
  rw [hd] at h1 h2
  rw [if_pos he, Nat.mul_div_cancel_left _ two_pos] at h2
  exact ⟨h1, h2⟩

theorem sq_mul_deg {p q : K[X]} {dp dq : ℕ} {cp cq : K} (hp : p.natDegree ≤ dp ∧ p.coeff dp = cp)
    (hq : q.natDegree ≤ dq ∧ q.coeff dq = cq) :
    (p ^ 2 * q).natDegree ≤ 2 * dp + dq ∧ (p ^ 2 * q).coeff (2 * dp + dq) = cp ^ 2 * cq := by
  have hp2 : (p ^ 2).natDegree ≤ 2 * dp := natDegree_pow_le_of_le 2 hp.1
  refine ⟨(natDegree_mul_le).trans (by omega), ?_⟩
  rw [coeff_mul_add_eq_of_natDegree_le hp2 hq.1, coeff_pow_of_natDegree_le hp.1, hp.2, hq.2]

theorem mul_sq_deg {p q : K[X]} {dp dq : ℕ} {cp cq : K} (hp : p.natDegree ≤ dp ∧ p.coeff dp = cp)
    (hq : q.natDegree ≤ dq ∧ q.coeff dq = cq) :
    (p * q ^ 2).natDegree ≤ dp + 2 * dq ∧ (p * q ^ 2).coeff (dp + 2 * dq) = cp * cq ^ 2 := by
  have hq2 : (q ^ 2).natDegree ≤ 2 * dq := natDegree_pow_le_of_le 2 hq.1
  refine ⟨(natDegree_mul_le).trans (by omega), ?_⟩
  rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq2, coeff_pow_of_natDegree_le hq.1, hp.2, hq.2]

theorem sub_deg {A B : K[X]} {m : ℕ} {a b : K} (hA : A.natDegree ≤ m ∧ A.coeff m = a)
    (hB : B.natDegree ≤ m ∧ B.coeff m = b) (hab : a - b ≠ 0) :
    (A - B).natDegree = m ∧ (A - B).leadingCoeff = a - b := by
  have hle : (A - B).natDegree ≤ m := (natDegree_sub_le A B).trans (max_le hA.1 hB.1)
  have hc : (A - B).coeff m = a - b := by rw [coeff_sub, hA.2, hB.2]
  have hd : (A - B).natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact hab)
  exact ⟨hd, by rw [leadingCoeff, hd, hc]⟩

theorem Wn_odd (j : ℕ) : (Wn W ((2 * j + 3 : ℕ) : ℤ)).natDegree = OMA.S_mo_279406_c2.degM (2 * j + 3) ∧
    (Wn W ((2 * j + 3 : ℕ) : ℤ)).leadingCoeff = 1 := by
  have e1 : ((2 * j + 3 : ℕ) : ℤ) - 1 = ((2 * (j + 1) : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((2 * j + 3 : ℕ) : ℤ) + 2 = ((2 * (j + 2) + 1 : ℕ) : ℤ) := by push_cast; ring
  have e3 : ((2 * j + 3 : ℕ) : ℤ) - 2 = ((2 * j + 1 : ℕ) : ℤ) := by push_cast; ring
  have e4 : ((2 * j + 3 : ℕ) : ℤ) + 1 = ((2 * ((j + 1) + 1) : ℕ) : ℤ) := by push_cast; ring
  rw [Wn, e1, e2, e3, e4, preΨ_ofNat, preΨ_ofNat, preΨ_ofNat, preΨ_ofNat]
  have hA := sq_mul_deg (pe W j) (po W (j + 2))
  have hB := mul_sq_deg (po W j) (pe W (j + 1))
  have hne : ¬ Even (2 * j + 3) := by
    rw [show 2 * j + 3 = 2 * (j + 1) + 1 by ring]; exact Nat.not_even_two_mul_add_one _
  have hm : OMA.S_mo_279406_c2.degM (2 * j + 3) =
      2 * (2 * j ^ 2 + 4 * j) + (2 * (j + 2) ^ 2 + 2 * (j + 2)) := by
    unfold OMA.S_mo_279406_c2.degM; rw [if_neg hne]; ring_nf; omega
  have hm' : 2 * j ^ 2 + 2 * j + 2 * (2 * (j + 1) ^ 2 + 4 * (j + 1)) =
      2 * (2 * j ^ 2 + 4 * j) + (2 * (j + 2) ^ 2 + 2 * (j + 2)) := by ring
  rw [hm]; rw [hm'] at hB
  have hv : ((j + 1 : ℕ) : K) ^ 2 * ((2 * (j + 2) + 1 : ℕ) : K) -
      ((2 * j + 1 : ℕ) : K) * ((j + 1 + 1 : ℕ) : K) ^ 2 = 1 := by push_cast; ring
  have := sub_deg hA hB (by rw [hv]; exact one_ne_zero)
  rw [hv] at this
  exact this

theorem Wn_even (h2 : (2 : K) ≠ 0) (j : ℕ) :
    (Wn W ((2 * j + 4 : ℕ) : ℤ)).natDegree = OMA.S_mo_279406_c2.degM (2 * j + 4) ∧
    (Wn W ((2 * j + 4 : ℕ) : ℤ)).leadingCoeff = 2 := by
  have e1 : ((2 * j + 4 : ℕ) : ℤ) - 1 = ((2 * (j + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((2 * j + 4 : ℕ) : ℤ) + 2 = ((2 * ((j + 2) + 1) : ℕ) : ℤ) := by push_cast; ring
  have e3 : ((2 * j + 4 : ℕ) : ℤ) - 2 = ((2 * (j + 1) : ℕ) : ℤ) := by push_cast; ring
  have e4 : ((2 * j + 4 : ℕ) : ℤ) + 1 = ((2 * (j + 2) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [Wn, e1, e2, e3, e4, preΨ_ofNat, preΨ_ofNat, preΨ_ofNat, preΨ_ofNat]
  have hA := sq_mul_deg (po W (j + 1)) (pe W (j + 2))
  have hB := mul_sq_deg (pe W j) (po W (j + 2))
  have he : Even (2 * j + 4) := ⟨j + 2, by ring⟩
  have hm : OMA.S_mo_279406_c2.degM (2 * j + 4) =
      2 * (2 * (j + 1) ^ 2 + 2 * (j + 1)) + (2 * (j + 2) ^ 2 + 4 * (j + 2)) := by
    unfold OMA.S_mo_279406_c2.degM; rw [if_pos he]; ring_nf; omega
  have hm' : 2 * j ^ 2 + 4 * j + 2 * (2 * (j + 2) ^ 2 + 2 * (j + 2)) =
      2 * (2 * (j + 1) ^ 2 + 2 * (j + 1)) + (2 * (j + 2) ^ 2 + 4 * (j + 2)) := by ring
  rw [hm]; rw [hm'] at hB
  have hv : ((2 * (j + 1) + 1 : ℕ) : K) ^ 2 * ((j + 2 + 1 : ℕ) : K) -
      ((j + 1 : ℕ) : K) * ((2 * (j + 2) + 1 : ℕ) : K) ^ 2 = 2 := by push_cast; ring
  have := sub_deg hA hB (by rw [hv]; exact h2)
  rw [hv] at this
  exact this

theorem exact_deg {p : K[X]} {d : ℕ} {c : K} (hp : p.natDegree ≤ d ∧ p.coeff d = c) (hc : c ≠ 0) :
    p.natDegree = d ∧ p.leadingCoeff = c ∧ p ≠ 0 := by
  have hd : p.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero hp.1 (by rw [hp.2]; exact hc)
  refine ⟨hd, by rw [leadingCoeff, hd, hp.2], ?_⟩
  rintro rfl; simp at hp; exact hc hp.symm

theorem UV_deg (h2 : (2 : K) ≠ 0) {n : ℕ} (hn0 : 0 < n) (hn : (n : K) ≠ 0) :
    (Uof W n).Monic ∧ (Uof W n).natDegree = OMA.S_mo_279406_c2.degM n ∧
    (Vof W n).natDegree = OMA.S_mo_279406_c2.degM n ∧ (Vof W n).leadingCoeff = (n : K) ^ 3 := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hΨ₂ : W.Ψ₂Sq ≠ 0 := W.Ψ₂Sq_ne_zero h4
  have hi : (2 : K)⁻¹ ≠ 0 := inv_ne_zero h2
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · -- even `n = 2k`
    have hE : Even ((2 * k : ℕ) : ℤ) := by rw [Int.even_coe_nat]; exact even_two_mul k
    rcases k with _ | _ | j
    · omega
    · -- `n = 2`
      have hW : Wn W ((2 * (0 + 1) : ℕ) : ℤ) = W.preΨ₄ := by norm_num [Wn]
      have hP : W.preΨ ((2 * (0 + 1) : ℕ) : ℤ) = 1 := by norm_num
      unfold Uof Vof OMA.S_mo_279406_c2.Vn
      rw [if_pos hE, if_pos hE, hW, hP]
      have hdeg : OMA.S_mo_279406_c2.degM (2 * (0 + 1)) = 6 := by decide
      rw [hdeg]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, W.leadingCoeff_preΨ₄ h2, inv_mul_cancel₀ h2]
      · rw [natDegree_C_mul hi, W.natDegree_preΨ₄ h2]
      · rw [one_pow, mul_one, natDegree_C_mul hi, natDegree_pow, W.natDegree_Ψ₂Sq h4]
      · rw [one_pow, mul_one, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow,
          W.leadingCoeff_Ψ₂Sq h4]
        rw [show (4 : K) ^ 2 = 2 * 8 by norm_num, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
        norm_num
    · -- `n = 2j + 4`
      have hn' : 2 * (j + 1 + 1) = 2 * j + 4 := by ring
      rw [hn'] at hE hn ⊢
      obtain ⟨hWd, hWl⟩ := Wn_even W h2 j
      have e0 : ((2 * j + 4 : ℕ) : ℤ) = ((2 * ((j + 1) + 1) : ℕ) : ℤ) := by push_cast; ring
      have hc : ((j + 1 + 1 : ℕ) : K) ≠ 0 := by
        intro h; apply hn
        rw [show ((2 * j + 4 : ℕ) : K) = 2 * ((j + 1 + 1 : ℕ) : K) by push_cast; ring, h, mul_zero]
      obtain ⟨hPd, hPl, hP0⟩ := exact_deg (pe W (j + 1)) hc
      unfold Uof Vof OMA.S_mo_279406_c2.Vn
      rw [if_pos hE, if_pos hE]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, hWl, inv_mul_cancel₀ h2]
      · rw [natDegree_C_mul hi, hWd]
      · rw [mul_assoc, natDegree_C_mul hi, natDegree_mul (pow_ne_zero _ (by rw [e0, preΨ_ofNat]; exact hP0))
          (pow_ne_zero _ hΨ₂), natDegree_pow, natDegree_pow, W.natDegree_Ψ₂Sq h4, e0, preΨ_ofNat, hPd]
        have he : Even (2 * j + 4) := ⟨j + 2, by ring⟩
        unfold OMA.S_mo_279406_c2.degM; rw [if_pos he]; ring_nf; omega
      · rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, leadingCoeff_pow,
          W.leadingCoeff_Ψ₂Sq h4, e0, preΨ_ofNat, hPl]
        field_simp
        push_cast; ring
  · -- odd `n = 2k + 1`
    have hO : ¬ Even ((2 * k + 1 : ℕ) : ℤ) := by
      rw [Int.even_coe_nat]; exact Nat.not_even_two_mul_add_one k
    rcases k with _ | j
    · -- `n = 1`
      have hW : Wn W ((2 * 0 + 1 : ℕ) : ℤ) = 1 := by norm_num [Wn]
      unfold Uof Vof OMA.S_mo_279406_c2.Vn
      rw [if_neg hO, if_neg hO, hW]
      norm_num [OMA.S_mo_279406_c2.degM]
    · -- `n = 2j + 3`
      have hn' : 2 * (j + 1) + 1 = 2 * j + 3 := by ring
      rw [hn'] at hO hn ⊢
      obtain ⟨hWd, hWl⟩ := Wn_odd W j
      have e0 : ((2 * j + 3 : ℕ) : ℤ) = ((2 * (j + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
      have hc : ((2 * (j + 1) + 1 : ℕ) : K) ≠ 0 := by rw [hn']; exact hn
      obtain ⟨hPd, hPl, _⟩ := exact_deg (po W (j + 1)) hc
      unfold Uof Vof OMA.S_mo_279406_c2.Vn
      rw [if_neg hO, if_neg hO]
      refine ⟨hWl, hWd, ?_, ?_⟩
      · rw [natDegree_pow, e0, preΨ_ofNat, hPd]
        have hne : ¬ Even (2 * j + 3) := by
          rw [show 2 * j + 3 = 2 * (j + 1) + 1 by ring]; exact Nat.not_even_two_mul_add_one _
        unfold OMA.S_mo_279406_c2.degM; rw [if_neg hne]; ring_nf; omega
      · rw [leadingCoeff_pow, e0, preΨ_ofNat, hPl, hn']

end

section counter

open OMA.S_mo_279406_c2

theorem Wn_two {K : Type} [Field K] (W : WeierstrassCurve K) : Wn W 2 = W.preΨ₄ := by
  norm_num [Wn]

theorem counter (Ω : ℚ[X][Y]) (h : IsOmega curveE 2 Ω) (U V : ℚ[X]) (hV : V ≠ 0) :
    Affine.CoordinateRing.mk curveE.toAffine (C V * Ω) ≠
      Affine.CoordinateRing.mk curveE.toAffine (C U * Y * curveE.ψ 2 ^ 3) := by
  intro H
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have he := eta_eq curveE h2 (n := 2) (by norm_num) h
  unfold etaOf eta0 at he
  rw [if_pos (by decide : Even (2 : ℤ)), Wn_two, mul_one] at he
  have ha1 : curveE.a₁ = 0 := rfl
  have ha3 : curveE.a₃ = 1 := rfl
  rw [ha1, ha3, ψ_two] at he
  rw [ψ_two] at H
  set y := mkc curveE Y with hy
  set x := mkc curveE (C X) with hx
  have hψe : curveE.ψ₂ = 2 * Y + 1 := by
    rw [ψ₂, Affine.polynomialY, ha1, ha3, two_eq_CC]; simp
  have hψ : mkc curveE curveE.ψ₂ = 2 * y + 1 := by
    rw [hψe, map_add, map_mul, map_one, map_ofNat]
  have hpoly : curveE.toAffine.polynomial = Y ^ 2 + Y - C (X ^ 3) := by
    simp [WeierstrassCurve.Affine.polynomial, curveE]
  have hrel : y ^ 2 = x ^ 3 - y := by
    have h0 : mkc curveE (Y ^ 2 + Y - C (X ^ 3)) = 0 := by
      rw [← hpoly]; exact AdjoinRoot.mk_self
    simp only [map_sub, map_add, map_pow] at h0
    rw [← hy, ← hx] at h0
    linear_combination h0
  have hm2 : mkc curveE (2 : ℚ[X][Y]) = 2 := map_ofNat _ 2
  simp only [map_mul, map_pow, map_add, map_zero, map_one, zero_mul, add_zero,
    one_mul, hψ, hm2] at he H
  rw [← hy] at H
  set v := mkc curveE (C V)
  set u := mkc curveE (C U)
  set P := mkc curveE (C curveE.preΨ₄)
  set w := Affine.CoordinateRing.mk curveE.toAffine Ω
  have h2Ω : 2 * w = P - (2 * y + 1) ^ 3 := by linear_combination he
  let p : ℚ[X] := V * (curveE.preΨ₄ - (4 * X ^ 3 + 1)) - 4 * U * (4 * X ^ 3 + 1) * X ^ 3
  let q : ℚ[X] := 2 * (U - V) * (4 * X ^ 3 + 1)
  have hpq : p • (1 : curveE.toAffine.CoordinateRing) + q • y = 0 := by
    rw [Affine.CoordinateRing.smul, Affine.CoordinateRing.smul, mul_one]
    have ep : mkc curveE (C p) = v * (P - (4 * x ^ 3 + 1)) - 4 * u * (4 * x ^ 3 + 1) * x ^ 3 := by
      simp only [p, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, v, P, u, x]
    have eq' : mkc curveE (C q) = 2 * (u - v) * (4 * x ^ 3 + 1) := by
      simp only [q, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, v, u, x]
    rw [ep, eq']
    linear_combination 2 * H - v * h2Ω +
      (4 * v * (2 * y + 1) + u * (8 * y * (2 * y + 1) + 4 * (4 * x ^ 3 + 1))) * hrel
  obtain ⟨hp, hq⟩ := Affine.CoordinateRing.smul_basis_eq_zero hpq
  have hX : (4 * X ^ 3 + 1 : ℚ[X]) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
  have hUV : U = V := by
    have : (2 * (U - V) : ℚ[X]) = 0 := (mul_eq_zero.mp hq).resolve_right hX
    have : U - V = 0 := (mul_eq_zero.mp this).resolve_left (by
      intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this)
    exact sub_eq_zero.mp this
  have hB : (curveE.preΨ₄ - (4 * X ^ 3 + 1) - 4 * (4 * X ^ 3 + 1) * X ^ 3 : ℚ[X]) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 0) h0
    norm_num [WeierstrassCurve.preΨ₄, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, curveE] at this
  have hp' : V * (curveE.preΨ₄ - (4 * X ^ 3 + 1) - 4 * (4 * X ^ 3 + 1) * X ^ 3) = 0 := by
    rw [← hp]; simp only [p, hUV]; ring
  exact hV ((mul_eq_zero.mp hp').resolve_right hB)

end counter

-- The parent's proof (@faddat, pull request #207711), unchanged apart from its name.
theorem parent : ∀ n : ℕ, 0 < n →
    (∃ F G : Polynomial (MvPolynomial (Fin 5) ℤ), ∀ (K : Type) [Field K] (W : WeierstrassCurve K),
      W.Φ n = F.map (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]) ∧
      W.ΨSq n = G.map (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆])) ∧
    ∀ (K : Type) [Field K] (W : WeierstrassCurve K),
      (W.Φ n).natDegree = n ^ 2 ∧ (W.Φ n).leadingCoeff = 1 ∧
      ((n : K) ≠ 0 → (W.ΨSq n).natDegree = n ^ 2 - 1 ∧ (W.ΨSq n).leadingCoeff = (n : K) ^ 2) := by
  intro n hn
  let U : WeierstrassCurve (MvPolynomial (Fin 5) ℤ) :=
    ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩
  refine ⟨⟨U.Φ n, U.ΨSq n, fun K _ W => ?_⟩, fun K _ W => ?_⟩
  · have hU : U.map (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆])
        = W := by
      ext <;> simp [U]
    rw [← WeierstrassCurve.map_Φ, ← WeierstrassCurve.map_ΨSq, hU]
    exact ⟨rfl, rfl⟩
  · refine ⟨?_, W.leadingCoeff_Φ _, fun h => ?_⟩
    · rw [W.natDegree_Φ]; simp
    · have h' : ((n : ℤ) : K) ≠ 0 := by simpa using h
      refine ⟨?_, ?_⟩
      · rw [W.natDegree_ΨSq h']; simp
      · rw [W.leadingCoeff_ΨSq h']; simp

end OMA.P_mo_279406_c2

theorem OMA.solution : type_of% @OMA.S_mo_279406_c2.main := by
  refine ⟨OMA.P_mo_279406_c2.parent, ?_, ?_, ?_⟩
  · intro n hn0 K _ W h2 hn
    have hn' : ((n : ℤ) : K) ≠ 0 := by exact_mod_cast hn
    obtain ⟨hU, hUd, hVd, hVl⟩ := OMA.P_mo_279406_c2.UV_deg W h2 hn0 hn
    exact ⟨⟨OMA.P_mo_279406_c2.Ω0 W n, OMA.P_mo_279406_c2.isOmega_Ω0 W h2 n⟩,
      fun _ _ h h' => OMA.P_mo_279406_c2.unique W h2 hn' h h',
      hVd, hVl, OMA.P_mo_279406_c2.Uof W n, hU, hUd,
      fun _ h => OMA.P_mo_279406_c2.eta_identity W h2 hn' h,
      fun ha1 ha3 _ h => OMA.P_mo_279406_c2.y_identity W h2 hn' ha1 ha3 h⟩
  · exact ⟨OMA.P_mo_279406_c2.Ω0 OMA.S_mo_279406_c2.curveE 2,
      OMA.P_mo_279406_c2.isOmega_Ω0 OMA.S_mo_279406_c2.curveE (by norm_num) 2⟩
  · intro Ω h U V hV
    exact OMA.P_mo_279406_c2.counter Ω h U V hV
