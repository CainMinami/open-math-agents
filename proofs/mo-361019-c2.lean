import OMAStatements.S_mo_361019_c2
open OMA.S_mo_361019_c2 MvPolynomial
open Finsupp (single)
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]

omit [IsDomain R] [CharZero R] in
private theorem mixed (f : Plane R) :
    pderiv 0 (pderiv 1 f) = pderiv 1 (pderiv 0 f) := by
  ext m
  simp [coeff_pderiv, add_assoc, add_comm, add_left_comm,
    mul_assoc, mul_comm, mul_left_comm]

variable (K : Type) [Field K] [CharZero K] [Algebra K R]

private noncomputable def prim (i : Fin 2) (f : Plane R) : Plane R :=
  ∑ m ∈ f.support, monomial (m + single i 1)
    (coeff m f * algebraMap K R ((m i : K) + 1)⁻¹)

omit [IsDomain R] [CharZero R] in
private theorem diffPrim (i : Fin 2) (f : Plane R) : pderiv i (prim K i f) = f := by
  unfold prim
  rw [map_sum]
  conv => rhs; rw [f.as_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [pderiv_monomial, add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.cast_add, Nat.cast_one, mul_assoc, ← map_natCast (algebraMap K R) (m i),
    ← map_one (algebraMap K R), ← map_add, ← map_mul, inv_mul_cancel₀ (by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)),
    map_one, mul_one]

private theorem independent (f : Plane R) (h : pderiv 0 f = 0) :
    pderiv 0 (prim K 1 f) = 0 := by
  unfold prim
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hz : m 0 = 0 := by
    by_contra hn
    have hl : single (0 : Fin 2) 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    have he := congrArg (coeff (m - single 0 1)) h
    rw [coeff_pderiv, tsub_add_cancel_of_le hl, coeff_zero] at he
    exact (mul_ne_zero (mem_support_iff.mp hm) (by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))) he
  simp [pderiv_monomial, hz]

include K in
private theorem exactForm (A B : Plane R) :
    pderiv 1 A = pderiv 0 B ↔
      ∃ H : Plane R, pderiv 0 H = A ∧ pderiv 1 H = B := by
  constructor
  · intro h
    let U := prim K 0 A
    have hu : pderiv 0 U = A := diffPrim K 0 A
    have hz : pderiv 0 (B - pderiv 1 U) = 0 := by
      rw [map_sub, mixed, hu, h, sub_self]
    refine ⟨U + prim K 1 (B - pderiv 1 U), ?_, ?_⟩
    · rw [map_add, hu, independent K _ hz, add_zero]
    · rw [map_add, diffPrim, add_sub_cancel]
  · rintro ⟨H, rfl, rfl⟩
    exact (mixed H).symm

include K in
private theorem describe : Description R := by
  constructor
  · intro P Q a
    rw [← exactForm K]
    simp only [jacobian, map_sub, pderiv_mul, pderiv_C, pderiv_X_self, mixed,
      zero_mul, mul_one]
    constructor <;> intro h <;> linear_combination -h
  · intro a b
    dsimp only
    have htwo (i : Fin 2) : pderiv i (2 : Plane R) = 0 := by
      rw [show (2 : Plane R) = 1 + 1 by ring, map_add, pderiv_one, add_zero]
    simp [jacobian, pderiv_X, htwo]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_361019_c2.main :=
  ⟨describe ℂ, fun F _ _ => describe F⟩
