import OMAStatements.S_mo_187072_c2
import Mathlib

namespace W7_187072

open OMA.S_mo_187072_c2

theorem bridge (a k : ℕ) :
    G a (k + 1) = ∑ x : ZMod (k + 1), ZMod.stdAddChar ((a : ZMod (k + 1)) * x ^ 2) := by
  unfold G
  have h1 : ∀ m : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((a * m ^ 2 : ℕ) : ℂ) / ((k + 1 : ℕ) : ℂ)) =
      ZMod.stdAddChar (((a * m ^ 2 : ℕ) : ZMod (k + 1))) := by
    intro m; rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  simp only [Nat.cast_add, Nat.cast_one] at h1
  push_cast at h1 ⊢
  simp_rw [h1]
  rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ =>
    ZMod.stdAddChar ((a : ZMod (k + 1)) * (m : ZMod (k + 1)) ^ 2))]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 3
  exact ZMod.natCast_zmod_val (n := k + 1) x

theorem odd_case (a k : ℕ) (hcop : a.Coprime (k + 1)) (hodd : Odd (k + 1)) :
    ‖G a (k + 1)‖ ^ 2 = (k + 1 : ℕ) := by
  set q := k + 1
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  set A : ZMod q := (a : ZMod q)
  have hprim : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar q
  have h2A : IsUnit ((2 : ZMod q) * A) := by
    refine IsUnit.mul ?_ ?_
    · have h2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hodd
      have := (ZMod.unitOfCoprime 2 h2).isUnit
      simpa using this
    · exact (ZMod.unitOfCoprime a hcop).isUnit
  have hG := bridge a k
  have key : G a q * (starRingEnd ℂ) (G a q) = q := by
    rw [hG, map_sum]
    simp_rw [← AddChar.map_neg_eq_conj, Finset.sum_mul_sum, ← AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
    have hshift : ∀ y : ZMod q, ∑ x : ZMod q, ψ (A * x ^ 2 + -(A * y ^ 2)) =
        ∑ h : ZMod q, ψ (y * (2 * A * h)) * ψ (A * h ^ 2) := by
      intro y
      rw [← Equiv.sum_comp (Equiv.addLeft y)]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      show A * (y + h) ^ 2 + -(A * y ^ 2) = _
      ring
    change ∑ y : ZMod q, ∑ x : ZMod q, ψ (A * x ^ 2 + -(A * y ^ 2)) = _
    simp_rw [hshift]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, AddChar.sum_mulShift _ hprim]
    have hz : ∀ h : ZMod q, (2 * A * h = 0 ↔ h = 0) := fun h => h2A.mul_right_eq_zero
    simp_rw [Nat.cast_ite, Nat.cast_zero, hz, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod q)]
    simp [ZMod.card]
  rw [Complex.mul_conj'] at key
  exact_mod_cast key

theorem two_mod_four_case (a q : ℕ) (hq : 0 < q) (hcop : a.Coprime q) (h4 : q % 4 = 2) :
    G a q = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, k + 1 = 2 * (2 * l + 1) := ⟨(k + 1) / 4, by omega⟩
  set q := k + 1
  set c := 2 * l + 1
  have hc : Odd c := ⟨l, rfl⟩
  have ha : Odd a := by
    rcases Nat.even_or_odd a with he | ho
    · exfalso
      have h2a : 2 ∣ a := he.two_dvd
      have h2q : 2 ∣ q := ⟨c, hl⟩
      have := Nat.dvd_gcd h2a h2q
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      have := Nat.le_of_dvd one_pos this
      omega
    · exact ho
  set ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  set A : ZMod q := (a : ZMod q)
  obtain ⟨t, ht⟩ := Odd.mul ha hc
  have hnat : a * c ^ 2 = c + q * t := by
    have : a * c ^ 2 = c * (a * c) := by ring
    rw [this, ht, hl]; ring
  have hq0 : ((q : ℕ) : ZMod q) = 0 := ZMod.natCast_self q
  have h2c : (2 : ZMod q) * (c : ZMod q) = 0 := by
    have : ((2 * c : ℕ) : ZMod q) = 0 := by rw [← hl]; exact hq0
    simpa using this
  have hAc : A * (c : ZMod q) ^ 2 = (c : ZMod q) := by
    have : ((a * c ^ 2 : ℕ) : ZMod q) = ((c + q * t : ℕ) : ZMod q) := by rw [hnat]
    push_cast at this
    rw [hq0, zero_mul, add_zero] at this
    exact this
  have hpsi : ψ (c : ZMod q) = -1 := by
    simp only [ψ, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
    have : 2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) / ((q : ℕ) : ℂ) = Real.pi * Complex.I := by
      rw [show ((q : ℕ) : ℂ) = 2 * c by rw [hl]; push_cast; ring]
      field_simp
    rw [this, Complex.exp_pi_mul_I]
  have hG := bridge a k
  have hneg : ∑ x : ZMod q, ψ (A * x ^ 2) = -∑ x : ZMod q, ψ (A * x ^ 2) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (c : ZMod q))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight]
    have : A * (x + c) ^ 2 = A * x ^ 2 + A * (c : ZMod q) ^ 2 + A * x * (2 * c) := by
      ring
    rw [this, hAc, h2c, mul_zero, add_zero, AddChar.map_add_eq_mul, hpsi]
    ring
  rw [hG]
  exact self_eq_neg.mp hneg

end W7_187072

theorem OMA.solution : type_of% @OMA.S_mo_187072_c2.main := by
  intro a q hq hcop
  refine ⟨fun hodd => ?_, W7_187072.two_mod_four_case a q hq hcop⟩
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  exact W7_187072.odd_case a k hcop hodd
