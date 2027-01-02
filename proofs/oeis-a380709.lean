import OMAStatements.S_oeis_a380709
import Mathlib

namespace P380709

open OMA.S_oeis_a380709 PowerSeries

instance : CharP (PowerSeries (ZMod 2)) 2 := charP_of_injective_ringHom C_injective 2

noncomputable def F (r : ℕ) : PowerSeries (ZMod 2) := mk fun n => ((4 * n + r - 1).choose n : ZMod 2)

theorem luc (a k r s : ℕ) (hr : r < 2) (hs : s < 2) :
    ((2 * a + r).choose (2 * k + s) : ZMod 2) = (r.choose s : ZMod 2) * (a.choose k : ZMod 2) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).2
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 * a + r) (k := 2 * k + s))
  rwa [Nat.cast_mul, show (2 * a + r) % 2 = r by omega, show (2 * k + s) % 2 = s by omega,
    show (2 * a + r) / 2 = a by omega, show (2 * k + s) / 2 = k by omega] at h

theorem frob (f : PowerSeries (ZMod 2)) : f ^ 2 = expand 2 two_ne_zero f := by
  rw [expand, ← MvPowerSeries.map_frobenius_expand 2 two_ne_zero, ZMod.frobenius_zmod,
    MvPowerSeries.map_id]
  rfl

theorem F_split (r : ℕ) : F r = F ((r + 1) / 2) ^ 2 +
    (((r + 1) % 2 : ℕ) : PowerSeries (ZMod 2)) * (X ^ 1 * F ((r + 5) / 2) ^ 2) := by
  rw [frob, frob, ← map_natCast (C (R := ZMod 2))]
  ext n
  rw [map_add, coeff_C_mul, coeff_X_pow_mul', coeff_expand, coeff_expand]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases m with _ | m
    · simp [F]
    simp only [F, coeff_mk]
    rw [show 4 * (2 * (m + 1)) + r - 1 = 2 * (4 * m + 3 + (r + 1) / 2) + (r + 1) % 2 by omega,
      show 2 * (m + 1) = 2 * (m + 1) + 0 by omega, luc _ _ _ _ (by omega) (by omega)]
    simp [show ¬ 2 ∣ 2 * (m + 1) - 1 by omega,
      show 4 * (m + 1) + (r + 1) / 2 - 1 = 4 * m + 3 + (r + 1) / 2 by omega]
  · simp only [F, coeff_mk]
    rw [show 4 * (2 * m + 1) + r - 1 = 2 * (4 * m + (r + 3) / 2) + (r + 1) % 2 by omega,
      luc _ _ _ _ (by omega) (by omega)]
    simp [show 4 * m + (r + 5) / 2 - 1 = 4 * m + (r + 3) / 2 by omega]

theorem cancel {U W : PowerSeries (ZMod 2)} (hW : constantCoeff W = 0) (h : U = U * W) : U = 0 :=
  (mul_right_eq_self₀.1 h.symm).resolve_left fun e => by simp [e] at hW

theorem Ds_eq : F 2 = 1 + X * F 2 ^ 4 := by
  have h1 : F 1 = 1 := by
    refine sub_eq_zero.1 (cancel (W := F 1 - 1) (by simp [F]) ?_)
    have := F_split 1
    grind
  have h := F_split 2
  have h3 := F_split 3
  grind

theorem map_abs (G : PowerSeries ℤ) : map (Int.castRingHom (ZMod 2)) (absPS G) =
    map (Int.castRingHom (ZMod 2)) G := by
  ext n
  simp [absPS, ZMod.intCast_abs_mod_two]

theorem modA (A : PowerSeries ℤ) (h : IsGF A) : map (Int.castRingHom (ZMod 2)) A = F 0 := by
  obtain ⟨B, hB, hA⟩ := h
  have h1 := congrArg (map (Int.castRingHom (ZMod 2))) hB
  have h2 := congrArg (map (Int.castRingHom (ZMod 2))) hA
  simp [map_abs] at h1 h2
  have h4 : map (Int.castRingHom (ZMod 2)) B = F 2 := by
    refine sub_eq_zero.1 (cancel (W := X * (map (Int.castRingHom (ZMod 2)) B - F 2) ^ 3) (by simp) ?_)
    have := Ds_eq
    grind
  rw [h2, h4]
  refine sub_eq_zero.1 (cancel (W := 1 + X * F 2 ^ 3 - F 0) (by simp [F]) ?_)
  have := F_split 0
  have := Ds_eq
  grind

noncomputable def b : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    let S := mk fun i => if h : i < n + 1 then b i else 0;
    -coeff n (absPS S ^ 3 * S)

theorem exists_gf : ∃ A, IsGF A := by
  refine ⟨1 + X * absPS (mk b) ^ 3, mk b, ?_, rfl⟩
  ext (_ | n)
  · simp [b]
  have key : ∀ S, X ^ (n + 1) ∣ S - mk b →
      coeff n (absPS S ^ 3 * S) = coeff n (absPS (mk b) ^ 3 * mk b) := by
    intro S h
    have h' : X ^ (n + 1) ∣ absPS S - absPS (mk b) := by
      simp_all [X_pow_dvd_iff, absPS, sub_eq_zero]
    rw [← sub_eq_zero, ← map_sub]
    exact X_pow_dvd_iff.1 (dvd_mul_sub_mul (h'.trans (sub_dvd_pow_sub_pow _ _ 3)) h) n (lt_add_one n)
  rw [add_mul, one_mul, mul_assoc, map_add, coeff_succ_X_mul, coeff_mk, b, coeff_one,
    if_neg n.succ_ne_zero, neg_add_eq_zero]
  exact key _ (X_pow_dvd_iff.2 fun m hm => by simp [Nat.le_of_lt_succ hm])

end P380709

theorem OMA.solution : type_of% @OMA.S_oeis_a380709.main :=
  ⟨P380709.exists_gf, fun A h n => (ZMod.intCast_eq_intCast_iff _ _ 2).mp <| by
    simpa [P380709.F] using congrArg (PowerSeries.coeff n) (P380709.modA A h)⟩
