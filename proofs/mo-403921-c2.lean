import OMAStatements.S_mo_403921_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_403921_c2

instance p2 : (Ideal.span {(2:ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two

instance m2 : (Ideal.span {(2:ℤ)}).IsMaximal :=
  p2.isMaximal (by simp)

abbrev Z2 := Localization.AtPrime (Ideal.span {(2:ℤ)})

theorem ext_sub : Subsingleton (⋀[ℤ]^2 Z2) := by
  rw [← Submodule.subsingleton_iff ℤ, ← subsingleton_iff_bot_eq_top,
    ← exteriorPower.ιMulti_span ℤ 2 Z2, eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨v, rfl⟩
  obtain ⟨p, s, hp⟩ := IsLocalization.exists_mk'_eq (Ideal.span {(2:ℤ)}).primeCompl (v 0)
  obtain ⟨q, t, hq⟩ := IsLocalization.exists_mk'_eq (Ideal.span {(2:ℤ)}).primeCompl (v 1)
  let e : Z2 := IsLocalization.mk' _ 1 (s * t)
  have h0 : v 0 = (p * t : ℤ) • e := by
    rw [← hp, zsmul_eq_mul, ← eq_intCast (algebraMap ℤ Z2), ← IsLocalization.mk'_eq_mul_mk'_one,
      IsLocalization.mk'_eq_iff_eq]
    congr 1
    push_cast
    ring
  have h1 : v 1 = (q * s : ℤ) • e := by
    rw [← hq, zsmul_eq_mul, ← eq_intCast (algebraMap ℤ Z2), ← IsLocalization.mk'_eq_mul_mk'_one,
      IsLocalization.mk'_eq_iff_eq]
    congr 1
    push_cast
    ring
  have hv : v = fun i => (![(p * t : ℤ), (q * s : ℤ)] i) • (fun _ : Fin 2 => e) i := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  rw [hv, AlternatingMap.map_smul_univ,
    (exteriorPower.ιMulti ℤ 2).map_eq_zero_of_eq (fun _ : Fin 2 => e) (i := 0) (j := 1) rfl (by decide),
    smul_zero]

abbrev P := PowerSeries (ZMod 2)

noncomputable def co : P →ₗ[ℤ] (Fin 2 → ZMod 2) :=
  LinearMap.pi fun i => (PowerSeries.coeff (R := ZMod 2) (i : ℕ)).toAddMonoidHom.toIntLinearMap

noncomputable def detZ : (Fin 2 → ZMod 2) [⋀^Fin 2]→ₗ[ℤ] ZMod 2 :=
  { (Matrix.detRowAlternating (n := Fin 2) (R := ZMod 2)).toMultilinearMap.restrictScalars ℤ with
    map_eq_zero_of_eq' := fun v i j h hij =>
      (Matrix.detRowAlternating (n := Fin 2) (R := ZMod 2)).map_eq_zero_of_eq v h hij }

noncomputable def alt : P [⋀^Fin 2]→ₗ[ℤ] ZMod 2 := detZ.compLinearMap co

noncomputable def phi : ⋀[ℤ]^2 P →ₗ[ℤ] ZMod 2 := exteriorPower.alternatingMapLinearEquiv alt

theorem phi_wedge (a b : P) : phi (wedge P a b) =
    PowerSeries.coeff 0 a * PowerSeries.coeff 1 b - PowerSeries.coeff 1 a * PowerSeries.coeff 0 b := by
  unfold phi wedge
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  have h : alt ![a, b] = Matrix.det (Matrix.of (fun i => co (![a, b] i))) := rfl
  rw [h, Matrix.det_fin_two]
  rfl

theorem sq0 (u : Pˣ) : (PowerSeries.constantCoeff (u : P))^2 = 1 := by
  have h : IsUnit (PowerSeries.constantCoeff (u : P)) := u.isUnit.map _
  have h2 : ∀ x : ZMod 2, IsUnit x → x ^ 2 = 1 := by decide
  exact h2 _ h

theorem sq1 (u : P) : PowerSeries.coeff 1 (u^2) = 0 := by
  rw [pow_two, PowerSeries.coeff_mul]
  have : ∀ x y : ZMod 2, x * y + y * x = 0 := by decide
  simpa [Finset.Nat.antidiagonal_succ] using this _ _

theorem c0 (u : Pˣ) (a : P) : PowerSeries.coeff 0 ((u : P)^2 * a) = PowerSeries.coeff 0 a := by
  simp [sq0 u]

theorem c1 (u : Pˣ) (a : P) : PowerSeries.coeff 1 ((u : P)^2 * a) = PowerSeries.coeff 1 a := by
  rw [PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, sq0 u, sq1]

theorem rel_le : relations P ≤ LinearMap.ker phi := by
  unfold relations
  rw [Submodule.span_le]
  rintro _ ⟨u, a, b, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, phi_wedge, phi_wedge, c0, c1, c0, c1, sub_self]

theorem nontriv : Nontrivial (Coinvariants P) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro h
  have h1 : wedge P 1 PowerSeries.X ∈ LinearMap.ker phi := rel_le (h ▸ Submodule.mem_top)
  rw [LinearMap.mem_ker, phi_wedge] at h1
  simp [PowerSeries.coeff_one] at h1

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_403921_c2.main := by
  refine ⟨⟨Z2, inferInstance, IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _), inferInstance, ?_, ?_, ?_⟩,
    ⟨P, inferInstance, inferInstance, inferInstance, ?_, ?_, nontriv⟩⟩
  · exact IsLocalization.AtPrime.not_isField ℤ (P := Ideal.span {(2:ℤ)}) (by simp) Z2
  · exact ⟨(IsLocalization.AtPrime.equivQuotMaximalIdeal (Ideal.span {(2:ℤ)}) Z2).symm.trans
      (Int.quotientSpanEquivZMod 2)⟩
  · have := ext_sub
    exact (Submodule.mkQ_surjective (OMA.S_mo_403921_c2.relations Z2)).subsingleton
  · exact PowerSeries.not_isField
  · exact ⟨PowerSeries.residueFieldOfPowerSeries⟩
