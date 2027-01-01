import OMAStatements.S_mo_285854_c2
import Mathlib

namespace W285854
open OMA.S_mo_285854_c2
open scoped LinearAlgebra.Projectivization

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private lemma mem_mk (h3 : Module.finrank F K = 3) (c : F) (v : K × F) (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ points F K c ↔ Algebra.norm F v.1 = c * v.2 ^ 3 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  have ha0 : (a : F) ^ 3 ≠ 0 := pow_ne_zero _ a.ne_zero
  show Algebra.norm F (Projectivization.mk F v hv).rep.1 = c * (Projectivization.mk F v hv).rep.2 ^ 3 ↔ _
  rw [← ha]
  have e1 : (a • v).1 = algebraMap F K a * v.1 := by rw [← Algebra.smul_def]; rfl
  have e2 : (a • v).2 = a * v.2 := rfl
  rw [e1, e2, map_mul, Algebra.norm_algebraMap, h3, mul_pow, mul_left_comm]
  exact mul_right_inj' ha0

private lemma card_norm [Finite F] (h3 : Module.finrank F K = 3) {c : F} (hc : c ≠ 0) :
    Nat.card {x : K // Algebra.norm F x = c} = Nat.card F ^ 2 + Nat.card F + 1 := by
  have : FiniteDimensional F K := FiniteDimensional.of_finrank_pos (by omega)
  have : Finite K := Module.finite_of_finite F
  let f : Kˣ →* Fˣ := Units.map (Algebra.norm F (S := K))
  have hf : Function.Surjective f := FiniteField.unitsMap_norm_surjective F K
  obtain ⟨y, hy⟩ := hf (Units.mk0 c hc)
  have hy' : Algebra.norm F (y : K) = c := congrArg Units.val hy
  let e : f.ker ≃ {x : K // Algebra.norm F x = c} :=
    { toFun := fun u => ⟨(y : K) * (u.1 : K), by
        have : Algebra.norm F ((u.1 : Kˣ) : K) = 1 := congrArg Units.val (MonoidHom.mem_ker.1 u.2)
        rw [map_mul, hy', this, mul_one]⟩
      invFun := fun x => ⟨y⁻¹ * Units.mk0 x.1 (fun h => hc (by rw [← x.2, h, Algebra.norm_zero])), by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_eq_one]
        ext; exact x.2.symm⟩
      left_inv := fun u => by ext; simp
      right_inv := fun x => by ext; simp }
  rw [← Nat.card_congr e]
  have h1 := f.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hf, Subgroup.card_top, Nat.card_units, Nat.card_units,
    Module.natCard_eq_pow_finrank (K := F) (V := K), h3] at h1
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨m, hm⟩ : ∃ m, Nat.card F = m + 2 := ⟨Nat.card F - 2, by omega⟩
  rw [hm] at h1 ⊢
  have h2 : (m + 2) ^ 3 - 1 = ((m + 2) ^ 2 + (m + 2) + 1) * (m + 2 - 1) := by
    have : (m + 2) ^ 3 = ((m + 2) ^ 2 + (m + 2) + 1) * (m + 1) + 1 := by ring
    rw [this]; rfl
  rw [h2] at h1
  exact Nat.eq_of_mul_eq_mul_right (by omega) h1

private lemma count [Finite F] (h3 : Module.finrank F K = 3) {c : F} (hc : c ≠ 0) :
    Nat.card (points F K c) = Nat.card F ^ 2 + Nat.card F + 1 := by
  rw [← card_norm h3 hc]
  have hn : ∀ x : K, ((x, 1) : K × F) ≠ 0 := fun x h => one_ne_zero (congrArg Prod.snd h)
  refine (Nat.card_congr (Equiv.ofBijective
    (fun x : {x : K // Algebra.norm F x = c} => (⟨Projectivization.mk F (x.1, 1) (hn x.1),
      (mem_mk h3 c _ _).2 (by simp [x.2])⟩ : points F K c)) ⟨?_, ?_⟩)).symm
  · intro x y h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 (congrArg Subtype.val h)
    have h2 : a * 1 = 1 := congrArg Prod.snd ha
    have h1 : a • y.1 = x.1 := congrArg Prod.fst ha
    rw [mul_one] at h2
    rw [h2, one_smul] at h1
    exact Subtype.ext h1.symm
  · rintro ⟨P, hP⟩
    induction P using Projectivization.ind with
    | h v hv =>
      have h := (mem_mk h3 c v hv).1 hP
      have hw : v.2 ≠ 0 := by
        intro hw
        have : FiniteDimensional F K := FiniteDimensional.of_finrank_pos (by omega)
        rw [hw, zero_pow three_ne_zero, mul_zero, Algebra.norm_eq_zero_iff] at h
        exact hv (Prod.ext h hw)
      refine ⟨⟨v.2⁻¹ • v.1, ?_⟩, Subtype.ext ?_⟩
      · rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, h3, h]
        field_simp
      · refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨v.2⁻¹, ?_⟩
        exact Prod.ext rfl (inv_mul_cancel₀ hw)

end W285854

open W285854 OMA.S_mo_285854_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_285854_c2.main := by
  intro F K _ _ _ _ h3 c hc
  have : FiniteDimensional F K := FiniteDimensional.of_finrank_pos (by omega)
  have : Finite K := Module.finite_of_finite F
  refine ⟨count h3 hc, fun x => ?_, fun X₀ X₁ X₂ w h0 => ⟨?_, ?_⟩⟩
  · have := FiniteField.algebraMap_norm_eq_prod_pow F K x
    rw [this, h3]
    simp [Finset.prod_range_succ]
  · rintro ⟨h, h1, h2, h3', -⟩
    have hc' : algebraMap F K c ≠ 0 := by simpa using hc
    have hw : w = 0 := by
      rw [h3', zero_mul] at h
      have := (mul_eq_zero.1 h.symm).resolve_left hc'
      exact pow_eq_zero_iff three_ne_zero |>.1 this
    refine ⟨hw, ?_⟩
    rcases mul_eq_zero.1 h1 with a | a <;> rcases mul_eq_zero.1 h2 with b | b <;> rcases mul_eq_zero.1 h3' with d | d <;> simp [*]
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
