import OMAStatements.S_mo_37004_c2

open Polynomial OMA.S_mo_37004_c2

namespace StrictTransform

variable {R : Type} [CommRing R] {a b : R} {I : Ideal R[X]}

private theorem finite_cubic (ha : IsUnit a)
    (h : C a * X ^ 3 - C b ∈ I) : Module.Finite R (R[X] ⧸ I) := by
  obtain ⟨u, hu⟩ := ha.exists_left_inv
  have le : Ideal.span {X ^ 3 - C (u * b)} ≤ I := by
    apply (Ideal.span_singleton_le_iff_mem I).mpr
    have hm := I.mul_mem_left (C u) h
    rwa [mul_sub, ← mul_assoc, ← map_mul, hu, map_one, one_mul, ← map_mul] at hm
  let : Module.Finite R (R[X] ⧸ Ideal.span {X ^ 3 - C (u * b)}) :=
    (monic_X_pow_sub_C (u * b) (n := 3) (by decide)).finite_adjoinRoot
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ R le).toLinearMap
    (Ideal.Quotient.factor_surjective le)

private theorem unit_cubic (hb : IsUnit b)
    (h : C a * X ^ 3 - C b ∈ I) : IsUnit (Ideal.Quotient.mk I X) := by
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [map_sub, sub_eq_zero, map_mul, map_pow] at he
  have hu := (hb.map (C : R →+* R[X])).map (Ideal.Quotient.mk I)
  rw [← he] at hu
  exact (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (isUnit_of_mul_isUnit_right hu)

private theorem scubic (a b : R) :
    C (a - 1) * X ^ 3 - C a ∈ sIdeal a b := by
  have h₁ : C a - C b * X ∈ sIdeal a b := Ideal.subset_span (by simp)
  have h₂ : C b - C (a - 1) * X ^ 2 ∈ sIdeal a b := Ideal.subset_span (by simp)
  convert (sIdeal a b).neg_mem ((sIdeal a b).add_mem h₁
    ((sIdeal a b).mul_mem_left X h₂)) using 1
  ring

private theorem tcubic (a b : R) :
    C a * X ^ 3 - C (a - 1) ∈ tIdeal a b := Ideal.subset_span (by simp)

private theorem onS (a b : R) (h : IsUnit (a - 1)) :
    IsUnit (Ideal.Quotient.mk (tIdeal a b) X) ∧ Module.Finite R (R[X] ⧸ sIdeal a b) :=
  ⟨unit_cubic h (tcubic a b), finite_cubic h (scubic a b)⟩

private theorem onT (a b : R) (h : IsUnit a) :
    IsUnit (Ideal.Quotient.mk (sIdeal a b) X) ∧ Module.Finite R (R[X] ⧸ tIdeal a b) :=
  ⟨unit_cubic h (scubic a b), finite_cubic h (tcubic a b)⟩

end StrictTransform

open StrictTransform

theorem OMA.solution : type_of% @OMA.S_mo_37004_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · let J := Ideal.span ({x - 1, x} : Set A)
    apply (Ideal.eq_top_iff_one J).mpr
    have hx : x ∈ J := Ideal.subset_span (by simp)
    have hy : x - 1 ∈ J := Ideal.subset_span (by simp)
    simpa only [sub_sub_cancel] using J.sub_mem hx hy
  · unfold finiteOn
    apply onS
    rw [← map_one (algebraMap A (Localization.Away (x - 1))), ← map_sub]
    exact IsLocalization.Away.algebraMap_isUnit (x - 1)
  · unfold finiteOn
    apply onT
    exact IsLocalization.Away.algebraMap_isUnit x
