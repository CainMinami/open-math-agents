import OMAStatements.S_mo_508813_c2
import Mathlib

namespace QuadRoots
open IntermediateField

lemma tot_dvd {F : Type} [Field F] [CharZero F] {m : ℕ} {ζ : F} (hm : 1 ≤ m)
    (h : IsPrimitiveRoot ζ m) [FiniteDimensional ℚ F] : m.totient ∣ Module.finrank ℚ F := by
  have h1 := minpoly.degree_dvd (K := ℚ) (x := ζ) (Algebra.IsIntegral.isIntegral ζ)
  rwa [← Polynomial.cyclotomic_eq_minpoly_rat h hm, Polynomial.natDegree_cyclotomic] at h1

lemma tower (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] (m : ℕ) (ζ : L)
    (hm : 1 ≤ m) (h : IsPrimitiveRoot ζ m) :
    m.totient ∣ Module.finrank ℚ K * Module.finrank K K⟮ζ⟯ := by
  have : CharZero K⟮ζ⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮ζ⟯).injective
  have hint : IsIntegral K ζ := h.isIntegral hm |>.tower_top
  have : FiniteDimensional K K⟮ζ⟯ := adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ K⟮ζ⟯ := FiniteDimensional.trans ℚ K K⟮ζ⟯
  rw [Module.finrank_mul_finrank]
  refine tot_dvd (ζ := AdjoinSimple.gen K ζ) hm ?_
  refine IsPrimitiveRoot.of_map_of_injective (f := algebraMap K⟮ζ⟯ L) ?_
    (algebraMap K⟮ζ⟯ L).injective
  simpa using h

lemma small {l n : ℕ} (hl : l.Prime) (hn : 1 ≤ n) (h : (l ^ n).totient ∣ 2) :
    l ^ n = 2 ∨ l ^ n = 3 ∨ l ^ n = 4 := by
  have h2 := Nat.le_of_dvd two_pos h
  rw [Nat.totient_prime_pow hl hn] at h2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h2
  have hl2 := hl.two_le
  have hpos : 1 ≤ l ^ k := Nat.one_le_pow _ _ hl.pos
  have hl3 : l ≤ 3 := by
    have : 1 * (l - 1) ≤ l ^ k * (l - 1) := Nat.mul_le_mul_right _ hpos
    omega
  have hk : k < 2 := by
    by_contra hk
    have h4 : 2 ^ 2 ≤ l ^ k :=
      (Nat.pow_le_pow_left hl2 2).trans (Nat.pow_le_pow_right hl.pos (by omega))
    have : l ^ k * 1 ≤ l ^ k * (l - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  interval_cases l <;> interval_cases k <;> simp_all

lemma no_real {m : ℕ} (hm : 2 < m) {K : Type} [Field K] {ζ : K} (h : IsPrimitiveRoot ζ m) :
    IsEmpty (K →+* ℝ) := by
  refine ⟨fun f => ?_⟩
  have h1 : IsPrimitiveRoot (f ζ) m := h.map_of_injective f.injective
  have h2 : |f ζ| ^ m = 1 := by rw [← abs_pow, h1.pow_eq_one, abs_one]
  have h3 : |f ζ| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by omega)).1 h2
  have h4 : (f ζ) ^ 2 = 1 := by rw [← sq_abs, h3, one_pow]
  have := Nat.le_of_dvd two_pos (h1.dvd_of_pow_eq_one _ h4)
  omega

lemma exist {m : ℕ} (hm : 1 ≤ m) (ht : m.totient = 2) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
        ∃ ζ : K, IsPrimitiveRoot ζ m := by
  have : NeZero m := ⟨by omega⟩
  have hcyc : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := by
    convert CyclotomicField.isCyclotomicExtension m ℚ
    · rfl
    · exact Subsingleton.elim _ _
  refine ⟨CyclotomicField m ℚ, inferInstance, inferInstance, ?_, _,
    IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)⟩
  rw [IsCyclotomicExtension.finrank (n := m) (CyclotomicField m ℚ)
    (Polynomial.cyclotomic.irreducible_rat hm), ht]

end QuadRoots

theorem OMA.solution : type_of% @OMA.S_mo_508813_c2.main := by
  have key : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      ∀ (ℓ n : ℕ) (ζ : K), ℓ.Prime → 1 ≤ n → IsPrimitiveRoot ζ (ℓ ^ n) →
        ℓ ^ n = 2 ∨ ℓ ^ n = 3 ∨ ℓ ^ n = 4 := by
    intro K _ _ hK l n ζ hl hn h
    exact QuadRoots.small hl hn (hK ▸ QuadRoots.tot_dvd (Nat.one_le_pow _ _ hl.pos) h)
  refine ⟨QuadRoots.tower, key, ?_, ?_⟩
  · intro K L _ _ _ _ hK l ζ hl h5 h
    have h1 := QuadRoots.tower K L l ζ hl.one_le h
    have : FiniteDimensional K (IntermediateField.adjoin K {ζ}) :=
      IntermediateField.adjoin.finiteDimensional ((h.isIntegral hl.pos).tower_top)
    have hp : 0 < Module.finrank K (IntermediateField.adjoin K {ζ}) := Module.finrank_pos
    rw [hK, Nat.totient_prime hl] at h1
    have h2 := Nat.le_of_dvd (by omega) h1
    refine ⟨?_, h2, by omega⟩
    rintro ⟨x, hx⟩
    have := key K hK l 1 x hl le_rfl (by simpa using hx)
    simp only [pow_one] at this
    omega
  · rintro m hm
    refine ⟨QuadRoots.exist (by omega) ?_, fun K _ ζ h => QuadRoots.no_real (by omega) h⟩
    rcases hm with rfl | rfl <;> decide
