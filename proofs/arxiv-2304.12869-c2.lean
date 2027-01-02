import OMAStatements.S_arxiv_2304_12869_c2
import Mathlib

/-
Route: `ψ j = ψ(1)^(val j)`, so the values of `ψ` are the powers of `z = ψ 1`, an `n`-th root of unity,
primitive of order `d = orderOf z ∣ n`, and `ℚ(ψ) = ℚ(z)`; its degree is that of the minimal polynomial
`Φ_d` (irreducibility of cyclotomic polynomials over `ℚ`). Conversely `AddChar.zmodChar` sends `1` to a
given `ζ` with `ζ^n = 1`.
-/

namespace K2_arxiv_2304_12869

open OMA.S_arxiv_2304_12869_c2

lemma values (n : ℕ) [NeZero n] (ψ : AddChar (ZMod n) ℂ) (j : ZMod n) : ψ j = ψ 1 ^ j.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

lemma field_eq (n : ℕ) [NeZero n] (ψ : AddChar (ZMod n) ℂ) :
    fieldOfValues ψ = IntermediateField.adjoin ℚ {ψ 1} := by
  apply le_antisymm
  · rw [fieldOfValues, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rw [values n ψ j]
    exact pow_mem (IntermediateField.subset_adjoin ℚ ({ψ 1} : Set ℂ) (Set.mem_singleton _)) _
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin ℚ (Set.range ψ) ⟨1, rfl⟩

lemma finrank_eq {d : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d) (hd : 0 < d) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)) = Nat.totient d := by
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral hd).tower_top (A := ℚ)
  rw [IntermediateField.adjoin.finrank hint, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hd,
    Polynomial.natDegree_cyclotomic]

end K2_arxiv_2304_12869

open OMA.S_arxiv_2304_12869_c2 K2_arxiv_2304_12869 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_12869_c2.main := by
  intro n _
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨fun ψ => ?_, fun d hd ζ hζ => ?_⟩
  · have hpow : ψ 1 ^ n = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    have hdvd : orderOf (ψ 1) ∣ n := orderOf_dvd_of_pow_eq_one hpow
    have hprim : IsPrimitiveRoot (ψ 1) (orderOf (ψ 1)) := IsPrimitiveRoot.orderOf _
    have hdpos : 0 < orderOf (ψ 1) := Nat.pos_of_dvd_of_pos hdvd hn
    refine ⟨orderOf (ψ 1), ψ 1, hdvd, hprim, field_eq n ψ, ?_⟩
    rw [field_eq n ψ]
    exact finrank_eq hprim hdpos
  · have hζn : ζ ^ n = 1 := (hζ.pow_eq_one_iff_dvd n).mpr hd
    refine ⟨AddChar.zmodChar n hζn, ?_⟩
    rw [field_eq]
    congr 1
    have := AddChar.zmodChar_apply' (n := n) hζn 1
    simp only [Nat.cast_one, pow_one] at this
    rw [this]
