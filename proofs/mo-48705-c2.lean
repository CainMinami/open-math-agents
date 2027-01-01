import OMAStatements.S_mo_48705_c2
import Mathlib

namespace P48705
open OMA.S_mo_48705_c2 Polynomial


theorem mem_of {z : (AlgebraicClosure ℚ)} (n : ℕ) (a b : ℚ) (hn : 2 ≤ n)
    (h : z ^ n + algebraMap ℚ (AlgebraicClosure ℚ) a * z + algebraMap ℚ (AlgebraicClosure ℚ) b = 0) : z ∈ L :=
  IntermediateField.subset_adjoin _ _ ⟨n, a, b, hn, by simpa using h⟩

theorem alg_A : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  have h := AlgebraicClosure.isAlgebraic ℚ
  convert h
  exacts [rfl, Subsingleton.elim _ _]

theorem normal_A : Normal ℚ (AlgebraicClosure ℚ) :=
  haveI := alg_A
  haveI : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, inferInstance⟩
  IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)

theorem normal_L : Normal ℚ L := by
  haveI := normal_A
  have h : @Normal ℚ L _ _ (IntermediateField.algebra' L) := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro s
    rw [L, IntermediateField.adjoin_map]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨z, ⟨n, a, b, hn, h⟩, rfl⟩
    exact ⟨n, a, b, hn, by
      change aeval (s z) _ = 0
      rw [aeval_algHom_apply, h, map_zero]⟩
  convert h
  exact Subsingleton.elim _ _

theorem splits_iff {p : ℚ[X]} (hp : p ≠ 0) :
    (p.map (algebraMap ℚ L)).Splits ↔ ∀ z : (AlgebraicClosure ℚ), aeval z p = 0 → z ∈ L := by
  have e : algebraMap ℚ L = @algebraMap ℚ L _ _ (IntermediateField.algebra' L) := Subsingleton.elim _ _
  rw [e, IntermediateField.splits_iff_mem (L := AlgebraicClosure ℚ) (IsAlgClosed.splits _)]
  simp only [mem_rootSet, and_imp]
  exact ⟨fun h z hz => h z hp hz, fun h z _ hz => h z hz⟩

theorem root_mem {p : ℚ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ 3) {z : (AlgebraicClosure ℚ)} (hz : aeval z p = 0) : z ∈ L := by
  let ι := algebraMap ℚ (AlgebraicClosure ℚ)
  have hinj : ∀ {q : ℚ}, q ≠ 0 → ι q ≠ 0 := fun {q} h => (map_ne_zero ι).2 h
  have hsh : ∀ q : ℚ, z + ι q ∈ L → z ∈ L := by
    intro q h
    have h1 := L.sub_mem h (L.algebraMap_mem q)
    have h2 : z + ι q - ι q = z := by ring
    rwa [← h2]
  have e : ι (p.coeff 3) * z ^ 3 + ι (p.coeff 2) * z ^ 2 + ι (p.coeff 1) * z + ι (p.coeff 0) = 0 := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd)] at hz
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Algebra.smul_def] at hz
    linear_combination hz
  have hne : p.coeff 3 ≠ 0 ∨ p.coeff 2 ≠ 0 ∨ p.coeff 1 ≠ 0 ∨ p.coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hp
    ext n
    rcases Nat.lt_or_ge 3 n with hn | hn
    · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
    · interval_cases n
      · exact h.2.2.2
      · exact h.2.2.1
      · exact h.2.1
      · exact h.1
  clear hz hd hp
  generalize p.coeff 3 = a at e hne
  generalize p.coeff 2 = b at e hne
  generalize p.coeff 1 = c at e hne
  generalize p.coeff 0 = d at e hne
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      by_cases hc : c = 0
      · subst hc
        have hd : d ≠ 0 := by simpa using hne
        exact absurd (by simpa using e) (hinj hd)
      · have hc' := hinj hc
        have : z = ι (-d / c) := by
          rw [map_div₀, map_neg, eq_div_iff hc']
          simp only [map_zero, zero_mul, zero_add] at e
          linear_combination e
        rw [this]; exact L.algebraMap_mem _
    · have hb' := hinj hb
      refine mem_of 2 (c / b) (d / b) le_rfl ?_
      change z ^ 2 + ι (c / b) * z + ι (d / b) = 0
      have : z ^ 2 + ι (c / b) * z + ι (d / b) =
          (ι b)⁻¹ * (ι 0 * z ^ 3 + ι b * z ^ 2 + ι c * z + ι d) := by
        rw [map_div₀, map_div₀, map_zero]; field_simp; ring
      rw [this, e, mul_zero]
  · have ha' := hinj ha
    refine hsh (b / (3 * a)) (mem_of 3 (c / a - b ^ 2 / (3 * a ^ 2))
      (2 * b ^ 3 / (27 * a ^ 3) - b * c / (3 * a ^ 2) + d / a) (by norm_num) ?_)
    change (z + ι (b / (3 * a))) ^ 3 + ι (c / a - b ^ 2 / (3 * a ^ 2)) * (z + ι (b / (3 * a))) +
      ι (2 * b ^ 3 / (27 * a ^ 3) - b * c / (3 * a ^ 2) + d / a) = 0
    have : (z + ι (b / (3 * a))) ^ 3 + ι (c / a - b ^ 2 / (3 * a ^ 2)) * (z + ι (b / (3 * a))) +
        ι (2 * b ^ 3 / (27 * a ^ 3) - b * c / (3 * a ^ 2) + d / a) =
        (ι a)⁻¹ * (ι a * z ^ 3 + ι b * z ^ 2 + ι c * z + ι d) := by
      simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat]
      field_simp
      ring
    rw [this, e, mul_zero]

theorem low (p : ℚ[X]) (hd : p.natDegree ≤ 3) : (p.map (algebraMap ℚ L)).Splits := by
  by_cases hp : p = 0
  · simp [hp]
  · exact (splits_iff hp).2 fun z hz => root_mem hp hd hz

theorem rad (n : ℕ) (a : ℚ) (z : (AlgebraicClosure ℚ)) (hn : 0 < n) (h : z ^ n = algebraMap ℚ (AlgebraicClosure ℚ) a) : z ∈ L := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · exact mem_of n 0 (-a) h1 (by simp [h])
  · obtain rfl : n = 1 := by omega
    rw [pow_one] at h
    rw [h]; exact L.algebraMap_mem _

theorem obstruction (p : ℚ[X]) (h : ¬ (p.map (algebraMap ℚ L)).Splits) :
    ∃ q : ℚ[X], Irreducible q ∧ q ∣ p ∧ 4 ≤ q.natDegree ∧ ∀ z ∈ L, aeval z q ≠ 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at h
  rw [splits_iff hp] at h
  push Not at h
  obtain ⟨z, hz, hzL⟩ := h
  have hint : IsIntegral ℚ z := ⟨p * C p.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hp, by
    rw [← aeval_def, map_mul, hz, zero_mul]⟩
  have hirr := minpoly.irreducible hint
  refine ⟨minpoly ℚ z, hirr, minpoly.dvd ℚ z hz, ?_, fun w hw h0 => hzL ?_⟩
  · by_contra hlt
    exact hzL (root_mem hirr.ne_zero (by omega) (minpoly.aeval ℚ z))
  · have hs := normal_L.splits ⟨w, hw⟩
    have e : minpoly ℚ (⟨w, hw⟩ : L) = minpoly ℚ z := by
      refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (minpoly.monic hint)).symm
      apply Subtype.ext
      have : L.val (aeval (⟨w, hw⟩ : L) (minpoly ℚ z)) = aeval w (minpoly ℚ z) :=
        (aeval_algHom_apply L.val _ _).symm
      convert this.trans h0 using 1 <;> rfl
    rw [e] at hs
    exact (splits_iff hirr.ne_zero).1 hs z (minpoly.aeval ℚ z)

theorem gal : IsGalois ℚ L := by
  have := normal_L
  have := normal_L.isAlgebraic
  exact {}

end P48705

theorem OMA.solution : type_of% @OMA.S_mo_48705_c2.main :=
  ⟨P48705.gal, P48705.low, P48705.rad, P48705.obstruction⟩
