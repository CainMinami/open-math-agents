import OMAReductions.R_oeis_a218830_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a218830_R1_H1_R1.H2 := by
  intro m hm
  let S := Icc 1 ((m-1)/2)
  let G := S.filter fun q => q.Prime ∧ (m-2*q).Prime
  let D := (Icc 1 m).filter fun x => IsPrimePow x ∧ ¬ x.Prime
  let E := S.filter fun q => m-2*q ∈ D
  let W := S.filter fun q => IsPrimePow q ∧ IsPrimePow (m-2*q)
  let V := fun q => vonMangoldt q * vonMangoldt (m-2*q)
  have he : E.card ≤ D.card := by
    apply card_le_card_of_injOn (fun q => m-2*q)
    · exact fun _ h => (mem_filter.mp h).2
    · intro p hp q hq he
      have := (mem_Icc.mp (mem_filter.mp hp).1).2
      have := (mem_Icc.mp (mem_filter.mp hq).1).2
      change m-2*p = m-2*q at he
      omega
  have hs : W ⊆ G ∪ D ∪ E := by
    intro q h
    obtain ⟨hq, h₁, h₂⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hq
    by_cases hp : q.Prime
    · by_cases hp' : (m-2*q).Prime
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hq,hp,hp'⟩))))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hq,mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, by omega⟩,h₂,hp'⟩⟩))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hl,by omega⟩,h₁,hp⟩))))
  have hw : W.card ≤ G.card + 2 * D.card := by
    have h := (card_le_card hs).trans (card_union_le _ _)
    have h' := card_union_le G D
    omega
  have bound (t : ℕ) (ht : 1 ≤ t) (hu : t ≤ m) : vonMangoldt t ≤ Real.log m :=
    vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hu))
  change (∑ q ∈ S, V q) ≤ ((G.card + 2 * D.card : ℕ) : ℝ) * Real.log m ^ 2
  calc
    _ = ∑ q ∈ W, V q := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq h
      by_cases h₁ : IsPrimePow q
      · have h₂ : ¬ IsPrimePow (m-2*q) := fun h₂ => h (mem_filter.mpr ⟨hq,h₁,h₂⟩)
        exact mul_eq_zero_of_right _ (vonMangoldt_eq_zero_iff.mpr h₂)
      · exact mul_eq_zero_of_left (vonMangoldt_eq_zero_iff.mpr h₁) _
    _ ≤ ∑ _q ∈ W, Real.log m ^ 2 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hq).1
      rw [sq]
      exact mul_le_mul (bound q hl (by omega)) (bound (m-2*q) (by omega) (by omega))
        vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (sq_nonneg _)
