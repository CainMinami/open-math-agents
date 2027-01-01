import OMAStatements.S_mo_201827_c2

namespace OMA.S_mo_201827_c2

variable {n : ℕ}

private theorem side (A C : Finset (Fin n → ℝ)) (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (t : ℝ)
    (hc : ∀ x ∈ C, f x = t) (ha : ∀ x ∈ A, x ∉ C → f x < t) :
    convexHull ℝ (A : Set (Fin n → ℝ)) ⊆
      {x | f x ≤ t ∧ (f x = t → x ∈ convexHull ℝ (C : Set (Fin n → ℝ)))} := by
  apply convexHull_min
  · intro x hx
    by_cases h : x ∈ C
    · exact ⟨(hc x h).le, fun _ => subset_convexHull ℝ (C : Set (Fin n → ℝ)) h⟩
    · exact ⟨(ha x hx h).le, fun e => ((ha x hx h).ne e).elim⟩
  · rintro x ⟨hx, px⟩ y ⟨hy, py⟩ a b ha hb hab
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left hx ha
    have h₂ := mul_le_mul_of_nonneg_left hy hb
    have ht := congrArg (fun r : ℝ => r * t) hab
    constructor
    · linarith
    intro he
    rcases ha.eq_or_lt with rfl | ha'
    · simp at hab
      subst b
      simp at he ⊢
      exact py he
    rcases hb.eq_or_lt with rfl | hb'
    · simp at hab
      subst a
      simp at he ⊢
      exact px he
    apply convex_convexHull ℝ (C : Set (Fin n → ℝ)) (px _) (py _) ha hb hab
    · exact hx.eq_of_not_lt fun h => by linarith [mul_lt_mul_of_pos_left h ha']
    · exact hy.eq_of_not_lt fun h => by linarith [mul_lt_mul_of_pos_left h hb']

private theorem bound (A : Finset (Fin n → ℝ)) :
    ((convexHull ℝ (A : Set (Fin n → ℝ))).extremePoints ℝ).encard ≤ A.card := by
  simpa using Set.encard_mono
    (extremePoints_convexHull_subset (𝕜 := ℝ) (A := (A : Set (Fin n → ℝ))))

end OMA.S_mo_201827_c2

open OMA.S_mo_201827_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_201827_c2.main := by
  intro n A B C f t ca cb hc ha hb P Q
  have eq : P ∩ Q = convexHull ℝ (C : Set (Fin n → ℝ)) := by
    refine Set.Subset.antisymm ?_ (Set.subset_inter
      (convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr ca))
      (convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr cb)))
    rintro x ⟨hp, hq⟩
    obtain ⟨hx, px⟩ := side A C f t hc ha hp
    have hy := (side B C (-f) (-t)
      (fun y h => by simp [hc y h])
      (fun y h k => by simpa using hb y h k) hq).1
    exact px (le_antisymm hx (by simpa using hy))
  exact ⟨eq, bound A, bound B, by rw [eq]; exact bound C⟩
