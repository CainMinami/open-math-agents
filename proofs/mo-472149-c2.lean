import OMAStatements.S_mo_472149_c2

open Finset OMA.S_mo_472149_c2

namespace SteinerCalculation
variable {n : ℕ}

private theorem count_eq (T : Faces n) : Nat.log 2 (evenCount T) = betti T := by
  classical
  let K := LinearMap.ker (boundary T)
  have h : evenCount T = Fintype.card K := by
    rw [Fintype.card_subtype]
    unfold evenCount
    apply congrArg Finset.card
    apply filter_congr
    intro x _
    rw [show (x ∈ K) ↔ boundary T x = 0 from LinearMap.mem_ker, funext_iff]
    rfl
  rw [h, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Nat.log_pow (by decide)]
  rfl

private theorem delta (A T : Faces n) :
    (∑ U ∈ T.powerset, (-1 : ℚ) ^ U.card * (if A ⊆ T \ U then 1 else 0)) =
      if A = T then 1 else 0 := by
  by_cases h : A ⊆ T
  · have hf : T.powerset.filter (fun U => A ⊆ T \ U) = (T \ A).powerset := by
      ext U
      simp only [mem_filter, mem_powerset, subset_sdiff, h, true_and, disjoint_comm (a := A)]
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, hf]
    have hp := prod_add (fun _ : Finset (Fin n) => (-1 : ℚ)) (fun _ => 1) (T \ A)
    simp only [neg_add_cancel, prod_const, one_pow, mul_one] at hp
    rw [← hp]
    by_cases e : A = T
    · simp [e]
    · have hn : (T \ A).card ≠ 0 := by
        intro hc
        exact e (Subset.antisymm h (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hc)))
      simp [e, zero_pow hn]
  · have hn : A ≠ T := by rintro rfl; exact h (Subset.refl _)
    simp [subset_sdiff, h, hn]

private def total (S : Faces n) (f : Faces n → ℚ) : ℚ :=
  ∑ π : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
    f (relabel S π ∪ relabel S ρ ∪ relabel S σ)

private theorem exchange {ι : Type} (s : Finset ι) (S : Faces n)
    (f : ι → Faces n → ℚ) :
    (∑ i ∈ s, total S (f i)) = total S (fun A => ∑ i ∈ s, f i A) := by
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intro π _
  rw [sum_comm]
  apply sum_congr rfl
  intro ρ _
  rw [sum_comm]

private theorem scale (S : Faces n) (c : ℚ) (f : Faces n → ℚ) :
    c * total S f = total S (fun A => c * f A) := by
  simp only [total, mul_sum]

private theorem cube (S B : Faces n) :
    hits S B ^ 3 = total S (fun A => if A ⊆ B then 1 else 0) := by
  unfold hits total
  rw [pow_succ, pow_two]
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro ρ _
  apply sum_congr rfl
  intro σ _
  simp only [union_subset_iff]
  split_ifs <;> first | norm_num; done | grind

private theorem valid {S : Faces n} (h : IsSTS S) (π : Equiv.Perm (Fin n)) :
    relabel S π ⊆ (univ.powersetCard 3 : Faces n) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
  simp [mem_powersetCard, h.1 u hu]

theorem formula (S : Faces n) (h : IsSTS S) :
    (∑ T ∈ (univ.powersetCard 3 : Faces n).powerset,
      (Nat.log 2 (evenCount T) : ℚ) *
        ∑ U ∈ T.powerset, (-1 : ℚ) ^ U.card * hits S (T \ U) ^ 3) =
      total S (fun A => betti A) := by
  simp only [count_eq, cube, scale, exchange, delta]
  unfold total
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro ρ _
  apply sum_congr rfl
  intro σ _
  have hm := mem_powerset.mpr (union_subset (union_subset (valid h π) (valid h ρ)) (valid h σ))
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, if_pos hm]

end SteinerCalculation

theorem OMA.solution : type_of% @OMA.S_mo_472149_c2.main := by
  intro n _ S h
  rw [SteinerCalculation.formula S h]
  rfl
