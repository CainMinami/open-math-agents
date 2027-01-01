import OMAStatements.S_oeis_a062282_c2

open Finset OMA.S_oeis_a062282_c2

private theorem fiberCard {n : ℕ} (s : Finset (Fin n)) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => fixedSet σ = s).card =
      numDerangements (n - s.card) := by
  classical
  let e : derangements {i : Fin n // i ∉ s} ≃
      {σ : Equiv.Perm (Fin n) // fixedSet σ = s} :=
    (derangements.subtypeEquiv (fun i : Fin n => i ∉ s)).trans
      (Equiv.subtypeEquivRight fun σ => by
        simp only [not_not, Finset.ext_iff, fixedSet, mem_filter, mem_univ, true_and,
          Function.mem_fixedPoints_iff]
        exact forall_congr' fun i => iff_comm)
  rw [← Fintype.card_subtype, ← Fintype.card_congr e,
    card_derangements_eq_numDerangements, Fintype.card_subtype_compl]
  simp

private theorem rencontres (n k : ℕ) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => (fixedSet σ).card = k).card = T n k := by
  let A := univ.filter fun σ : Equiv.Perm (Fin n) => (fixedSet σ).card = k
  have h : ∀ σ ∈ A, fixedSet σ ∈ powersetCard k (univ : Finset (Fin n)) :=
    fun σ hσ => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hσ).2⟩
  have H := sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at H
  change A.card = _
  rw [← H]
  calc
    _ = ∑ _s ∈ powersetCard k (univ : Finset (Fin n)), numDerangements (n-k) := by
      apply sum_congr rfl
      intro s hs
      have hk := (mem_powersetCard.mp hs).2
      have he : (A.filter fun σ => fixedSet σ = s) =
          (univ.filter fun σ : Equiv.Perm (Fin n) => fixedSet σ = s) := by
        ext σ
        simp only [A, mem_filter, mem_univ, true_and]
        exact and_iff_right_of_imp fun hσ => by rw [hσ, hk]
      rw [he, fiberCard, hk]
    _ = _ := by simp [T, card_powersetCard]

theorem OMA.solution : type_of% @OMA.S_oeis_a062282_c2.main := by
  intro n
  have h : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))), (fixedSet σ).card ∈ range (n+1) := by
    intro σ _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ (fixedSet σ)))
  have H := sum_fiberwise_of_maps_to' h chiEven
  simp only [sum_const, smul_eq_mul, rencontres] at H
  rw [H]
  unfold a
  rw [card_filter]
  apply sum_congr rfl
  intro σ _
  simp only [Nat.even_iff]
  unfold chiEven
  split <;> omega
