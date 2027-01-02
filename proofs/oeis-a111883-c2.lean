import OMAStatements.S_oeis_a111883_c2

namespace OMA.S_oeis_a111883_c2

open Finset

private lemma card_inv_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) :
    (univ.filter (fun σ : Equiv.Perm α => σ * σ = 1)).card =
      (univ.filter (fun τ : Equiv.Perm β => τ * τ = 1)).card := by
  refine Finset.card_bij (fun σ _ => e.permCongr σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    ext y
    have h1 := Equiv.Perm.congr_fun hσ (e.symm y)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.permCongr_apply] at h1 ⊢
    simp [h1]
  · intro σ1 _ σ2 _ heq
    exact e.permCongr.injective heq
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    refine ⟨e.permCongr.symm τ, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.permCongr.apply_symm_apply τ⟩
    ext y
    have h1 := Equiv.Perm.congr_fun hτ (e y)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.permCongr_symm,
      Equiv.permCongr_apply] at h1 ⊢
    simp [h1]

private lemma card_inv_fix {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    (univ.filter (fun σ : Equiv.Perm α => σ * σ = 1 ∧ σ x = x)).card =
      (univ.filter (fun τ : Equiv.Perm {y : α // y ≠ x} => τ * τ = 1)).card := by
  refine Finset.card_bij
    (fun σ hσ =>
      have hfix : σ x = x := (mem_filter.mp hσ).2.2
      Equiv.Perm.subtypePerm σ (fun y => by
        constructor
        · intro hy h; exact hy (by rw [h, hfix])
        · intro hy h; exact hy (σ.injective (h.trans hfix.symm)))) ?_ ?_ ?_
  · intro σ hσ
    have hsq : σ * σ = 1 := (mem_filter.mp hσ).2.1
    simp only [mem_filter, mem_univ, true_and]
    ext ⟨y, hy⟩
    have := Equiv.Perm.congr_fun hsq y
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.subtypePerm_apply, Equiv.Perm.one_apply] at this ⊢
    exact this
  · intro σ1 h1 σ2 h2 heq
    have hf1 : σ1 x = x := (mem_filter.mp h1).2.2
    have hf2 : σ2 x = x := (mem_filter.mp h2).2.2
    ext y
    by_cases hy : y = x
    · rw [hy, hf1, hf2]
    · have := congrArg (fun τ : Equiv.Perm {z : α // z ≠ x} => (τ ⟨y, hy⟩).1) heq
      simpa using this
  · intro τ hτ
    have hsq : τ * τ = 1 := (mem_filter.mp hτ).2
    refine ⟨Equiv.Perm.ofSubtype τ, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · ext y
      by_cases hy : y = x
      · simp [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem, hy]
      · have h1 := Equiv.Perm.congr_fun hsq ⟨y, hy⟩
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h1 ⊢
        rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun z => z ≠ x) _ hy,
            Equiv.Perm.ofSubtype_apply_of_mem (p := fun z => z ≠ x) _ (τ ⟨y, hy⟩).2]
        exact congrArg Subtype.val h1
    · exact Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun z => z ≠ x) τ (by simp)
    · ext ⟨y, hy⟩
      simp [Equiv.Perm.ofSubtype_apply_of_mem (p := fun z => z ≠ x) _ hy]

private lemma card_inv_swap {α : Type*} [Fintype α] [DecidableEq α] (x y : α) (hxy : x ≠ y) :
    (univ.filter (fun σ : Equiv.Perm α => σ * σ = 1 ∧ σ x = y)).card =
      (univ.filter (fun τ : Equiv.Perm {z : α // z ≠ x ∧ z ≠ y} => τ * τ = 1)).card := by
  have h1 : (univ.filter (fun σ : Equiv.Perm α => σ * σ = 1 ∧ σ x = y)).card =
      (univ.filter (fun ρ : Equiv.Perm α => ρ * ρ = 1 ∧ ρ x = x ∧ ρ y = y)).card := by
    refine Finset.card_bij (fun σ _ => Equiv.swap x y * σ) ?_ ?_ ?_
    · intro σ hσ
      have ⟨hsq, hσx⟩ := (mem_filter.mp hσ).2
      have hσy : σ y = x := by
        have := Equiv.Perm.congr_fun hsq x
        simpa [Equiv.Perm.mul_apply, hσx] using this
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, by simp [Equiv.Perm.mul_apply, hσx], by simp [Equiv.Perm.mul_apply, hσy]⟩
      ext z
      by_cases hzx : z = x
      · simp [hzx, Equiv.Perm.mul_apply, hσx]
      · by_cases hzy : z = y
        · simp [hzy, Equiv.Perm.mul_apply, hσy]
        · have hσzx : σ z ≠ x := fun h => hzy (σ.injective (h.trans hσy.symm))
          have hσzy : σ z ≠ y := fun h => hzx (σ.injective (h.trans hσx.symm))
          have hzz : σ (σ z) = z := by
            have := Equiv.Perm.congr_fun hsq z; simpa [Equiv.Perm.mul_apply] using this
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hσzx hσzy,
            Equiv.swap_apply_of_ne_of_ne hzx hzy, hzz]
    · intro σ1 _ σ2 _ heq
      exact mul_left_cancel heq
    · intro ρ hρ
      have ⟨hsq, hρx, hρy⟩ := (mem_filter.mp hρ).2
      refine ⟨Equiv.swap x y * ρ, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by simp [← mul_assoc]⟩
      · ext z
        by_cases hzx : z = x
        · simp [hzx, Equiv.Perm.mul_apply, hρx, hρy]
        · by_cases hzy : z = y
          · simp [hzy, Equiv.Perm.mul_apply, hρx, hρy]
          · have hρzx : ρ z ≠ x := fun h => hzx (ρ.injective (h.trans hρx.symm))
            have hρzy : ρ z ≠ y := fun h => hzy (ρ.injective (h.trans hρy.symm))
            have hzz : ρ (ρ z) = z := by
              have := Equiv.Perm.congr_fun hsq z; simpa [Equiv.Perm.mul_apply] using this
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hρzx hρzy,
              Equiv.swap_apply_of_ne_of_ne hzx hzy, hzz]
      · simp [Equiv.Perm.mul_apply, hρx]
  rw [h1]
  refine Finset.card_bij
    (fun ρ hρ =>
      have hρx : ρ x = x := (mem_filter.mp hρ).2.2.1
      have hρy : ρ y = y := (mem_filter.mp hρ).2.2.2
      Equiv.Perm.subtypePerm ρ (fun z => by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (by rw [h, hρx]), fun h => h2 (by rw [h, hρy])⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h1 (ρ.injective (h.trans hρx.symm)),
                 fun h => h2 (ρ.injective (h.trans hρy.symm))⟩)) ?_ ?_ ?_
  · intro ρ hρ
    have hsq := (mem_filter.mp hρ).2.1
    simp only [mem_filter, mem_univ, true_and]
    ext ⟨z, hz⟩
    have := Equiv.Perm.congr_fun hsq z
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.subtypePerm_apply, Equiv.Perm.one_apply] at this ⊢
    exact this
  · intro ρ1 h1 ρ2 h2 heq
    have ⟨_, h1x, h1y⟩ := (mem_filter.mp h1).2
    have ⟨_, h2x, h2y⟩ := (mem_filter.mp h2).2
    ext z
    by_cases hzx : z = x
    · rw [hzx, h1x, h2x]
    · by_cases hzy : z = y
      · rw [hzy, h1y, h2y]
      · have := congrArg (fun τ : Equiv.Perm {w : α // w ≠ x ∧ w ≠ y} => (τ ⟨z, hzx, hzy⟩).1) heq
        simpa using this
  · intro τ hτ
    have hsq := (mem_filter.mp hτ).2
    refine ⟨Equiv.Perm.ofSubtype τ, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · ext z
      by_cases hz : z ≠ x ∧ z ≠ y
      · have h1 := Equiv.Perm.congr_fun hsq ⟨z, hz⟩
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h1 ⊢
        rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun w => w ≠ x ∧ w ≠ y) _ hz,
            Equiv.Perm.ofSubtype_apply_of_mem (p := fun w => w ≠ x ∧ w ≠ y) _ (τ ⟨z, hz⟩).2]
        exact congrArg Subtype.val h1
      · simp [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun w => w ≠ x ∧ w ≠ y) _ hz]
    · exact Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun w => w ≠ x ∧ w ≠ y) τ (by simp)
    · exact Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun w => w ≠ x ∧ w ≠ y) τ (by simp)
    · ext ⟨z, hz⟩
      simp [Equiv.Perm.ofSubtype_apply_of_mem (p := fun w => w ≠ x ∧ w ≠ y) _ hz]

private lemma involutions_rec (n : ℕ) :
    involutions (n + 2) = involutions (n + 1) + (n + 1) * involutions n := by
  unfold involutions
  let last : Fin (n + 2) := Fin.last (n + 1)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin (n + 2)) => σ last)
    (s := univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) => σ * σ = 1))
    (t := univ) (fun _ _ => mem_univ _)
  rw [hpart, ← Finset.add_sum_erase _ _ (mem_univ last)]
  congr 1
  · have hfilt : ((univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) => σ * σ = 1)).filter
        (fun σ => σ last = last)) =
        univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) => σ * σ = 1 ∧ σ last = last) := by
      ext σ; simp [and_assoc]
    rw [hfilt, card_inv_fix last]
    have hcard : Fintype.card {y : Fin (n + 2) // y ≠ last} = n + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
    exact card_inv_equiv (Fintype.equivFinOfCardEq hcard)
  · have hfib : ∀ y ∈ univ.erase last,
        ((univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) => σ * σ = 1)).filter
          (fun σ => σ last = y)).card =
        (univ.filter (fun τ : Equiv.Perm (Fin n) => τ * τ = 1)).card := by
      intro y hy
      have hne : last ≠ y := (mem_erase.mp hy).1.symm
      have hfilt : ((univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) => σ * σ = 1)).filter
          (fun σ => σ last = y)) =
          univ.filter (fun σ : Equiv.Perm (Fin (n + 2)) => σ * σ = 1 ∧ σ last = y) := by
        ext σ; simp [and_assoc]
      rw [hfilt, card_inv_swap last y hne]
      have hcard : Fintype.card {z : Fin (n + 2) // z ≠ last ∧ z ≠ y} = n := by
        have hset : (univ.filter (fun z : Fin (n + 2) => z ≠ last ∧ z ≠ y)) =
            (univ.erase last).erase y := by
          ext z; simp [and_comm]
        rw [Fintype.card_subtype, hset, card_erase_of_mem hy, card_erase_of_mem (mem_univ last),
          card_univ, Fintype.card_fin]; omega
      exact card_inv_equiv (Fintype.equivFinOfCardEq hcard)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      card_erase_of_mem (mem_univ last), card_univ, Fintype.card_fin]
    rfl

private lemma proof_main : ∀ n : ℕ, 3 ≤ n →
    a n - (n : ℤ) * a (n - 1) - (n : ℤ) * ((n : ℤ) - 1) * a (n - 2) +
      ((n : ℤ) - 1) * ((n : ℤ) - 2) ^ 2 * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega, a]
  have h1 : (involutions (m + 2) : ℤ) =
      (involutions (m + 1) : ℤ) + ((m : ℤ) + 1) * (involutions m : ℤ) := by
    exact_mod_cast involutions_rec m
  have h2 : (involutions (m + 3) : ℤ) =
      (involutions (m + 2) : ℤ) + ((m : ℤ) + 2) * (involutions (m + 1) : ℤ) := by
    exact_mod_cast involutions_rec (m + 1)
  rw [h2, h1]
  push_cast
  ring

end OMA.S_oeis_a111883_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a111883_c2.main :=
  OMA.S_oeis_a111883_c2.proof_main
