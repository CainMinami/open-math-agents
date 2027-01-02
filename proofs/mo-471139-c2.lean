import OMAStatements.S_mo_471139_c2
import Mathlib

namespace ExcBase
open OMA.S_mo_471139_c2

private lemma size_eq (k : ℕ) : Nat.size (2 ^ k - 1) = k := by
  apply le_antisymm
  · rw [Nat.size_le]; have := Nat.one_le_two_pow (n := k); omega
  · rcases k with _ | k
    · simp
    · rw [Nat.succ_le_iff, Nat.lt_size]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have := Nat.one_le_two_pow (n := k); omega

/-- The excedance condition, pointwise. -/
private lemma cond_iff (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) :
    (Finset.univ.filter fun z : Fin (k + 1) => z < σ z).image (fun z => z.val + 1) =
      ((Finset.Ico 1 (k + 1)).filter fun i => (2 ^ k - 1).testBit (i - 1)).image (fun i => k + 1 - i)
    ↔ ∀ z : Fin (k + 1), z < σ z ↔ z.val < k := by
  rw [Finset.ext_iff]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
    Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · intro h z
    have := h (z.val + 1)
    constructor
    · intro hz
      obtain ⟨i, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := this.1 ⟨z, hz, rfl⟩
      omega
    · intro hz
      obtain ⟨w, hw, hw'⟩ := this.2 ⟨k - z.val, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      have : w = z := Fin.ext (by omega)
      exact this ▸ hw
  · intro h j
    constructor
    · rintro ⟨z, hz, rfl⟩
      have := (h z).1 hz
      exact ⟨k - z.val, ⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · rintro ⟨i, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨⟨k - i, by omega⟩, (h _).2 (by simp; omega), by simp; omega⟩

private def g (k : ℕ) (z : Fin (k + 1)) : ℕ := if z.val + 1 = k + 1 then 0 else z.val + 1

private lemma sum_g (k : ℕ) : ∑ z : Fin (k + 1), g k z = ∑ z : Fin (k + 1), z.val := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun z : Fin (k + 1) => z.val)]
  have h1 : ∀ i : Fin k, g k i.castSucc = i.val + 1 := fun i => by
    unfold g; rw [if_neg (by simp; omega)]; simp
  have h2 : g k (Fin.last k) = 0 := by simp [g]
  simp only [h1, h2, Fin.val_zero, Fin.val_succ, add_zero, zero_add]

private lemma pointwise_iff (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) :
    (∀ z : Fin (k + 1), z < σ z ↔ z.val < k) ↔ ∀ z, (σ z).val = g k z := by
  constructor
  · intro h
    have hle : ∀ z ∈ (Finset.univ : Finset (Fin (k + 1))), g k z ≤ (σ z).val := by
      intro z _
      unfold g
      split_ifs with hz
      · exact Nat.zero_le _
      · have := (h z).2 (by omega)
        exact this
    have hs : ∑ z : Fin (k + 1), g k z = ∑ z : Fin (k + 1), (σ z).val := by
      rw [sum_g]; exact (Equiv.sum_comp σ (fun z => z.val)).symm
    intro z
    exact ((Finset.sum_eq_sum_iff_of_le hle).1 hs z (Finset.mem_univ _)).symm
  · intro h z
    rw [Fin.lt_def, h z]
    unfold g
    split_ifs <;> omega

end ExcBase

open ExcBase OMA.S_mo_471139_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_471139_c2.main := by
  intro k
  have hs := size_eq k
  have key : ∀ σ : Equiv.Perm (Fin (Nat.size (2 ^ k - 1) + 1)), σ ∈ excPerms (2 ^ k - 1) ↔
      ∀ z, (σ z).val = if z.val + 1 = Nat.size (2 ^ k - 1) + 1 then 0 else z.val + 1 := by
    unfold excPerms
    rw [hs]
    intro σ
    rw [Finset.mem_filter, cond_iff, pointwise_iff]
    simp [g]
  refine ⟨?_, key⟩
  unfold a
  rw [Finset.card_eq_one]
  refine ⟨(finRotate _), Finset.eq_singleton_iff_unique_mem.2 ⟨(key _).2 fun z => ?_, fun σ hσ => ?_⟩⟩
  · rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega
  · rw [key] at hσ
    ext z
    rw [hσ z, coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega
