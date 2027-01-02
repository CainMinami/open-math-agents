import OMAStatements.S_arxiv_2011_07582_c2
import Mathlib

namespace C2Proof_2011_07582

theorem refl (p : ℕ) [hp : Fact p.Prime] : ∀ j : ℕ, j ≤ p - 1 →
    ((j.factorial : ℕ) : ZMod p) * (((p - 1 - j).factorial : ℕ) : ZMod p) = (-1) ^ (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, zero_add, pow_one]
    exact ZMod.wilsons_lemma (p := p)
  | succ k ih =>
    intro hk
    have h1 : p - 1 - k = (p - 1 - (k + 1)) + 1 := by omega
    have ih' := ih (by omega)
    rw [h1, Nat.factorial_succ, Nat.cast_mul] at ih'
    have hm : p - 1 - (k + 1) + 1 + (k + 1) = p := by
      have := hp.out.two_le; omega
    generalize p - 1 - (k + 1) = m at hm ih' ⊢
    have hcast : ((m + 1 : ℕ) : ZMod p) = -((k : ZMod p) + 1) := by
      have : ((m + 1 + (k + 1) : ℕ) : ZMod p) = 0 := by rw [hm, ZMod.natCast_self]
      push_cast at this ⊢
      linear_combination this
    rw [hcast] at ih'
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast at ih' ⊢
    rw [pow_succ]
    linear_combination (-1 : ZMod p) * ih'

end C2Proof_2011_07582

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_07582_c2.main := by
  intro p hp h5
  have := Fact.mk hp
  refine ⟨C2Proof_2011_07582.refl p, ?_⟩
  have hp2 : ((1 : ℕ).factorial : ZMod p) = (((p - 2).factorial : ℕ) : ZMod p) := by
    have h := C2Proof_2011_07582.refl p 1 (by omega)
    have : p - 1 - 1 = p - 2 := by omega
    rw [this] at h
    simp only [Nat.factorial_one, Nat.cast_one, one_mul] at h ⊢
    rw [h]; norm_num
  classical
  let f : ℕ → ZMod p := fun j => ((j.factorial : ℕ) : ZMod p)
  let S := (Finset.Icc 1 (p - 1)).image f
  have hS : S = ((Finset.Icc 1 (p - 1)).erase (p - 2)).image f := by
    apply le_antisymm
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      by_cases hj2 : j = p - 2
      · refine Finset.mem_image.2 ⟨1, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        · simp only [f]; rw [hj2]; exact hp2
      · exact Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj2, hj⟩, rfl⟩
    · exact Finset.image_subset_image (Finset.erase_subset _ _)
  have hcardS : S.card ≤ p - 2 := by
    rw [hS]
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_erase_of_mem (by simp only [Finset.mem_Icc]; omega), Nat.card_Icc]
    omega
  have hcardU : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  obtain ⟨r, hr, hrS⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ.erase (0 : ZMod p)) (s := S) (by omega)
  refine ⟨r, (Finset.mem_erase.1 hr).1, fun j hj1 hj2 hjr => hrS ?_⟩
  exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, hj2⟩, hjr⟩
