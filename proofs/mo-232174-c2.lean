import OMAStatements.S_mo_232174_c2
import Mathlib

namespace X6_232174

open OMA.S_mo_232174_c2

theorem layer_mod (k : ℤ) : layer k = layer (k % 3) := by
  unfold layer
  apply Finset.filter_congr
  intro v _
  omega

theorem not_two (x y : ℤ) (h : Odd x ∨ Odd y) : ¬ ∃ χ : ℤ × ℤ, 2 • χ = (x, y) := by
  rintro ⟨⟨a, b⟩, hχ⟩
  have h1 := congrArg Prod.fst hχ
  have h2 := congrArg Prod.snd hχ
  simp only [Prod.smul_mk, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h1 h2
  rcases h with ⟨m, hm⟩ | ⟨m, hm⟩ <;> omega

end X6_232174

open X6_232174 OMA.S_mo_232174_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_232174_c2.main := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_,
    ⟨by decide, by decide, by decide, by decide, by decide⟩, not_two 1 0 (Or.inl (by decide)), not_two 2 (-3) (Or.inr (by decide))⟩
  · intro k
    rw [layer_mod]
    have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
