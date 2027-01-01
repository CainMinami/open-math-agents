import OMAStatements.S_mo_77022_c2
import Mathlib

namespace W10_mo77022

theorem fam (p : ℕ) (hp : 2 ≤ p) (x y : ℤ) :
    x ^ p + y ^ 2 = (x + y) ^ 2 ↔ x = 0 ∨ 2 * y = x ^ (p - 1) - x := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have key : x ^ (k + 1) + y ^ 2 - (x + y) ^ 2 = x * (x ^ k - x - 2 * y) := by ring
  constructor
  · intro h
    have h0 : x * (x ^ k - x - 2 * y) = 0 := by rw [← key, h]; ring
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · subst h
      have : (0 : ℤ) ^ (k + 1) = 0 := by simp
      rw [this]; ring
    · have h0 : x * (x ^ k - x - 2 * y) = 0 := by
        have : x ^ k - x - 2 * y = 0 := by linarith
        rw [this, mul_zero]
      linarith [key]

theorem even_sub (k : ℕ) (hk : 1 ≤ k) (x : ℤ) : Even (x ^ k - x) := by
  rw [Int.even_sub]
  rw [Int.even_pow]
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, by omega⟩

end W10_mo77022

theorem OMA.solution : type_of% @OMA.S_mo_77022_c2.main := by
  refine ⟨W10_mo77022.fam, ?_, ?_⟩
  · intro p hp x hx
    obtain ⟨m, hm⟩ := W10_mo77022.even_sub (p - 1) (by omega) x
    refine ⟨m, ?_, ?_⟩
    · show x ^ p + m ^ 2 = (x + m) ^ 2
      rw [W10_mo77022.fam p hp]
      right; linarith
    · intro y hy
      rw [W10_mo77022.fam p hp] at hy
      rcases hy with h | h
      · exact absurd h hx
      · linarith
  · intro q hq x y
    have h := W10_mo77022.fam q hq y x
    rw [show y ^ q + x ^ 2 = x ^ 2 + y ^ q by ring, show (y + x) = x + y by ring] at h
    exact h
