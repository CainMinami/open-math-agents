import OMAStatements.S_mo_238793_c2
import Mathlib

namespace MO238793Proof

open OMA.S_mo_238793_c2

theorem k_le {x₁ x₂ : ℤ} {k : ℕ} (h : System x₁ x₂ k) : k ≤ 9 := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hk
  push Not at hk
  have hp : (2 : ℤ) ^ 10 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have : (2 : ℤ) ^ 10 = 1024 := by norm_num
  omega

theorem bounds {x₁ x₂ : ℤ} {k : ℕ} (h : System x₁ x₂ k) :
    k ≤ 9 ∧ 1 ≤ x₁ ∧ x₁ ≤ 453 ∧ -181 ≤ x₂ ∧ x₂ ≤ 12 := by
  have hk := k_le h
  refine ⟨hk, ?_⟩
  obtain ⟨h1, h2, h3⟩ := h
  have c1 : -181 ≤ x₂ ∧ x₂ ≤ 19 := by
    interval_cases k <;> norm_num at h3 <;> omega
  obtain ⟨c1, c2⟩ := c1
  interval_cases k <;> norm_num at h3 <;> omega

theorem positive {x₁ x₂ : ℤ} {k : ℕ} (p1 : 0 < x₁) (p2 : 0 < x₂) :
    System x₁ x₂ k ↔ (x₁, x₂, k) ∈
        [(59, 2, 7), (113, 6, 8), (118, 4, 8), (123, 2, 8), (226, 12, 9),
         (231, 10, 9), (236, 8, 9), (241, 6, 9), (246, 4, 9), (251, 2, 9)] := by
  constructor
  · intro h
    have hk := k_le h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    interval_cases k <;> norm_num at h3 ⊢ <;> omega
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;> norm_num [System]

end MO238793Proof

theorem OMA.solution : type_of% @OMA.S_mo_238793_c2.main :=
  ⟨fun _ _ _ h => MO238793Proof.bounds h, fun _ _ _ p1 p2 => MO238793Proof.positive p1 p2⟩
