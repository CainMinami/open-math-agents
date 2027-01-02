import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R3.H1
-- Credit: @Zauberio

/-!
# Projection Reduction: `3` Hard-Core Bits → `2` Hard-Core Bits of an OWP (`R1.H2.R1.H2.R2.H1.R3.H1.R3`)

Reduces existence of a one-way permutation with `2` simultaneous hard-core bits
(`R1.H2.R1.H2.R2.H1.R3.H1`) to existence of a one-way permutation with `3` simultaneous hard-core
bits `(h₁, h₂, h₃)` (`H1`): dropping the third hard-core bit via `D'(w) := D (w.take (w.length - 1))`
is 2-to-1 uniform over `b₃ ∈ Bool`, preserving the exact `< 1 / 2` distinguishing advantage.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3_H1_R3

open ComplexityTheory Finset

/-- Existence of a one-way permutation `f` with `3` simultaneous hard-core bits `(h₁, h₂, h₃)`
fooling all polytime distinguishers with advantage `< 1 / 2`. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (h₁ h₂ h₃ : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime h₁ ∧ IsPolyTime h₂ ∧ IsPolyTime h₃ ∧
    (∀ x : List Bool, (f x).length = x.length) ∧
    (∀ x y : List Bool, x.length = y.length → f x = f y → x = y) ∧
    ∀ D : List Bool → Bool, IsPolyTime D → ∀ m : ℕ, ∃ n ≥ m,
      2 * 8 * (univ.filter fun s : Fin n → Bool =>
        D (f (List.ofFn s) ++ [h₁ (List.ofFn s), h₂ (List.ofFn s), h₃ (List.ofFn s)]) = true).card <
      2 * (univ.filter fun p : (Fin n → Bool) × (Bool × Bool × Bool) =>
        D (f (List.ofFn p.1) ++ [p.2.1, p.2.2.1, p.2.2.2]) = true).card + 2 ^ (n + 3)

/-- Polynomial-time closure of dropping the trailing bit (`take (length - 1)`) before evaluating `D`. -/
def H2 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun w : List Bool => D (w.take (w.length - 1)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3.H1 := by
  rintro ⟨f, h₁, h₂, h₃, hf, hh₁, hh₂, _, hlen, hinj, hsec⟩ hDrop
  refine ⟨f, h₁, h₂, hf, hh₁, hh₂, hlen, hinj, fun D hD m => ?_⟩
  obtain ⟨n, hn, hlt⟩ := hsec (fun w => D (w.take (w.length - 1))) (hDrop D hD) m
  refine ⟨n, hn, ?_⟩
  have htk : ∀ (u : List Bool) (a b c : Bool),
      (u ++ [a, b, c]).take ((u ++ [a, b, c]).length - 1) = u ++ [a, b] := by
    intro u a b c
    have h1 : u ++ [a, b, c] = (u ++ [a, b]) ++ [c] := by simp [List.append_assoc]
    rw [h1, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    exact List.take_left
  have hL :
      (univ.filter fun s : Fin n → Bool =>
        D ((f (List.ofFn s) ++ [h₁ (List.ofFn s), h₂ (List.ofFn s), h₃ (List.ofFn s)]).take
          ((f (List.ofFn s) ++ [h₁ (List.ofFn s), h₂ (List.ofFn s), h₃ (List.ofFn s)]).length - 1)) = true).card =
      (univ.filter fun s : Fin n → Bool =>
        D (f (List.ofFn s) ++ [h₁ (List.ofFn s), h₂ (List.ofFn s)]) = true).card := by
    congr 1; ext s; simp only [mem_filter, mem_univ, true_and, htk]
  have hR :
      (univ.filter fun p : (Fin n → Bool) × (Bool × Bool × Bool) =>
        D ((f (List.ofFn p.1) ++ [p.2.1, p.2.2.1, p.2.2.2]).take
          ((f (List.ofFn p.1) ++ [p.2.1, p.2.2.1, p.2.2.2]).length - 1)) = true).card =
      2 * (univ.filter fun p : (Fin n → Bool) × (Bool × Bool) =>
        D (f (List.ofFn p.1) ++ [p.2.1, p.2.2]) = true).card := by
    have h1 :
        (univ.filter fun p : (Fin n → Bool) × (Bool × Bool × Bool) =>
          D ((f (List.ofFn p.1) ++ [p.2.1, p.2.2.1, p.2.2.2]).take
            ((f (List.ofFn p.1) ++ [p.2.1, p.2.2.1, p.2.2.2]).length - 1)) = true).card =
        (univ.filter fun p : ((Fin n → Bool) × (Bool × Bool)) × Bool =>
          D (f (List.ofFn p.1.1) ++ [p.1.2.1, p.1.2.2]) = true).card := by
      refine Finset.card_bij (fun p _ => ((p.1, (p.2.1, p.2.2.1)), p.2.2.2)) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and, htk] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h
        rcases p₁ with ⟨s₁, a₁, b₁, c₁⟩; rcases p₂ with ⟨s₂, a₂, b₂, c₂⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h; rfl
      · intro q hq
        simp only [mem_filter, mem_univ, true_and] at hq
        refine ⟨(q.1.1, q.1.2.1, q.1.2.2, q.2), ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and, htk]; exact hq
    rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
    simp only [Fintype.sum_bool, ← Finset.card_filter, two_mul]
  rw [hL, hR, pow_succ] at hlt
  omega

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R3_H1_R3
