import OMAReductions.R_oeis_a016742_R2_H1_R1_H1_R1

/-!
Use a binary packing inside a Hamming ball. Only an upper bound on
the weight and a lower bound on pairwise distance are needed. At the
requested size, the variance of the column sums forces equality in
both constraints and also forces column regularity.
-/

namespace OMA.R_oeis_a016742_R2_H1_R1_H1_R1_H1_R1

open Finset Matrix OMA.S_oeis_a016742
open scoped symmDiff

def H1 : Prop :=
  ∀ n : ℕ, ∀ A B : Finset (Fin n),
    (∑ j : Fin n, (if j ∈ A then (-1 : ℤ) else 1) *
      (if j ∈ B then (-1 : ℤ) else 1)) = (n : ℤ) - 2 * (↑(A ∆ B).card : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, ∀ s : ℤ, 0 < s → s^2 = n → ∀ H : Matrix (Fin n) (Fin n) ℤ,
    (∀ i j, H i j = 1 ∨ H i j = -1) →
    (∀ i, s ≤ ∑ j, H i j) →
    (∀ i k, i ≠ k → ∑ j, H i j * H k j ≤ 0) →
    IsRegularHadamard H

def H3 : Prop :=
  ∀ o : ℕ, o ≤ 150 → Odd o →
    ∃ A : Fin ((2*o)^2) → Finset (Fin ((2*o)^2)),
      (∀ i, (A i).card + o ≤ 2*o^2) ∧
      ∀ i k, i ≠ k → 2*o^2 ≤ (A i ∆ A k).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a016742_R2_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ o ho hodd
  obtain ⟨A,hA,hD⟩ := h₃ o ho hodd
  let n := (2*o)^2
  let H : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if j ∈ A i then -1 else 1
  have hs : 0 < (2 : ℤ) * o := by
    obtain ⟨a, ha⟩ := hodd
    omega
  refine ⟨H, h₂ n (2 * o) hs (by unfold n; push_cast; ring) H ?_ ?_ ?_⟩
  · intro i j
    simp only [H, Matrix.of_apply]
    split <;> simp
  · intro i
    have h := h₁ n (A i) ∅
    have he : A i ∆ ∅ = A i := by
      ext x
      simp [mem_symmDiff]
    simp only [notMem_empty, if_false, mul_one, he] at h
    change (2 : ℤ) * o ≤ ∑ j : Fin n, if j ∈ A i then (-1 : ℤ) else 1
    rw [h]
    have hh : ((A i).card : ℤ) + o ≤ 2*(o : ℤ)^2 := by exact_mod_cast hA i
    unfold n
    push_cast
    linarith
  · intro i k hik
    simp only [H, Matrix.of_apply]
    rw [h₁ n (A i) (A k)]
    have hh : 2*(o : ℤ)^2 ≤ ((A i ∆ A k).card : ℤ) := by exact_mod_cast hD i k hik
    unfold n
    push_cast
    linarith

end OMA.R_oeis_a016742_R2_H1_R1_H1_R1_H1_R1
