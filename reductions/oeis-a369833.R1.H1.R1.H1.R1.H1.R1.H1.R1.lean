import OMAReductions.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1

/-!
Use inclusion-exclusion to replace the permutation sum by a sum over
sets of omitted rows. Reduction modulo two gives a determinant depending
only on the location of the prime two. The remaining comparisons have
equal binary determinants and ordered diagonal entries.
-/

namespace OMA.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, ∀ M : Matrix (Fin n) (Fin n) ℤ,
    M.permanent = ∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ s.card * ∏ i, ∑ j ∈ sᶜ, M j i

def H2 : Prop :=
  ∀ n : ℕ, ∀ σ : Equiv.Perm (Fin n),
    let dist := fun i j : Fin n =>
      (⟨(i : ℕ) - j + ((j : ℕ) - i), by omega⟩ : Fin n)
    let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (σ (dist i j) : ℕ) : ℤ)
    (M.permanent : ZMod 2) = (Matrix.of fun i j =>
      if (σ (dist i j) : ℕ) = 0 then (0 : ZMod 2) else 1).det

def H3 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 80 →
    let dist := fun i j : Fin n =>
      (⟨(i : ℕ) - j + ((j : ℕ) - i), by omega⟩ : Fin n)
    let parity := fun ρ : Equiv.Perm (Fin n) =>
      (Matrix.of fun i j => if (ρ (dist i j) : ℕ) = 0 then (0 : ZMod 2) else 1).det
    let R := fun ρ : Equiv.Perm (Fin n) =>
      ∑ s ∈ (univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ s.card * ∏ i, ∑ j ∈ sᶜ, OMA.S_oeis_a369833.toeplitz ρ j i
    ∀ σ τ : Equiv.Perm (Fin n), (∃ h : 0 < n, σ ⟨0, h⟩ < τ ⟨0, h⟩) →
      parity σ = parity τ → R σ ≠ R τ

theorem main : H1 → H2 → H3 → OMA.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 n hn hu σ τ hinit heq
  have hpar := (h2 n σ).symm.trans
    ((congrArg (fun t : ℤ => (t : ZMod 2)) heq).trans (h2 n τ))
  have hR := (h1 n (OMA.S_oeis_a369833.toeplitz σ)).symm.trans
    (heq.trans (h1 n (OMA.S_oeis_a369833.toeplitz τ)))
  obtain ⟨h, hne⟩ := hinit
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h3 n hn hu σ τ ⟨h, hlt⟩ hpar hR
  · exact h3 n hn hu τ σ ⟨h, hgt⟩ hpar.symm hR.symm

end OMA.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1_H1_R1
