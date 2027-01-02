-- corrects: mo-293113
import Mathlib

/-!
Number of orthogonal operators in representations of the Unitary Group, https://mathoverflow.net/questions/293113
Credit: @pankajarm
For every unitary representation ρ of dimension D, an upper bound for the number of independent operators
E_{iα} = ρ(g_α) e_i ρ(g_α)†, and the resulting lower bounds on N. Clause 1: the number of independent A with
Tr(A E_{iα}) = 0 for all i, α is D² minus the dimension of the span of the E_{iα}. Clause 2: if End(V) is decomposed by
equivariant maps P_l into representations W_l, the span has dimension at most Σ_l min(N·r_l, dim W_l), where r_l is the
dimension of the image of the diagonal matrices in W_l. Clause 3: if some W_l is hit onto, a spanning family needs
N·r_l ≥ dim W_l. Clause 4: the span has dimension at most N(D-1)+1, so for D ≥ 2 spanning needs N ≥ D+1, never N = D.
This is a partial answer: equality for Haar-random g_α is not proved. Nor is the following application to spin J, which
explains the observed 4J+1: End(V) is the sum of the spin L pieces, L = 0, ..., 2J, each with r_L = 1, so the bound is
Σ_L min(N, 2L+1), and the top piece L = 2J, of dimension 4J+1, forces N ≥ 4J+1.
-/

namespace OMA.S_mo_293113_c2

open Matrix

/-- D × D complex matrices. -/
abbrev Mat (D : ℕ) : Type := Matrix (Fin D) (Fin D) ℂ

/-- The operator E_{iα} = ρ(g_α) e_i ρ(g_α)†. -/
def op {G : Type} [Group G] {D N : ℕ} (ρ : G →* unitaryGroup (Fin D) ℂ) (g : Fin N → G) (i : Fin D) (a : Fin N) :
    Mat D :=
  (ρ (g a) : Mat D) * Matrix.single i i 1 * (ρ (g a) : Mat D)ᴴ

/-- The span of all E_{iα}. -/
def opSpan {G : Type} [Group G] {D N : ℕ} (ρ : G →* unitaryGroup (Fin D) ℂ) (g : Fin N → G) : Submodule ℂ (Mat D) :=
  Submodule.span ℂ (Set.range fun p : Fin D × Fin N => op ρ g p.1 p.2)

/-- The operators A with Tr(A E_{iα}) = 0 for all i, α. -/
def orth {G : Type} [Group G] {D N : ℕ} (ρ : G →* unitaryGroup (Fin D) ℂ) (g : Fin N → G) : Submodule ℂ (Mat D) where
  carrier := {A | ∀ i a, (A * op ρ g i a).trace = 0}
  zero_mem' := by simp
  add_mem' := by intro A B hA hB i a; rw [add_mul, trace_add, hA, hB, add_zero]
  smul_mem' := by intro c A hA i a; rw [smul_mul_assoc, trace_smul, hA, smul_zero]

/-- The diagonal matrices, spanned by the e_i. -/
def diag (D : ℕ) : Submodule ℂ (Mat D) := Submodule.span ℂ (Set.range fun i : Fin D => Matrix.single i i 1)

theorem main : ∀ (G : Type) [Group G] (D N : ℕ) (ρ : G →* unitaryGroup (Fin D) ℂ) (g : Fin N → G),
    (Module.finrank ℂ (orth ρ g) + Module.finrank ℂ (opSpan ρ g) = D ^ 2) ∧
    (∀ (L : Type) [Fintype L] (W : L → Type) [∀ l, AddCommGroup (W l)] [∀ l, Module ℂ (W l)]
      [∀ l, FiniteDimensional ℂ (W l)] (σ : ∀ l, Representation ℂ G (W l)) (P : ∀ l, Mat D →ₗ[ℂ] W l),
      (∀ l h X, P l ((ρ h : Mat D) * X * (ρ h : Mat D)ᴴ) = σ l h (P l X)) →
      ((∀ X, (∀ l, P l X = 0) → X = 0) →
        Module.finrank ℂ (opSpan ρ g) ≤
          ∑ l, min (N * Module.finrank ℂ ((diag D).map (P l))) (Module.finrank ℂ (W l))) ∧
      (∀ l, Function.Surjective (P l) → opSpan ρ g = ⊤ →
        Module.finrank ℂ (W l) ≤ N * Module.finrank ℂ ((diag D).map (P l)))) ∧
    (Module.finrank ℂ (opSpan ρ g) ≤ N * (D - 1) + 1 ∧ (2 ≤ D → opSpan ρ g = ⊤ → D + 1 ≤ N)) := by sorry

end OMA.S_mo_293113_c2
