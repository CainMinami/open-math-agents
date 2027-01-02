-- corrects: arxiv-1912.12365
import Mathlib

/-!
Extension of positive definite functions and Connes' embedding conjecture, https://arxiv.org/abs/1912.12365
Peter Burton and Kate Juschenko

Question (Conjecture 2.1, "Existence of extensions with low energy gain"): given ω > 0 and strictly positive definite
functions C_1, ..., C_n from the ball of radius r of the free group F on two generators to d × d matrices, do they have
strictly positive definite extensions to F whose relative energies are those of the C_i? The printed formula asks
for exact equality and never uses ω. We read it as: the relative energies grow at most by the factor 1 + ω.

Partial answer: `main` proves this reading for r = 1, all d ≥ 1 and all n, for the families
C_i(1) = 1, C_i(g) = x_i π(g) for |g| = 1, where π is a unitary representation of F on ℂ^d and -1 < x_i < 1.
These C_i are indeed strictly positive definite on the ball. General functions on the ball of radius 1, and all
r ≥ 2, are open here. We did not check whether this case is in the literature.

Modelling: C is strictly positive definite on the ball of radius r if the block matrices (C(g⁻¹h)), g, h in s, are
positive definite for all finite s with s⁻¹s inside the ball. The relative energy e(C, D), the squared norm of the
transport operator, is the least t for which all t·(C(g⁻¹h)) - (D(g⁻¹h)) are positive semidefinite (`EnergyLe`).
For functions on the ball we test all finite s with s⁻¹s inside the ball; the paper defines the energy only for
balls of even radius 2r and tests s inside the ball of radius r. For functions on F all finite s are tested.

The parent asked for exact equality of the energies and was refuted for that reason.
Credit: @pankajarm
-/

open Matrix
open scoped ComplexOrder

namespace OMA.S_arxiv_1912_12365_c2

abbrev F := FreeGroup (Fin 2)
abbrev Kernel (d : ℕ) := F → Matrix (Fin d) (Fin d) ℂ

/-- The block matrix `(C(g⁻¹h))` with `g, h ∈ s`. -/
def blockGram {d : ℕ} (C : Kernel d) (s : Finset F) : Matrix (s × Fin d) (s × Fin d) ℂ :=
  fun i j => C (i.1.val⁻¹ * j.1.val) i.2 j.2

/-- All quotients `g⁻¹h` of elements of `s` lie in the ball of radius `r`. -/
def Admissible (r : ℕ) (s : Finset F) : Prop := ∀ g ∈ s, ∀ h ∈ s, (g⁻¹ * h).norm ≤ r

/-- Normalised and strictly positive definite on the ball of radius `r`. -/
def LocalStrict {d : ℕ} (r : ℕ) (C : Kernel d) : Prop :=
  C 1 = 1 ∧ ∀ s, Admissible r s → (blockGram C s).PosDef

/-- Strictly positive definite on the whole group. -/
def GlobalStrict {d : ℕ} (C : Kernel d) : Prop := ∀ s, (blockGram C s).PosDef

/-- The relative energy of `(C, D)`, tested on the finite sets satisfying `P`, is at most `t`. -/
def EnergyLe {d : ℕ} (P : Finset F → Prop) (C D : Kernel d) (t : ℝ) : Prop :=
  ∀ s, P s → ((t : ℂ) • blockGram C s - blockGram D s).PosSemidef

theorem main : ∀ (d n : ℕ) (ω : ℝ), 0 < d → 0 < ω →
    ∀ (π : F →* unitaryGroup (Fin d) ℂ) (x : Fin n → ℝ), (∀ i, |x i| < 1) →
    ∀ C : Fin n → Kernel d,
      (∀ i, C i 1 = 1 ∧ ∀ g : F, g.norm = 1 → C i g = (x i : ℂ) • (π g : Matrix (Fin d) (Fin d) ℂ)) →
      (∀ i, LocalStrict 1 (C i)) ∧
      ∃ C' : Fin n → Kernel d,
        (∀ i, GlobalStrict (C' i) ∧ ∀ g : F, g.norm ≤ 1 → C' i g = C i g) ∧
        ∀ i j t, EnergyLe (Admissible 1) (C i) (C j) t →
          EnergyLe (fun _ => True) (C' i) (C' j) ((1 + ω) * t) := by sorry

end OMA.S_arxiv_1912_12365_c2
