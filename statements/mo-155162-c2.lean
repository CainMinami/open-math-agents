-- corrects: mo-155162
import Mathlib

/-!
https://mathoverflow.net/questions/155162
The homogeneous component of degree n in infinitely many variables has
coordinates indexed by partitions in the power-sum basis. Specializing to
n variables detects every monomial orbit in this degree. We use the integral
Jack normalization [p_(1^n)] J = 1 (equivalently [m_(1^n)] J = n!).
The parameter may be any nonzero complex value admitting this Jack basis.
-/
namespace OMA.S_mo_155162_c2
noncomputable section
open Nat (Partition)
variable {n : ℕ}

abbrev SymDegree (n : ℕ) := Partition n → ℂ

def column (n : ℕ) : Partition n :=
  ⟨Multiset.replicate n 1, by intro i hi; obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hi; decide, by simp⟩

def pOnePow (n : ℕ) : SymDegree n := Pi.single (column n) 1

def weight (α : ℂ) (μ : Partition n) : ℂ :=
  α ^ μ.parts.card * ∏ j ∈ μ.parts.toFinset,
    (j : ℂ) ^ μ.parts.count j * (μ.parts.count j).factorial

def pairing (α : ℂ) (x y : SymDegree n) : ℂ :=
  ∑ μ, x μ * (y μ * weight α μ)

/-- Dominance via the numbers of boxes beyond each vertical cut. -/
def dominates (lam μ : Partition n) : Prop :=
  ∀ k : ℕ, (μ.parts.map (fun j => j - k)).sum ≤
    (lam.parts.map (fun j => j - k)).sum

open MvPolynomial in
def specialize (x : SymDegree n) : MvPolynomial (Fin n) ℂ :=
  ∑ μ : Partition n, C (x μ) *
    (μ.parts.map (fun j => ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℂ) ^ j)).prod

def shape (d : Fin n →₀ ℕ) : Multiset ℕ := d.support.val.map d

structure IsJack (α : ℂ) (J : Module.Basis (Partition n) ℂ (SymDegree n)) : Prop where
  triangular : ∀ lam μ : Partition n, ∀ d : Fin n →₀ ℕ, shape d = μ.parts →
    MvPolynomial.coeff d (specialize (J lam)) ≠ 0 → dominates lam μ
  leading : ∀ lam : Partition n, ∃ d : Fin n →₀ ℕ, shape d = lam.parts ∧
    MvPolynomial.coeff d (specialize (J lam)) ≠ 0
  orthogonal : ∀ lam μ, lam ≠ μ → pairing α (J lam) (J μ) = 0
  normalized : ∀ lam, J lam (column n) = 1

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (α : ℂ), α ≠ 0 →
    ∀ J : Module.Basis (Partition n) ℂ (SymDegree n), IsJack α J →
      pOnePow n = ∑ lam, (α ^ n * n.factorial / pairing α (J lam) (J lam)) • J lam := by
  sorry

end
end OMA.S_mo_155162_c2
