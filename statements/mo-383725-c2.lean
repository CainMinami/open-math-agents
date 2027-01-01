-- corrects: mo-383725
import Mathlib

open scoped Kronecker Topology Matrix.Norms.L2Operator
open Filter Matrix

namespace OMA.S_mo_383725_c2

/-!
Open quantum spin chains, in units where the inverse temperature is one.
The bond K is minus the local energy (or minus β times that energy).
The reduced free energy is minus the logarithm of the partition function.
No commutation of overlapping translates is assumed.
-/

noncomputable section
abbrev Config (d n : ℕ) := Fin n → Fin d
abbrev Op (ι : Type) := Matrix ι ι ℂ

def peel (d n : ℕ) : Config d (n+1) ≃ Fin d × Config d n :=
  (Fin.consEquiv (fun _ : Fin (n+1) => Fin d)).symm

def pairSites (d n : ℕ) : Config d (n+2) ≃ (Fin d × Fin d) × Config d n :=
  (peel d (n+1)).trans ((Equiv.prodCongr (Equiv.refl _) (peel d n)).trans
    (Equiv.prodAssoc _ _ _).symm)

/-- Minus the reduced Hamiltonian. Each step adds the first bond and
tensors the remaining chain with the identity on its new first site. -/
def chain {d : ℕ} (K : Op (Fin d × Fin d)) : (n : ℕ) → Op (Config d n)
  | 0 => 0
  | 1 => 0
  | n+2 => (K ⊗ₖ (1 : Op (Config d n))).submatrix (pairSites d n) (pairSites d n) +
      ((1 : Op (Fin d)) ⊗ₖ chain K (n+1)).submatrix (peel d (n+1)) (peel d (n+1))

/-- Log of the sum of exponentials of eigenvalues counted with multiplicity. -/
def logZ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op ι) : ℝ :=
  Real.log (A.charpoly.roots.map (fun z => Real.exp z.re)).sum

def freeEnergy {d : ℕ} (K : Op (Fin d × Fin d)) (n : ℕ) : ℝ :=
  -logZ (chain K n)

/-- Every finite block computes the limiting free energy per site
with certified error at most the local operator norm divided by its length. -/
theorem main : ∀ (d : ℕ) [NeZero d] (K : Op (Fin d × Fin d)), K.IsHermitian →
    ∃ f : ℝ, Tendsto (fun n : ℕ => freeEnergy K n / (n : ℝ)) atTop (𝓝 f) ∧
      ∀ n : ℕ, 0 < n → |freeEnergy K n / (n : ℝ) - f| ≤ ‖K‖ / (n : ℝ) := by
  sorry

end
end OMA.S_mo_383725_c2
