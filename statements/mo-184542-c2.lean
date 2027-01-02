-- corrects: mo-184542
import Mathlib

open MeasureTheory Filter Matrix
open scoped ENNReal ComplexConjugate
noncomputable section
namespace OMA.S_mo_184542_c2

/-!
We read the thermal target in MO 184542 as the entropy of the partial
trace of exp(-β H) / Tr(exp(-β H)). The sampling law, in contrast, weights
unit vectors by exp(-β ⟨ψ,Hψ⟩). The subspace ensemble in the answer
is different. Entropies are in nats.
-/

abbrev Side (a n : ℕ) := Fin a × Fin n
abbrev Joint (a b n : ℕ) := Side a n × Side b n
abbrev State (a b n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℂ (Joint a b n)) 1

/-- Spectral presentation H = U diag(E) U† of an arbitrary Hermitian Hamiltonian. -/
structure Hamiltonian (a b n : ℕ) where
  U : Matrix.unitaryGroup (Joint a b n) ℂ
  E : Joint a b n → ℝ

variable {a b n : ℕ}

def energy (H : Hamiltonian a b n) (ψ : State a b n) : ℝ :=
  ∑ k, H.E k * ‖((H.U.val)ᴴ *ᵥ (ψ.val : Joint a b n → ℂ)) k‖ ^ 2

/-- Unnormalized Gibbs measure relative to rotation-invariant surface area. -/
def tilted (H : Hamiltonian a b n) (β : ℝ) : Measure (State a b n) :=
  (volume : Measure (EuclideanSpace ℂ (Joint a b n))).toSphere.withDensity
    (fun ψ => ENNReal.ofReal (Real.exp (-β * energy H ψ)))

def amplitudes (ψ : State a b n) : Matrix (Side a n) (Side b n) ℂ :=
  Matrix.of fun i j => ψ.val (i,j)

def entropy {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

/-- The reduced density matrix Tr_B |ψ⟩⟨ψ| is A A† for the amplitude matrix A. -/
def entanglement (ψ : State a b n) : ℝ :=
  entropy (Matrix.isHermitian_mul_conjTranspose_self (amplitudes ψ)).eigenvalues

/-- Partial trace over B of the normalized canonical density matrix. -/
def thermal (H : Hamiltonian a b n) (β : ℝ) : Matrix (Side a n) (Side a n) ℂ :=
  Matrix.of fun i l =>
    (∑ j : Side b n, ∑ k, H.U.val (i,j) k * ↑(Real.exp (-β * H.E k)) *
      conj (H.U.val (l,j) k)) / ↑(∑ k, Real.exp (-β * H.E k))

/-- Express the target entropy using any unitary diagonalization of the thermal
marginal. Multiplying through by total mass normalizes the tail probability. -/
def tail (H : Hamiltonian a b n) (β δ : ℝ) : Prop :=
  ∀ (V : Matrix.unitaryGroup (Side a n) ℂ) (p : Side a n → ℝ),
    thermal H β = V.val * diagonal (fun i => (p i : ℂ)) * V.valᴴ →
    (tilted H β).real {ψ | δ ≤ |entanglement ψ - entropy p|} ≤
      δ * (tilted H β).real Set.univ

/-- At every fixed aspect ratio b/a and fixed positive inverse temperature,
does every sequence of Hamiltonians give exponentially small entropy error
with exponentially small failure probability? -/
theorem main :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ β : ℝ, 0 < β →
    ∀ H : (n : ℕ) → Hamiltonian a b n,
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ n in atTop, tail (H n) β (C * Real.exp (-(c * n))) := by sorry

end OMA.S_mo_184542_c2
