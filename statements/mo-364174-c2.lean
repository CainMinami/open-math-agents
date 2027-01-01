-- corrects: mo-364174
import Mathlib

/-!
MathOverflow 364174 (sun_d1). An effective limit formula for the supremum.
At resolution m use all positive integer vectors with entries at most m+1,
scaled by 1/m and projected radially. Repeated points give separation zero.
-/
namespace OMA.S_mo_364174_c2
noncomputable section
open Filter Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def sep {n k : ℕ} (p : Fin (k+3) → E n) : ℝ :=
  Finset.univ.offDiag.inf' (show (Finset.univ : Finset (Fin (k+3))).offDiag.Nonempty from
    ⟨(0,1), by simp [Finset.mem_offDiag]⟩) (fun z => dist (p z.1) (p z.2))

def values (n k : ℕ) : Set ℝ :=
  {s | ∃ p : Fin (k+3) → E n, (∀ i, ‖p i‖ = 1 ∧ ∀ j, 0 < p i j) ∧ s = sep p}

def raw {n m : ℕ} (a : Fin n → Fin (m+1)) : E n :=
  WithLp.toLp 2 fun j => ((a j).val + 1 : ℝ) / m

def point {n m : ℕ} (a : Fin n → Fin (m+1)) : E n :=
  ‖raw a‖⁻¹ • raw a

def term (n k m : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun a : Fin (k+3) → Fin n → Fin (m+1) => sep (fun i => point (a i)))

theorem main : ∀ n k : ℕ, ∃ x : ℝ, IsLUB (values (n+3) k) x ∧
    Tendsto (term (n+3) k) atTop (𝓝 x) ∧
    ∀ m : ℕ, 0 < m → term (n+3) k m ≤ x ∧
      x ≤ term (n+3) k m + 4 * Real.sqrt (n+3) / m := by sorry
end
end OMA.S_mo_364174_c2
