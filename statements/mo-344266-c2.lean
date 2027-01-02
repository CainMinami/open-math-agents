-- corrects: mo-344266
import Mathlib

/-!
# Equivalent definition of real interpolation space

Romain Gicquaud's question at https://mathoverflow.net/questions/344266 compares
Hörmander's discrete decomposition norm with Lunardi's real interpolation norm.

The discrete limit belongs to the ambient space E₀, while the summands come
from E₁. The scale tends to infinity, as in Hörmander's 1985 paper
(doi:10.5186/aasfm.1985.1028). The interpolation weight is t^(-α).
We use the supremum over positive t for the L∞ norm. The two suprema
agree because K(t,u) is finite and concave in t > 0, hence continuous
there, and every nonempty open interval has positive Lebesgue measure.
-/

namespace OMA.S_mo_344266_c2

open Filter Topology

variable {𝕜 E₀ E₁ : Type*}
  [RCLike 𝕜] [NormedAddCommGroup E₀] [NormedAddCommGroup E₁]
  [NormedSpace 𝕜 E₀] [NormedSpace 𝕜 E₁]

def admissibleBounds (i : E₁ →L[𝕜] E₀) (θ : ℕ → ℝ) (α : ℝ)
    (u : E₀) : Set ℝ :=
  {M | 0 ≤ M ∧ ∃ v : ℕ → E₁,
    Tendsto
      (fun n : ℕ => (Finset.range n).sum fun j =>
        (algebraMap ℝ 𝕜 (θ (j + 1) - θ j)) • i (v j))
      atTop (𝓝 u) ∧
    ∀ j : ℕ, ‖i (v j)‖ ≤ M * (θ j) ^ (-α - 1) ∧
      ‖v j‖ ≤ M * (θ j) ^ (-α)}

def decompositionSpace (i : E₁ →L[𝕜] E₀) (θ : ℕ → ℝ) (α : ℝ) : Set E₀ :=
  {u | (admissibleBounds i θ α u).Nonempty}

noncomputable def decompositionNorm (i : E₁ →L[𝕜] E₀) (θ : ℕ → ℝ) (α : ℝ)
    (u : E₀) : ℝ :=
  sInf (admissibleBounds i θ α u)

noncomputable def kFunctional (i : E₁ →L[𝕜] E₀) (t : ℝ) (u : E₀) : ℝ :=
  ⨅ v : E₁, ‖u - i v‖ + t * ‖v‖

noncomputable def interpolationNorm (i : E₁ →L[𝕜] E₀) (α : ℝ) (u : E₀) : ENNReal :=
  ⨆ t : Set.Ioi (0 : ℝ), ENNReal.ofReal (kFunctional i t.val u / t.val ^ α)

def interpolationSpace (i : E₁ →L[𝕜] E₀) (α : ℝ) : Set E₀ :=
  {u | interpolationNorm i α u < ⊤}

theorem main :
    CompleteSpace E₀ → CompleteSpace E₁ →
    ∀ (i : E₁ →L[𝕜] E₀), Function.Injective i →
      ∀ (θ : ℕ → ℝ), StrictMono θ → θ 0 = 1 → Tendsto θ atTop atTop →
        (∃ B : ℝ, ∀ j : ℕ, θ (j + 1) / θ j ≤ B) →
        ∀ (α : ℝ), 0 < α → α < 1 →
          interpolationSpace i α = decompositionSpace i θ α ∧
            ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
              ∀ u : E₀, u ∈ decompositionSpace i θ α →
                c * decompositionNorm i θ α u ≤ (interpolationNorm i α u).toReal ∧
                (interpolationNorm i α u).toReal ≤ C * decompositionNorm i θ α u := by
  sorry

end OMA.S_mo_344266_c2
