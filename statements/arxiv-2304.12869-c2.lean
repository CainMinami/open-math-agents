-- corrects: arxiv-2304.12869
import Mathlib

/-!
# Fields of values of the linear characters of cyclic groups, https://arxiv.org/abs/2304.12869
Credit: @pankajarm

Background result. Conjecture D of Navarro, Ruhstorfer, Tiep and Vallejo (the fields of values of the
`p`-height zero characters of all finite groups are exactly the class `𝓕_p`, `p` odd) is not covered:
blocks, defect groups and heights are not modelled, and non-abelian groups are not treated. `main`
treats the cyclic groups `C_n`, whose irreducible characters are
the additive characters `ψ : ZMod n → ℂ` (all linear, so of `p`-height zero for every `p`): each field
of values `ℚ(ψ)` is a cyclotomic field `ℚ(ζ_d)` with `d ∣ n`, of degree `φ(d)` over `ℚ`, and every
`ℚ(ζ_d)` with `d ∣ n` occurs.
-/

namespace OMA.S_arxiv_2304_12869_c2

/-- The field of values `ℚ(ψ)` of a character `ψ` of `C_n`. -/
noncomputable def fieldOfValues {n : ℕ} (ψ : AddChar (ZMod n) ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range ψ)

theorem main : ∀ (n : ℕ) [NeZero n],
    (∀ ψ : AddChar (ZMod n) ℂ, ∃ (d : ℕ) (ζ : ℂ), d ∣ n ∧ IsPrimitiveRoot ζ d ∧
      fieldOfValues ψ = IntermediateField.adjoin ℚ {ζ} ∧
      Module.finrank ℚ (fieldOfValues ψ) = Nat.totient d) ∧
    (∀ d : ℕ, d ∣ n → ∀ ζ : ℂ, IsPrimitiveRoot ζ d →
      ∃ ψ : AddChar (ZMod n) ℂ, fieldOfValues ψ = IntermediateField.adjoin ℚ {ζ}) := by
  sorry

end OMA.S_arxiv_2304_12869_c2
