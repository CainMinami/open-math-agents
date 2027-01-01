import OMAStatements.S_mcsp_np_complete
import Mathlib

/-!
# Injectivity of encodings and Shannon hardness reduction for `mcsp-np-complete`

Reduction `mcsp-np-complete.R1` of `OMA.S_mcsp_np_complete.main`.
- `H1`: injectivity of `encodeCNF` and `encodeMCSP`, plus unconditional Shannon hardness showing
  that for every circuit size bound `s` some truth table of length `2 ^ n` is not in `MCSP`.
- `H2`: the open `NP`-completeness reduction from `CNF` satisfiability to `MCSP` (handling valid
  `CNF` formulas and rejecting malformed bit strings separately).

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_mcsp_np_complete_R1

open OMA.S_mcsp_np_complete

/-- Encoding injectivity for `CNF` and `MCSP` together with unconditional Shannon hardness. -/
def H1 : Prop :=
  (∀ φ₁ φ₂ : CNF, encodeCNF φ₁ = encodeCNF φ₂ → φ₁ = φ₂) ∧
  (∀ T₁ s₁ T₂ s₂, encodeMCSP T₁ s₁ = encodeMCSP T₂ s₂ → T₁ = T₂ ∧ s₁ = s₂) ∧
  (∀ s : ℕ, ∃ n : ℕ, ∃ T : List Bool, T.length = 2 ^ n ∧ ¬ MCSP (encodeMCSP T s))

/-- Open polynomial-time many-one reduction from `CNF` satisfiability to `MCSP`. -/
def H2 : Prop :=
  ∃ g : List Bool → List Bool, PolyTimeFun g ∧
    (∀ φ : CNF, (∃ a : ℕ → Bool, φ.Satisfies a) ↔ MCSP (g (encodeCNF φ))) ∧
    (∀ x : List Bool, (∀ φ : CNF, x ≠ encodeCNF φ) → ¬ MCSP (g x))

theorem main : H1 → H2 → type_of% @OMA.S_mcsp_np_complete.main := by
  intro h1 h2
  obtain ⟨g, hpoly, hsat, hbad⟩ := h2
  refine ⟨g, hpoly, fun x => ?_⟩
  by_cases hx : ∃ φ : CNF, x = encodeCNF φ
  · obtain ⟨φ, rfl⟩ := hx
    have hsat_iff : SAT (encodeCNF φ) ↔ ∃ a : ℕ → Bool, φ.Satisfies a := by
      constructor
      · rintro ⟨ψ, hψ, ha⟩
        exact (h1.1 φ ψ hψ) ▸ ha
      · intro ha
        exact ⟨φ, rfl, ha⟩
    exact hsat_iff.trans (hsat φ)
  · push Not at hx
    constructor
    · rintro ⟨φ, hφ, _⟩
      exact absurd hφ (hx φ)
    · intro hm
      exact absurd hm (hbad x hx)

theorem necessary (h1 : H1) (h : type_of% @OMA.S_mcsp_np_complete.main) : H2 := by
  obtain ⟨g, hpoly, hred⟩ := h
  refine ⟨g, hpoly, ?_, ?_⟩
  · intro φ
    have hsat_iff : (∃ a : ℕ → Bool, φ.Satisfies a) ↔ SAT (encodeCNF φ) := by
      constructor
      · intro ha
        exact ⟨φ, rfl, ha⟩
      · rintro ⟨ψ, hψ, ha⟩
        exact (h1.1 φ ψ hψ) ▸ ha
    exact hsat_iff.trans (hred (encodeCNF φ))
  · intro x hx hm
    obtain ⟨φ, hφ, _⟩ := (hred x).mpr hm
    exact hx φ hφ

end OMA.R_mcsp_np_complete_R1
