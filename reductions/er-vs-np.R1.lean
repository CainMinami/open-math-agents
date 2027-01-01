import OMAStatements.S_er_vs_np
import Mathlib

/-!
# Encoding injectivity and valid-formula reduction for `er-vs-np`

Reduction `er-vs-np.R1` of `OMA.S_er_vs_np.main`.
- `H1`: injectivity of `Formula.encode` and `pair`, together with nontriviality witnesses (one
  satisfiable and one unsatisfiable formula over `ℝ`).
- `H2`: the open `∃ℝ = NP` verifier statement separating valid `Formula.encode` strings from
  malformed bit strings.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_er_vs_np_R1

open OMA.S_er_vs_np

/-- Encoding injectivity for `Formula` and `pair`, plus satisfiable/unsatisfiable witnesses. -/
def H1 : Prop :=
  (∀ φ₁ φ₂ : Formula, φ₁.encode = φ₂.encode → φ₁ = φ₂) ∧
  (∀ x₁ w₁ x₂ w₂ : List Bool, pair x₁ w₁ = pair x₂ w₂ → x₁ = x₂ ∧ w₁ = w₂) ∧
  (∃ φ : Formula, ∃ x : ℕ → ℝ, φ.Holds x) ∧
  (∃ φ : Formula, ∀ x : ℕ → ℝ, ¬ φ.Holds x)

/-- Open `∃ℝ = NP` verifier statement with malformed bit strings explicitly rejected. -/
def H2 : Prop :=
  ∃ (V : List Bool → Bool) (p : Polynomial ℕ), PolyTimeBool V ∧
    (∀ φ : Formula, (∃ x : ℕ → ℝ, φ.Holds x) ↔
      ∃ w : List Bool, w.length ≤ p.eval φ.encode.length ∧ V (pair φ.encode w) = true) ∧
    (∀ b : List Bool, (∀ φ : Formula, b ≠ φ.encode) →
      ∀ w : List Bool, w.length ≤ p.eval b.length → V (pair b w) = false)

theorem main : H1 → H2 → type_of% @OMA.S_er_vs_np.main := by
  intro h1 h2
  obtain ⟨V, p, hV, hvalid, hbad⟩ := h2
  refine ⟨V, p, hV, fun b => ?_⟩
  by_cases hb : ∃ φ : Formula, b = φ.encode
  · obtain ⟨φ, rfl⟩ := hb
    have hiff : ETR φ.encode ↔ ∃ x : ℕ → ℝ, φ.Holds x := by
      constructor
      · rintro ⟨ψ, hψ, hx⟩
        exact (h1.1 φ ψ hψ) ▸ hx
      · intro hx
        exact ⟨φ, rfl, hx⟩
    exact hiff.trans (hvalid φ)
  · push Not at hb
    constructor
    · rintro ⟨φ, hφ, _⟩
      exact absurd hφ (hb φ)
    · rintro ⟨w, hw, htrue⟩
      rw [hbad b hb w hw] at htrue
      exact False.elim (Bool.false_ne_true htrue)

theorem necessary (h1 : H1) (h : type_of% @OMA.S_er_vs_np.main) : H2 := by
  obtain ⟨V, p, hV, hver⟩ := h
  refine ⟨V, p, hV, ?_, ?_⟩
  · intro φ
    have hiff : (∃ x : ℕ → ℝ, φ.Holds x) ↔ ETR φ.encode := by
      constructor
      · intro hx
        exact ⟨φ, rfl, hx⟩
      · rintro ⟨ψ, hψ, hx⟩
        exact (h1.1 φ ψ hψ) ▸ hx
    exact hiff.trans (hver φ.encode)
  · intro b hb w hw
    cases hval : V (pair b w)
    · rfl
    · exfalso
      obtain ⟨φ, hφ, _⟩ := (hver b).mpr ⟨w, hw, hval⟩
      exact hb φ hφ

end OMA.R_er_vs_np_R1
