import OMAStatements.S_p_vs_np_cap_conp
import Mathlib

/-!
# Pair-encoding injectivity, polynomial dominance, and complementary-verifier reduction for `p-vs-np-cap-conp`

Reduction `p-vs-np-cap-conp.R1` of `OMA.S_p_vs_np_cap_conp.main`.
- `H1`: injectivity and exact length of `encodePair`, monomial upper bounds for `Polynomial ℕ`,
  and pointwise maximum domination by a single polynomial.
- `H2`: the open `P ≠ NP ∩ coNP` question stated directly as a pair of complementary
  polynomial-time verifiers `(V₁, V₂)` with polynomial witness bounds `(p₁, p₂)`, eliminating
  the existential language `L`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_p_vs_np_cap_conp_R1

open OMA.S_p_vs_np_cap_conp

/-- Structural properties of `encodePair` and polynomial dominance lemmas. -/
def H1 : Prop :=
  (∀ x₁ w₁ x₂ w₂ : List Bool, encodePair x₁ w₁ = encodePair x₂ w₂ → x₁ = x₂ ∧ w₁ = w₂) ∧
  (∀ x w : List Bool, (encodePair x w).length = 2 * x.length + 2 + w.length) ∧
  (∀ p : Polynomial ℕ, ∃ c k : ℕ, ∀ n : ℕ, p.eval n ≤ c * (n + 1) ^ k) ∧
  (∀ p₁ p₂ : Polynomial ℕ, ∃ p : Polynomial ℕ, ∀ n : ℕ, max (p₁.eval n) (p₂.eval n) ≤ p.eval n)

/-- Open `P ≠ NP ∩ coNP` statement formulated as a complementary pair of NP verifiers. -/
def H2 : Prop :=
  ∃ (V₁ V₂ : List Bool → Bool) (p₁ p₂ : Polynomial ℕ),
    PolyTimeBool V₁ ∧ PolyTimeBool V₂ ∧
    (∀ x : List Bool,
      (∃ w : List Bool, w.length ≤ p₁.eval x.length ∧ V₁ (encodePair x w) = true) ↔
      ¬ ∃ w : List Bool, w.length ≤ p₂.eval x.length ∧ V₂ (encodePair x w) = true) ∧
    ∀ f : List Bool → Bool, PolyTimeBool f →
      ∃ x : List Bool,
        ((∃ w : List Bool, w.length ≤ p₁.eval x.length ∧ V₁ (encodePair x w) = true) ∧ f x = false) ∨
        ((∃ w : List Bool, w.length ≤ p₂.eval x.length ∧ V₂ (encodePair x w) = true) ∧ f x = true)

theorem main : H1 → H2 → type_of% @OMA.S_p_vs_np_cap_conp.main := by
  intro _h1 h2
  obtain ⟨V₁, V₂, p₁, p₂, hV₁, hV₂, hcomp, hhard⟩ := h2
  refine ⟨fun x => ∃ w : List Bool, w.length ≤ p₁.eval x.length ∧ V₁ (encodePair x w) = true,
    ⟨V₁, p₁, hV₁, fun _ => Iff.rfl⟩,
    ⟨V₂, p₂, hV₂, fun x => by
      constructor
      · intro hn
        by_contra hcon
        exact hn ((hcomp x).mpr hcon)
      · intro hw hL
        exact (hcomp x).mp hL hw⟩,
    ?_⟩
  rintro ⟨f, hf, hdec⟩
  obtain ⟨x, hx⟩ := hhard f hf
  rcases hx with ⟨hL, hf0⟩ | ⟨hR, hf1⟩
  · have := (hdec x).mp hL
    rw [hf0] at this
    exact Bool.false_ne_true this
  · have hL := (hdec x).mpr hf1
    exact (hcomp x).mp hL hR

theorem necessary (_h1 : H1) (h : type_of% @OMA.S_p_vs_np_cap_conp.main) : H2 := by
  obtain ⟨L, ⟨V₁, p₁, hV₁, h1⟩, ⟨V₂, p₂, hV₂, h2⟩, hnotP⟩ := h
  refine ⟨V₁, V₂, p₁, p₂, hV₁, hV₂, fun x => ?_, fun f hf => ?_⟩
  · rw [← h1 x, ← h2 x, not_not]
  · by_contra hcon
    push Not at hcon
    apply hnotP
    refine ⟨f, hf, fun x => ?_⟩
    obtain ⟨hno1, hno2⟩ := hcon x
    constructor
    · intro hL
      have hw := (h1 x).mp hL
      cases hfx : f x
      · exact absurd hfx (hno1 hw)
      · rfl
    · intro hf1
      by_contra hnL
      have hw := (h2 x).mp hnL
      exact hno2 hw hf1

end OMA.R_p_vs_np_cap_conp_R1
