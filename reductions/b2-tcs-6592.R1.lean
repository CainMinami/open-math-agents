import OMAStatements.S_b2_tcs_6592
import Mathlib

/-!
# Encoding geometry and boundary-case clique reduction for `b2-tcs-6592`

Reduction `b2-tcs-6592.R1` of `OMA.S_b2_tcs_6592.main`.
- `H1`: exact bit length and `(n, k)` injectivity of `encode`, boundary characterizations of
  `HasClique` (`k = 0`, `k = 1`, `n < k`), downward monotonicity, and the `k.choose 2` edge-count
  lower bound.
- `H2`: the open `FPT = W[1]` (`k`-Clique) statement with explicit time bound
  `f k * (n + n.choose 2 + k + 4) ^ c` and trivial boundary cases split out.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_b2_tcs_6592_R1

open OMA.S_b2_tcs_6592

/-- Exact encoding length/injectivity and basic structural properties of `HasClique`. -/
def H1 : Prop :=
  (∀ (n : ℕ) (e : Pairs n → Bool) (k : ℕ), (encode e k).length = n + n.choose 2 + k + 2) ∧
  (∀ (n₁ n₂ : ℕ) (e₁ : Pairs n₁ → Bool) (e₂ : Pairs n₂ → Bool) (k₁ k₂ : ℕ),
    encode e₁ k₁ = encode e₂ k₂ → n₁ = n₂ ∧ k₁ = k₂) ∧
  (∀ (n : ℕ) (e : Pairs n → Bool), HasClique e 0) ∧
  (∀ (n : ℕ) (e : Pairs n → Bool), HasClique e 1 ↔ 1 ≤ n) ∧
  (∀ (n : ℕ) (e : Pairs n → Bool) (k : ℕ), n < k → ¬ HasClique e k) ∧
  (∀ (n : ℕ) (e : Pairs n → Bool) (k₁ k₂ : ℕ), k₁ ≤ k₂ → HasClique e k₂ → HasClique e k₁) ∧
  (∀ (n : ℕ) (e : Pairs n → Bool) (k : ℕ),
    HasClique e k → k.choose 2 ≤ (Finset.univ.filter fun p : Pairs n => e p = true).card)

/-- Open `FPT = W[1]` statement with explicit input-size polynomial and boundary cases split out. -/
def H2 : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (f : ℕ → ℕ) (c : ℕ),
    (∀ s, Finite (M.tm.Γ s)) ∧ Computable f ∧ (∀ k, 1 ≤ f k) ∧
    ∀ (n : ℕ) (e : Pairs n → Bool) (k : ℕ), ∃ v : Bool,
      (k = 0 → v = true) ∧
      (k = 1 → (v = true ↔ 1 ≤ n)) ∧
      (n < k → v = false) ∧
      (2 ≤ k → k ≤ n → (v = true ↔ HasClique e k)) ∧
      Nonempty (Turing.TM2OutputsInTime M.tm ((encode e k).map M.inputAlphabet.invFun)
        (some ([v].map M.outputAlphabet.invFun)) (f k * (n + n.choose 2 + k + 4) ^ c))

theorem main : H1 → H2 → type_of% @OMA.S_b2_tcs_6592.main := by
  intro h1 h2
  obtain ⟨M, f, c, hfin, hcomp, hf1, hrun⟩ := h2
  refine ⟨M, f, c, hfin, hcomp, hf1, fun n e k => ?_⟩
  obtain ⟨v, hk0, hk1, hnk, hmid, hout⟩ := hrun n e k
  have hlen : (encode e k).length + 2 = n + n.choose 2 + k + 4 := by
    have := h1.1 n e k
    omega
  refine ⟨v, ?_, by rwa [hlen]⟩
  by_cases h0 : k = 0
  · subst h0
    simp [hk0 rfl, h1.2.2.1 n e]
  · by_cases h1k : k = 1
    · subst h1k
      exact (hk1 rfl).trans (h1.2.2.2.1 n e).symm
    · by_cases hgt : n < k
      · simp [hnk hgt, h1.2.2.2.2.1 n e k hgt]
      · exact hmid (by omega) (by omega)

theorem necessary (h1 : H1) (h : type_of% @OMA.S_b2_tcs_6592.main) : H2 := by
  obtain ⟨M, f, c, hfin, hcomp, hf1, hrun⟩ := h
  refine ⟨M, f, c, hfin, hcomp, hf1, fun n e k => ?_⟩
  obtain ⟨v, hv, hout⟩ := hrun n e k
  have hlen : (encode e k).length + 2 = n + n.choose 2 + k + 4 := by
    have := h1.1 n e k
    omega
  refine ⟨v, ?_, ?_, ?_, ?_, by rwa [← hlen]⟩
  · intro h0
    subst h0
    exact hv.mpr (h1.2.2.1 n e)
  · intro h1k
    subst h1k
    exact hv.trans (h1.2.2.2.1 n e)
  · intro hgt
    cases v
    · rfl
    · exact absurd (hv.mp rfl) (h1.2.2.2.2.1 n e k hgt)
  · intro _ _
    exact hv

end OMA.R_b2_tcs_6592_R1
