import OMAStatements.S_np_not_in_ppoly
import Mathlib

/-!
# Shannon counting lower bound and monomial-bound reduction for `np-not-in-ppoly`

Reduction `np-not-in-ppoly.R1` of `OMA.S_np_not_in_ppoly.main`.
- `H1`: unconditional existence of a Boolean language outside `P/poly` (Shannon counting lower
  bound) together with monomial dominance `c * (n + 1) ^ k ≤ (n + 2) ^ m`.
- `H2`: the open `NP ⊄ P/poly` question stated with monomial size bounds `(n + 2) ^ m`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_np_not_in_ppoly_R1

open OMA.S_np_not_in_ppoly

/-- Unconditional existence of a language without polynomial-size circuits and monomial dominance. -/
def H1 : Prop :=
  (∃ L : List Bool → Prop,
    ∀ c k N : ℕ, ∃ n ≥ N, ∀ C : Circuit, C.Decides L n → c * (n + 1) ^ k < C.gates.length) ∧
  ∀ c k : ℕ, ∃ m : ℕ, ∀ n : ℕ, c * (n + 1) ^ k ≤ (n + 2) ^ m

/-- Open `NP ⊄ P/poly` statement with explicit monomial bounds `(n + 2) ^ m`. -/
def H2 : Prop :=
  ∃ L : List Bool → Prop, InNP L ∧
    ∀ m N : ℕ, ∃ n ≥ N, ∀ C : Circuit, C.Decides L n → (n + 2) ^ m < C.gates.length

theorem main : H1 → H2 → type_of% @OMA.S_np_not_in_ppoly.main := by
  intro h1 h2
  obtain ⟨L, hNP, hhard⟩ := h2
  refine ⟨L, hNP, fun c k N => ?_⟩
  obtain ⟨m, hm⟩ := h1.2 c k
  obtain ⟨n, hn, hC⟩ := hhard m N
  exact ⟨n, hn, fun C hdec => lt_of_le_of_lt (hm n) (hC C hdec)⟩

theorem necessary (_h1 : H1) (h : type_of% @OMA.S_np_not_in_ppoly.main) : H2 := by
  obtain ⟨L, hNP, hhard⟩ := h
  refine ⟨L, hNP, fun m N => ?_⟩
  obtain ⟨n, hn, hC⟩ := hhard (2 ^ m) m N
  refine ⟨n, hn, fun C hdec => ?_⟩
  have hle : (n + 2) ^ m ≤ 2 ^ m * (n + 1) ^ m := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) m
  exact lt_of_le_of_lt hle (hC C hdec)

end OMA.R_np_not_in_ppoly_R1
