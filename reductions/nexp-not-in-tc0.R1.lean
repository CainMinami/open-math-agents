import OMAStatements.S_nexp_not_in_tc0
import Mathlib

/-!
# Shannon counting lower bound and monomial-bound reduction for `nexp-not-in-tc0`

Reduction `nexp-not-in-tc0.R1` of `OMA.S_nexp_not_in_tc0.main`.
- `H1`: unconditional existence of a language outside nonuniform `TC0` (Shannon counting lower
  bound over unbounded-fan-in gate/wire streams) together with monomial dominance
  `(c + 1) * (n + 1) ^ (k + 1) ≤ (n + 2) ^ m`.
- `H2`: the open `NEXP ⊄ TC0` question stated with monomial size bounds `(n + 2) ^ m`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_nexp_not_in_tc0_R1

open OMA.S_nexp_not_in_tc0

/-- Unconditional existence of a language outside nonuniform `TC0` and monomial dominance. -/
def H1 : Prop :=
  (∃ L : Lang, ¬ InTC0 L) ∧
  ∀ c k : ℕ, ∃ m : ℕ, ∀ n : ℕ, (c + 1) * (n + 1) ^ (k + 1) ≤ (n + 2) ^ m

/-- Open `NEXP ⊄ TC0` statement with explicit monomial size bounds `(n + 2) ^ m`. -/
def H2 : Prop :=
  ∃ L : Lang, InNEXP L ∧
    ∀ m d : ℕ, ∃ n : ℕ, ∀ C : Circuit,
      C.valid n → C.size ≤ (n + 2) ^ m → C.depth n ≤ d →
      ∃ x : Bits, x.length = n ∧ ¬ (C.eval x = true ↔ L x)

theorem main : H1 → H2 → type_of% @OMA.S_nexp_not_in_tc0.main := by
  intro h1 h2
  obtain ⟨L, hNEXP, hhard⟩ := h2
  refine ⟨L, hNEXP, ?_⟩
  rintro ⟨c, k, d, hC⟩
  obtain ⟨m, hm⟩ := h1.2 c k
  obtain ⟨n, hn⟩ := hhard m d
  obtain ⟨C, hval, hsz, hdep, hdec⟩ := hC n
  obtain ⟨x, hlen, hneq⟩ := hn C hval (hsz.trans (hm n)) hdep
  exact hneq (hdec x hlen)

theorem necessary (_h1 : H1) (h : type_of% @OMA.S_nexp_not_in_tc0.main) : H2 := by
  obtain ⟨L, hNEXP, hnotTC0⟩ := h
  refine ⟨L, hNEXP, fun m d => ?_⟩
  by_contra hcon
  push Not at hcon
  apply hnotTC0
  refine ⟨2 ^ m, m, d, fun n => ?_⟩
  obtain ⟨C, hval, hsz, hdep, hdec⟩ := hcon n
  refine ⟨C, hval, ?_, hdep, hdec⟩
  have hle : (n + 2) ^ m ≤ (2 ^ m + 1) * (n + 1) ^ (m + 1) := by
    calc
      (n + 2) ^ m ≤ (2 * (n + 1)) ^ m := Nat.pow_le_pow_left (by omega) m
      _ = 2 ^ m * (n + 1) ^ m := Nat.mul_pow 2 (n + 1) m
      _ ≤ (2 ^ m + 1) * (n + 1) ^ (m + 1) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  exact hsz.trans hle

end OMA.R_nexp_not_in_tc0_R1
