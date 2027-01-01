import OMAStatements.S_tcs500_6548_chosen_ciphertext_security_from_ordinary
import Mathlib

/-!
# Encoding injectivity, session length bounds, and averaging laws for `tcs500-6548`

Reduction `tcs500-6548-chosen-ciphertext-security-from-ordinary.R1` of
`OMA.S_tcs500_6548_chosen_ciphertext_security_from_ordinary.main`.
- `H1`: injectivity of `pack`, `pairCode`, and `tagged`; `[0, 1]` bounds on `avg`; upper bound
  `(session ask reply pub coins cap j h).length ≤ h.length + j`; and the multiplicative
  characterization `n ^ k * f n ≤ 1` of `tiny` for nonnegative sequences.
- `H2`: the open `CPA → CCA` implication using the denominator-free negligibility condition
  `(n : ℝ) ^ k * (|prob_true - prob_false| / 2) ≤ 1` in the conclusion.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_tcs500_6548_chosen_ciphertext_security_from_ordinary_R1

open OMA.S_tcs500_6548_chosen_ciphertext_security_from_ordinary

/-- Structural properties of encodings, `avg`, `session`, and `tiny`. -/
def H1 : Prop :=
  (∀ xs ys : List Bits, pack xs = pack ys → xs = ys) ∧
  (∀ x y : Bits × Bits, pairCode x = pairCode y → x = y) ∧
  (∀ a b : Option Bits, tagged a = tagged b → a = b) ∧
  (∀ (t : ℕ) (f : Bits → ℝ), (∀ x, 0 ≤ f x) → 0 ≤ avg t f) ∧
  (∀ (t : ℕ) (f : Bits → ℝ), (∀ x, f x ≤ 1) → avg t f ≤ 1) ∧
  (∀ (ask reply : Proc) (pub coins : Bits) (cap j : ℕ) (h : Log),
    (session ask reply pub coins cap j h).length ≤ h.length + j) ∧
  (∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) →
    (tiny f ↔ ∀ k : ℕ, 1 ≤ k → ∃ t : ℕ, ∀ n ≥ t, (n : ℝ) ^ k * f n ≤ 1))

/-- Open `CPA → CCA` implication with cleared denominators in the adversary advantage bound. -/
def H2 : Prop :=
  (∃ s : Scheme, protectedBy s false) →
    ∃ s : Scheme, valid s ∧ ∀ (a : Strategy) (select : Bits → Bits × Bits),
      (fast a.first ∧ fast a.auxiliary ∧ fast a.second ∧ fast a.finalBit) →
      (∃ f : Proc, fast f ∧ ∀ x, f x = pairCode (select x)) →
      ∀ advice : ℕ → Bits, (∃ c e : ℕ, ∀ n, (advice n).length ≤ bound c e n) →
        ∀ k : ℕ, 1 ≤ k → ∃ t : ℕ, ∀ n ≥ t,
          (n : ℝ) ^ k * (|probability s a select advice true true n -
            probability s a select advice true false n| / 2) ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_tcs500_6548_chosen_ciphertext_security_from_ordinary.main := by
  intro h1 h2 hcpa
  obtain ⟨s, hval, hadv⟩ := h2 hcpa
  refine ⟨s, hval, fun a select hfast hsel advice hadvLen => ?_⟩
  have hnonneg : ∀ n, 0 ≤ |probability s a select advice true true n -
      probability s a select advice true false n| / 2 := fun n => by positivity
  exact (h1.2.2.2.2.2.2 _ hnonneg).mpr (hadv a select hfast hsel advice hadvLen)

theorem necessary (h1 : H1)
    (h : type_of% @OMA.S_tcs500_6548_chosen_ciphertext_security_from_ordinary.main) : H2 := by
  intro hcpa
  obtain ⟨s, hval, hadv⟩ := h hcpa
  refine ⟨s, hval, fun a select hfast hsel advice hadvLen => ?_⟩
  have hnonneg : ∀ n, 0 ≤ |probability s a select advice true true n -
      probability s a select advice true false n| / 2 := fun n => by positivity
  exact (h1.2.2.2.2.2.2 _ hnonneg).mp (hadv a select hfast hsel advice hadvLen)

end OMA.R_tcs500_6548_chosen_ciphertext_security_from_ordinary_R1
