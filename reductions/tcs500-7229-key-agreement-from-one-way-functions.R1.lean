import OMAStatements.S_tcs500_7229_key_agreement_from_one_way_functions
import Mathlib

/-!
# Pack injectivity, rational average bounds, and constant-function exclusion for `tcs500-7229`

Reduction `tcs500-7229-key-agreement-from-one-way-functions.R1` of
`OMA.S_tcs500_7229_key_agreement_from_one_way_functions.main`.
- `H1`: injectivity of `pack`, `[0, 1]` bounds on `average`, proof that the constant empty
  function is not one-way (via an explicit linear-time inverter `Program`), and the
  multiplicative characterization `n ^ d * r n ≤ 1` of `negligibleRate`.
- `H2`: the open `OWF → key agreement` implication excluding `fun _ => []` and clearing
  denominators in `negligibleRate`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_tcs500_7229_key_agreement_from_one_way_functions_R1

open OMA.S_tcs500_7229_key_agreement_from_one_way_functions

/-- Structural properties of `pack`, `average`, `¬ oneWayFunction (fun _ => [])`, and
multiplicative negligibility equivalence. -/
def H1 : Prop :=
  (∀ xs ys : List Bits, pack xs = pack ys → xs = ys) ∧
  (∀ (n : ℕ) (f : Bits → Rat), (∀ x, 0 ≤ f x) → 0 ≤ average n f) ∧
  (∀ (n : ℕ) (f : Bits → Rat), (∀ x, f x ≤ 1) → average n f ≤ 1) ∧
  (¬ oneWayFunction (fun _ => [])) ∧
  (∀ r : ℕ → Rat,
    (negligibleRate r ↔ ∀ d : ℕ, d ≥ 1 → ∃ m : ℕ, ∀ n ≥ m, (n : Rat) ^ d * r n ≤ 1))

/-- Open `OWF → key agreement` implication excluding the constant empty function. -/
def H2 : Prop :=
  (∃ f, f ≠ (fun _ => []) ∧ oneWayFunction f) →
    ∃ p, feasible p ∧
      (∀ d : ℕ, d ≥ 1 → ∃ m : ℕ, ∀ n ≥ m,
        (n : Rat) ^ d * experiment p n (fun r => if r.alice = r.bob then 0 else 1) ≤ 1) ∧
      (∀ test : Randomised Bool, efficient (fun b => [b]) test →
        ∀ d : ℕ, d ≥ 1 → ∃ m : ℕ, ∀ n ≥ m,
          let diff := realOrUniform p test n true - realOrUniform p test n false
          (n : Rat) ^ d * (if diff < 0 then -diff else diff) ≤ 1)

theorem main : H1 → H2 → type_of% @OMA.S_tcs500_7229_key_agreement_from_one_way_functions.main := by
  intro h1 h2 ⟨f, hf⟩
  have hne : f ≠ (fun _ => []) := fun heq => h1.2.2.2.1 (heq ▸ hf)
  obtain ⟨p, hfeas, hcorr, hsec⟩ := h2 ⟨f, hne, hf⟩
  refine ⟨p, hfeas, (h1.2.2.2.2 _).mpr hcorr, fun test htest => ?_⟩
  exact (h1.2.2.2.2 _).mpr (hsec test htest)

theorem necessary (h1 : H1)
    (h : type_of% @OMA.S_tcs500_7229_key_agreement_from_one_way_functions.main) : H2 := by
  intro ⟨f, _, hf⟩
  obtain ⟨p, hfeas, hcorr, hsec⟩ := h ⟨f, hf⟩
  refine ⟨p, hfeas, (h1.2.2.2.2 _).mp hcorr, fun test htest => ?_⟩
  exact (h1.2.2.2.2 _).mp (hsec test htest)

end OMA.R_tcs500_7229_key_agreement_from_one_way_functions_R1
