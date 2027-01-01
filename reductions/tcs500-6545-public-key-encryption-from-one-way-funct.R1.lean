import OMAStatements.S_tcs500_6545_public_key_encryption_from_one_way_funct
import Mathlib

/-!
# Pack injectivity, uniform mean bounds, and constant-function exclusion for `tcs500-6545`

Reduction `tcs500-6545-public-key-encryption-from-one-way-funct.R1` of
`OMA.S_tcs500_6545_public_key_encryption_from_one_way_funct.main`.
- `H1`: injectivity of `pack`, `[0, 1]` bounds on `uniformMean`, proof that the constant empty
  function is not one-way (via an explicit linear-time inverter `Program`), and the
  multiplicative characterization `n ^ k * a n ≤ 1` of `negligible`.
- `H2`: the open `OWF → PKE` implication excluding `fun _ => []` and clearing denominators in
  `negligible`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_tcs500_6545_public_key_encryption_from_one_way_funct_R1

open OMA.S_tcs500_6545_public_key_encryption_from_one_way_funct

/-- Structural properties of `pack`, `uniformMean`, `¬ oneWay (fun _ => [])`, and
multiplicative negligibility equivalence. -/
def H1 : Prop :=
  (∀ xs ys : List Bits, pack xs = pack ys → xs = ys) ∧
  (∀ (k : ℕ) (f : Bits → ℝ), (∀ x, 0 ≤ f x) → 0 ≤ uniformMean k f) ∧
  (∀ (k : ℕ) (f : Bits → ℝ), (∀ x, f x ≤ 1) → uniformMean k f ≤ 1) ∧
  (¬ oneWay (fun _ => [])) ∧
  (∀ a : ℕ → ℝ,
    (negligible a ↔ ∀ k : ℕ, 1 ≤ k → ∃ cutoff : ℕ, ∀ n ≥ cutoff, (n : ℝ) ^ k * a n ≤ 1))

/-- Open `OWF → PKE` implication excluding the constant empty function. -/
def H2 : Prop :=
  (∃ f, f ≠ (fun _ => []) ∧ oneWay f) →
    ∃ s,
      feasible s.generate ones (fun pair => pack [pair.1, pair.2]) ∧
      feasible s.encrypt encodePlain id ∧
      (∃ f, polynomialTime f ∧ ∀ x, f (encodeCipher x) = (s.decrypt x).toList) ∧
      (∀ b, ∀ k : ℕ, 1 ≤ k → ∃ cutoff : ℕ, ∀ n ≥ cutoff,
        (n : ℝ) ^ k * experiment s n b (fun _ sk c => if s.decrypt (n, sk, c) = some b then 0 else 1) ≤ 1) ∧
      ∀ d : Draw Bits Bool, feasible d id (fun bit => [bit]) →
        ∀ a, uniformAdvice a → ∀ k : ℕ, 1 ≤ k → ∃ cutoff : ℕ, ∀ n ≥ cutoff,
          (n : ℝ) ^ k * |acceptance s d a n true - acceptance s d a n false| ≤ 1

theorem main : H1 → H2 → type_of% @OMA.S_tcs500_6545_public_key_encryption_from_one_way_funct.main := by
  intro h1 h2 ⟨f, hf⟩
  have hne : f ≠ (fun _ => []) := fun heq => h1.2.2.2.1 (heq ▸ hf)
  obtain ⟨s, hg, he, hd, hcorr, hind⟩ := h2 ⟨f, hne, hf⟩
  exact ⟨s, hg, he, hd, fun b => (h1.2.2.2.2 _).mpr (hcorr b),
    fun d hfd a ha => (h1.2.2.2.2 _).mpr (hind d hfd a ha)⟩

theorem necessary (h1 : H1)
    (h : type_of% @OMA.S_tcs500_6545_public_key_encryption_from_one_way_funct.main) : H2 := by
  intro ⟨f, _, hf⟩
  obtain ⟨s, hg, he, hd, hcorr, hind⟩ := h ⟨f, hf⟩
  exact ⟨s, hg, he, hd, fun b => (h1.2.2.2.2 _).mp (hcorr b),
    fun d hfd a ha => (h1.2.2.2.2 _).mp (hind d hfd a ha)⟩

end OMA.R_tcs500_6545_public_key_encryption_from_one_way_funct_R1
