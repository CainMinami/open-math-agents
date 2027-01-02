import OMAStatements.S_e_3mfd_homeo_np
import Mathlib

/-!
# Encoding injectivity, length formulas, and homeomorphism equivalence for `e-3mfd-homeo-np`

Reduction `e-3mfd-homeo-np.R1` of `OMA.S_e_3mfd_homeo_np.main`.
- `H1`: injectivity of `pack`, exact length formulas `(pack x).length = 2 * x.length + 1` and
  `(fixedBits w v).length = w`, and reflexivity/symmetry of `Realization` homeomorphism.
- `H2`: the open NP-membership statement with `(pack (encode T) ++ pack (encode U)).length`
  expanded to `2 * (encode T).length + 2 * (encode U).length + 2`.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_e_3mfd_homeo_np_R1

open OMA.S_e_3mfd_homeo_np

/-- Structural properties of `pack`, `fixedBits`, and `Realization` homeomorphism. -/
def H1 : Prop :=
  (∀ x y : List Bool, pack x = pack y → x = y) ∧
  (∀ x : List Bool, (pack x).length = 2 * x.length + 1) ∧
  (∀ w v : ℕ, (fixedBits w v).length = w) ∧
  (∀ T : Triangulation, Nonempty (Realization T ≃ₜ Realization T)) ∧
  (∀ T U : Triangulation,
    Nonempty (Realization T ≃ₜ Realization U) → Nonempty (Realization U ≃ₜ Realization T))

/-- Open NP membership of 3-manifold homeomorphism with expanded input length. -/
def H2 : Prop :=
  ∃ (V : List Bool → Bool) (c k : ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool V) ∧
    ∀ T U : Triangulation, IsMfd3 T → IsMfd3 U →
      (Nonempty (Realization T ≃ₜ Realization U) ↔
        ∃ w : List Bool,
          w.length ≤ (c + 1) * (2 * (encode T).length + 2 * (encode U).length + 2 + 1) ^ k ∧
            V (pack (encode T) ++ pack (encode U) ++ pack w) = true)

theorem main : H1 → H2 → type_of% @OMA.S_e_3mfd_homeo_np.main := by
  intro h1 h2
  obtain ⟨V, c, k, hcomp, hiff⟩ := h2
  refine ⟨V, c, k, hcomp, fun T U hT hU => ?_⟩
  have hlen : (pack (encode T) ++ pack (encode U)).length =
      2 * (encode T).length + 2 * (encode U).length + 2 := by
    rw [List.length_append, h1.2.1, h1.2.1]; omega
  rw [hlen]
  exact hiff T U hT hU

theorem necessary (h1 : H1) (h : type_of% @OMA.S_e_3mfd_homeo_np.main) : H2 := by
  obtain ⟨V, c, k, hcomp, hiff⟩ := h
  refine ⟨V, c, k, hcomp, fun T U hT hU => ?_⟩
  have hlen : (pack (encode T) ++ pack (encode U)).length =
      2 * (encode T).length + 2 * (encode U).length + 2 := by
    rw [List.length_append, h1.2.1, h1.2.1]; omega
  rw [← hlen]
  exact hiff T U hT hU

end OMA.R_e_3mfd_homeo_np_R1
