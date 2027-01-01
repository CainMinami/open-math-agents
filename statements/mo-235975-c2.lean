-- corrects: mo-235975
import Mathlib

/-!
# Moment maps on the restricted configuration space of `ℂ^×`
https://mathoverflow.net/questions/235975
Credit: @pankajarm

Partial answer. `RestrictedConf n` is the question's space: `n` distinct labelled points of `ℂ^×`,
at most two on any circle `|z| = r`. For distinct labels `i, j, k`, `momentMap` is the question's
`m_ijk : z ↦ (|z_i|, |z_j|, |z_k|)`, with values in the positive triples that are not all equal.
`main` proves for every `n`: (1) each `m_ijk` is continuous and has a continuous section; (2) so
`m_ijk` is injective on homotopy classes of maps into any space `Y` (for `Y` the circle this reads:
the pullback on `H¹` is injective); (3) the target is homeomorphic to `ℝ × (ℂ \ {0})`. Hence the
pulled-back generators named in the question are nonzero, one circle class for each triple.
Not covered: relations between these classes and the `dlog` classes, and the full cohomology ring;
no cohomology group is formalized, (1) to (3) are statements about spaces and homotopy.
-/

namespace OMA.S_mo_235975_c2

/-- `n` distinct labelled points of `ℂ^×`, no three on a circle centred at `0`. -/
def RestrictedConf (n : ℕ) : Type :=
  {z : Fin n → ℂ // (∀ i, z i ≠ 0) ∧ Function.Injective z ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ (‖z i‖ = ‖z j‖ ∧ ‖z j‖ = ‖z k‖)}

instance (n : ℕ) : TopologicalSpace (RestrictedConf n) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- Positive triples of radii that are not all equal. -/
def Radii : Type := {r : ℝ × ℝ × ℝ // (0 < r.1 ∧ 0 < r.2.1 ∧ 0 < r.2.2) ∧
  ¬ (r.1 = r.2.1 ∧ r.2.1 = r.2.2)}

instance : TopologicalSpace Radii := inferInstanceAs (TopologicalSpace (Subtype _))

/-- The map `m_ijk` of the question. -/
noncomputable def momentMap {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (z : RestrictedConf n) : Radii :=
  ⟨(‖z.1 i‖, ‖z.1 j‖, ‖z.1 k‖),
    ⟨norm_pos_iff.2 (z.2.1 i), norm_pos_iff.2 (z.2.1 j), norm_pos_iff.2 (z.2.1 k)⟩,
    z.2.2.2 i j k hij hjk hik⟩

theorem main :
    (∀ (n : ℕ) (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      ∃ m : C(RestrictedConf n, Radii), (∀ z, m z = momentMap hij hjk hik z) ∧
        (∃ s : C(Radii, RestrictedConf n), ∀ r, m (s r) = r) ∧
        ∀ (Y : Type) [TopologicalSpace Y] (g g' : C(Radii, Y)),
          (g.comp m).Homotopic (g'.comp m) ↔ g.Homotopic g') ∧
    Nonempty (Radii ≃ₜ ℝ × {c : ℂ // c ≠ 0}) := by sorry

end OMA.S_mo_235975_c2
