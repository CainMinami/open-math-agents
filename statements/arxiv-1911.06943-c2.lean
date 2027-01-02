-- corrects: arxiv-1911.06943
import Mathlib

/-!
# Deterministic structure of the pure p-spin energy and the normalized overlap

Source: D. Gamarnik and A. Jagannath, "The overlap gap property and approximate message passing
algorithms for p-spin models", https://arxiv.org/abs/1911.06943 (the energy, the interpolation
path and the overlap of Definition 3.1). Model of the former edition by @remuonageru.
Credit: @pankajarm

This is a background result; the overlap gap property itself (the site question, for near
ground states on the cube or for pure states) is not covered. For a disorder tensor A and
spins u, v in ℝ^N, `main` proves: (1) the normalized overlap |⟨u, v⟩| / (‖u‖ ‖v‖) lies in [0, 1];
(2) along the interpolation path √(1-t) A + √t B the energy is √(1-t) H_A(u) + √t H_B(u);
(3) H_A(c u) = c^p H_A(u); (4) on the binary cube ⟨u, u⟩ = N, so there the overlap is
|⟨u, v⟩| / N.
-/

namespace OMA.S_arxiv_1911_06943_c2

abbrev Spin (N : ℕ) := Fin N → ℝ
abbrev Tensor (N p : ℕ) := (Fin p → Fin N) → ℝ

def binaryCube (N : ℕ) : Set (Spin N) := {u | ∀ i, u i = -1 ∨ u i = 1}

/-- The pure p-spin energy ∑_i A_i u_(i 1) ⋯ u_(i p). -/
def energy {N p : ℕ} (A : Tensor N p) (u : Spin N) : ℝ :=
  ∑ i : Fin p → Fin N, A i * ∏ j : Fin p, u (i j)

/-- The interpolation path between two disorder tensors. -/
noncomputable def interpolate {N p : ℕ} (A B : Tensor N p) (t : ℝ) : Tensor N p :=
  fun i => Real.sqrt (1 - t) * A i + Real.sqrt t * B i

def dot {N : ℕ} (u v : Spin N) : ℝ := ∑ i, u i * v i

/-- The Euclidean normalized overlap. -/
noncomputable def overlap {N : ℕ} (u v : Spin N) : ℝ :=
  |dot u v| / (Real.sqrt (dot u u) * Real.sqrt (dot v v))

theorem main :
    (∀ (N : ℕ) (u v : Spin N), overlap u v ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ (N p : ℕ) (A B : Tensor N p) (t : ℝ) (u : Spin N),
      energy (interpolate A B t) u = Real.sqrt (1 - t) * energy A u + Real.sqrt t * energy B u) ∧
    (∀ (N p : ℕ) (A : Tensor N p) (c : ℝ) (u : Spin N),
      energy A (c • u) = c ^ p * energy A u) ∧
    (∀ (N : ℕ) (u : Spin N), u ∈ binaryCube N → dot u u = N) := by
  sorry

end OMA.S_arxiv_1911_06943_c2
