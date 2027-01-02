-- corrects: mo-396173
import Mathlib

/-!
planar linkage isomorphic to an exotic sphere, https://mathoverflow.net/questions/396173
Credit: @pankajarm
Background result: no linkage with at least one bar has a simply connected component in its moduli space, either as the
question defines that space (all configurations) or with one end v of a bar pinned; so no component is an exotic sphere,
or any sphere of dimension at least 2. Clause 1 shows what has to change: with v pinned at 0, the space is Circle × R, where R
is the space in which a whole bar {v, u} is pinned, so a linkage for an exotic sphere must be sought with a bar pinned
(equivalently, modulo rotations). The plane is ℂ with its usual distance. An explicit linkage for an exotic sphere
is not given here, and the simple connectedness of spheres is quoted, not proved. The earlier version treated only
compactness, which fails because of translations; the obstruction here comes from rotations and survives pinning such a vertex.
-/

namespace OMA.S_mo_396173_c2

/-- All configurations of the linkage (G, w) in the plane ℂ. -/
abbrev Config {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) : Type :=
  {p : Fin n → ℂ // ∀ i j, G.Adj i j → ‖p i - p j‖ ^ 2 = w s(i, j) ^ 2}

/-- Configurations with the vertex v at the origin. -/
abbrev Pinned {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (v : Fin n) : Type :=
  {p : Config G w // p.1 v = 0}

/-- Configurations with v at the origin and u at the point w(vu) of the positive real axis. -/
abbrev BarPinned {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (v u : Fin n) : Type :=
  {p : Config G w // p.1 v = 0 ∧ p.1 u = (w s(v, u) : ℂ)}

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), (∀ e ∈ G.edgeSet, 0 < w e) →
    ∀ v u : Fin n, G.Adj v u →
    (∃ h : Pinned G w v ≃ₜ Circle × BarPinned G w v u,
      ∀ p i, p.1.1 i = ((h p).1 : ℂ) * (h p).2.1.1 i) ∧
    (∀ (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y],
      (∀ p : Config G w, IsEmpty (Y ≃ₜ connectedComponent p)) ∧
      (∀ p : Pinned G w v, IsEmpty (Y ≃ₜ connectedComponent p))) := by sorry

end OMA.S_mo_396173_c2
