-- corrects: arxiv-2501.15978
import Mathlib

/-!
Reconfiguration of square-tiled surfaces, https://arxiv.org/abs/2501.15978
(Vincent Delecroix, Clément Legrand-Duchesne).
Credit: @pankajarm

Abelian square-tiled surfaces with n squares are modelled as pairs (r, u) of permutations of the squares
(right and upper neighbour); the singularities are read off the cycle type of the commutator r⁻¹u⁻¹ru.
A move shears one horizontal row or cylinder, i.e. an r-invariant set T of squares, by any power k
(u becomes u·ρ^k with ρ = r on T and the identity off T), or shears a vertical one in the same way.
Proved: any sequence of moves keeps the cycle type of the commutator, so each connected component of the
reconfiguration graph lies in a single stratum. This is a partial answer to the easy direction only: the
finer invariants separating components of a stratum (hyperellipticity, spin), the converse (connectivity),
and the quadratic (involution-triple) model of the source are not covered.
-/

namespace OMA.S_arxiv_2501_15978_c2

open Equiv

/-- The permutation acting as `r` on the `r`-invariant set `T` and as the identity elsewhere. -/
def rowShift {n : ℕ} (r : Perm (Fin n)) (T : Finset (Fin n)) (h : ∀ x, r x ∈ T ↔ x ∈ T) :
    Perm (Fin n) :=
  Perm.ofSubtype (r.subtypePerm h)

/-- One elementary move: a horizontal or a vertical shear by a power `k`. -/
def Move {n : ℕ} (s t : Perm (Fin n) × Perm (Fin n)) : Prop :=
  (∃ (T : Finset (Fin n)) (h : ∀ x, s.1 x ∈ T ↔ x ∈ T) (k : ℤ),
      t = (s.1, s.2 * rowShift s.1 T h ^ k)) ∨
  (∃ (T : Finset (Fin n)) (h : ∀ x, s.2 x ∈ T ↔ x ∈ T) (k : ℤ),
      t = (s.1 * rowShift s.2 T h ^ k, s.2))

/-- The commutator `r⁻¹ u⁻¹ r u`, whose cycle type encodes the stratum. -/
def comm2 {n : ℕ} (s : Perm (Fin n) × Perm (Fin n)) : Perm (Fin n) := s.1⁻¹ * s.2⁻¹ * s.1 * s.2

theorem main : ∀ (n : ℕ) (s t : Perm (Fin n) × Perm (Fin n)),
    Relation.ReflTransGen Move s t → (comm2 t).cycleType = (comm2 s).cycleType := by sorry

end OMA.S_arxiv_2501_15978_c2
