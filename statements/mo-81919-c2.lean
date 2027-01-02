-- corrects: mo-81919
import Mathlib

/-!
Can you randomly sample graphs with quadratic growth?, https://mathoverflow.net/questions/81919
Credit: @pankajarm
Partial answer: necessary conditions that a generator of the balls must respect. The class consists of the connected graphs with exactly `4n`
vertices at distance `n` from every vertex, for all `n ≥ 1`; the square grid on `ℤ × ℤ` belongs to it. For every graph in the class, vertex `v`
and `n ≥ 1`: the edges between the spheres of radii `n-1, n`, twice the edges inside the sphere of radius `n`, and the edges between
the spheres of radii `n, n+1` add up to `16n`; between the radii `n, n+1` there are at least `4(n+1)` and at most `12n` edges; inside the sphere of radius `n`
there are at most `4n-2`. For `n = 2` this is the bound 6 that appears in an answer by G. Paseman.
No sampling procedure is given, and it is not claimed that these conditions are sufficient.
-/

namespace OMA.S_mo_81919_c2

/-- Connected, with exactly `4n` vertices at distance `n` from every vertex, for every `n ≥ 1`. -/
def InClass {V : Type} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ (v : V) (n : ℕ), 1 ≤ n → {w | G.dist v w = n}.ncard = 4 * n

/-- The number of edges with both ends at distance `n` from `v`. -/
noncomputable def inside {V : Type} (G : SimpleGraph V) (v : V) (n : ℕ) : ℕ :=
  (G.induce {w | G.dist v w = n}).edgeSet.ncard

/-- The number of edges from distance `n` to distance `n + 1`, each listed once as (inner end, outer end). -/
noncomputable def outward {V : Type} (G : SimpleGraph V) (v : V) (n : ℕ) : ℕ :=
  {p : V × V | G.Adj p.1 p.2 ∧ G.dist v p.1 = n ∧ G.dist v p.2 = n + 1}.ncard

/-- The square grid: two points are adjacent when they differ by a unit step in one coordinate. -/
def grid : SimpleGraph (ℤ × ℤ) where
  Adj u v := |u.1 - v.1| + |u.2 - v.2| = 1
  symm := ⟨fun u v h => by rw [abs_sub_comm v.1, abs_sub_comm v.2]; exact h⟩
  loopless := ⟨fun u h => by simp at h⟩

theorem main : InClass grid ∧
    ∀ (V : Type) (G : SimpleGraph V), InClass G → ∀ (v : V) (n : ℕ), 1 ≤ n →
      outward G v (n - 1) + 2 * inside G v n + outward G v n = 16 * n ∧
      4 * (n + 1) ≤ outward G v n ∧ outward G v n ≤ 12 * n ∧ inside G v n ≤ 4 * n - 2 := by sorry

end OMA.S_mo_81919_c2
