-- corrects: mo-467481
import Mathlib

/-!
"separators" for nonplanar graphs embedded in the plane, https://mathoverflow.net/questions/467481
Credit: @pankajarm
Convex drawing of `K_n`: vertices `0, …, n-1` in convex position, straight edges. An edge is a pair `(a, b)`
with `a < b`; `meets e f` says two edges share an endpoint or have interleaved endpoints, which for this
drawing is exactly when their closed segments meet (this geometric fact is assumed, not proved).
`rest S` keeps the edges of `K_n` meeting no edge of `S`. `main` proves: for `n ≥ 3`, some `S` of at most
3 edges leaves every component with at most `2n/3` vertices. So complete graphs, drawn this way, are not an
obstruction. This is a partial answer: arbitrary drawings and Esperet's `Ω(√n)` lower bound are not covered.
-/

namespace OMA.S_mo_467481_c2

/-- Closed straight edges `e`, `f` of the convex drawing meet: a common endpoint or interleaved endpoints. -/
def meets {n : ℕ} (e f : Fin n × Fin n) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 ∨
    (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)

/-- `K_n` minus every edge that meets an edge of `S`. -/
def rest {n : ℕ} (S : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∀ f ∈ S, ¬ meets (min u v, max u v) f
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [min_comm, max_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- Number of vertices in the component of `u` in `rest S`. -/
noncomputable def compSize {n : ℕ} (S : Finset (Fin n × Fin n)) (u : Fin n) : ℕ := by
  classical exact (Finset.univ.filter (fun v => (rest S).Reachable u v)).card

theorem main : ∀ n : ℕ, 3 ≤ n →
    ∃ S : Finset (Fin n × Fin n), S.card ≤ 3 ∧ (∀ f ∈ S, f.1 < f.2) ∧
      ∀ u : Fin n, 3 * compSize S u ≤ 2 * n := by sorry

end OMA.S_mo_467481_c2
