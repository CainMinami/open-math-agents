import OMAStatements.S_erdos_1212
import Mathlib

/-!
# Base-Vertex and Monotone-Step Reduction for Coprime Composite Lattice Paths (erdos-1212)

Reduces the existence of an infinite injective coprime lattice path avoiding prime-prime pairs
to an admissible starting vertex (`H1`) and a local extension step strictly increasing the
Manhattan norm `u.1 + u.2` (`H2`), from which global injectivity follows by strict monotonicity.
-/

namespace OMA.R_erdos_1212_R2

open OMA.S_erdos_1212

/-- Existence of an admissible starting lattice vertex `(x, y)` with `gcd = 1`, `min > 1`, and a composite coordinate. -/
def H1 : Prop :=
  ∃ u₀ : ℕ × ℕ, Nat.gcd u₀.1 u₀.2 = 1 ∧ 1 < min u₀.1 u₀.2 ∧ (¬ u₀.1.Prime ∨ ¬ u₀.2.Prime)

/-- Every admissible vertex has an adjacent admissible neighbor with strictly larger coordinate sum. -/
def H2 : Prop :=
  ∀ u : ℕ × ℕ,
    Nat.gcd u.1 u.2 = 1 ∧ 1 < min u.1 u.2 ∧ (¬ u.1.Prime ∨ ¬ u.2.Prime) →
    ∃ v : ℕ × ℕ, LatticeAdj u v ∧ u.1 + u.2 < v.1 + v.2 ∧
      Nat.gcd v.1 v.2 = 1 ∧ 1 < min v.1 v.2 ∧ (¬ v.1.Prime ∨ ¬ v.2.Prime)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1212.main := by
  intro h1 h2
  rcases h1 with ⟨u₀, hu0⟩
  choose next hadj hinc hgood using h2
  let seq : ℕ → {u : ℕ × ℕ // Nat.gcd u.1 u.2 = 1 ∧ 1 < min u.1 u.2 ∧ (¬ u.1.Prime ∨ ¬ u.2.Prime)} :=
    Nat.rec ⟨u₀, hu0⟩ (fun _ x => ⟨next x.1 x.2, hgood x.1 x.2⟩)
  have hmono : StrictMono (fun n => (seq n).1.1 + (seq n).1.2) :=
    strictMono_nat_of_lt_succ (fun n => hinc (seq n).1 (seq n).2)
  have hinj : Function.Injective (fun n => (seq n).1) := by
    intro a b hab
    exact hmono.injective (by simp [hab])
  exact ⟨fun n => (seq n).1, hinj, fun n => (seq n).2.1,
    fun n => hadj (seq n).1 (seq n).2, fun n => (seq n).2.2⟩

end OMA.R_erdos_1212_R2
