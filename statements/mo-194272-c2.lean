-- corrects: mo-194272
import Mathlib

/-!
MathOverflow 194272. The volume of the union of the disjoint bounded
open chambers is their total volume. A chamber is the intersection of
the strict half-spaces containing its point. The limiting test uses only
the initial walls and φ, with no reference to stages or their volumes.
Surjective listings allow repetitions, including in dimension one.
-/
namespace OMA.S_mo_194272_c2
open MeasureTheory Filter Topology
noncomputable section
abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Wall (n : ℕ) := (Space n →L[ℝ] ℝ) × ℝ
abbrev Primitive (n : ℕ) := {v : Fin n → ℤ // Finset.univ.gcd (fun i => (v i).natAbs) = 1}

variable {n : ℕ}

def added (φ : Space n → ℚ) (v : Primitive n) : Wall n :=
  (∑ i, (v.val i : ℝ) • (ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ),
   (φ (fun i => (v.val i : ℝ)) : ℝ))

def stage (H : Set (Wall n)) (φ : Space n → ℚ) (e : ℕ → Primitive n) (k : ℕ) :=
  H ∪ (added φ ∘ e) '' Set.Iio k

def value (w : Wall n) (x : Space n) := w.1 x + w.2

def chamber (A : Set (Wall n)) (x : Space n) : Set (Space n) :=
  {y | ∀ w ∈ A, 0 < value w x * value w y}

def total (A : Set (Wall n)) : ENNReal :=
  volume {x | x ∈ chamber A x ∧ Bornology.IsBounded (chamber A x)}

/-- Every unit ray from x points strictly across some wall. -/
def blocked (A : Set (Wall n)) : Set (Space n) :=
  {x | ∀ d : Space n, ‖d‖ = 1 → ∃ w ∈ A, value w x * w.1 d < 0}

theorem main : ∀ {n : ℕ} (H : Set (Wall n)) (hf : H.Finite) (hp : ∀ w ∈ H, w.1 ≠ 0)
    (φ : Space n → ℚ) (e : ℕ → Primitive n) (he : Function.Surjective e),
    let V := fun k => total (stage H φ e k)
    let L := volume (blocked (H ∪ Set.range (added φ)))
    (∀ k, V k ≠ ⊤) ∧ Monotone V ∧ Tendsto V atTop (𝓝 L) ∧
      ((∃ r : ℝ, Tendsto (fun k => (V k).toReal) atTop (𝓝 r)) ↔ L ≠ ⊤) := by sorry
end
end OMA.S_mo_194272_c2
