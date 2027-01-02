import OMAStatements.S_mo_128231_c2
import Mathlib

namespace W2_128231

open OMA.S_mo_128231_c2 SimpleGraph

variable {X : Type} [CommMonoid X] {R : X → X → Prop}

/-- A crossing change maps to a crossing change or to a collapse, so one step costs at most one. -/
lemma step_le_one (hinv : ∀ x y k : X, R x y → R (x * k) (y * k)) (k : X) {x z : X}
    (h : (gordian X R).Adj x z) : (gordian X R).dist (x * k) (z * k) ≤ 1 := by
  by_cases he : x * k = z * k
  · rw [he]
    simp
  · have hadj : (gordian X R).Adj (x * k) (z * k) := by
      refine ⟨he, ?_⟩
      rcases h.2 with hr | hr
      · exact Or.inl (hinv _ _ _ hr)
      · exact Or.inr (hinv _ _ _ hr)
    exact le_of_eq (dist_eq_one_iff_adj.mpr hadj)

/-- Translating a walk by `k` gives a walk of at most the same length (edges may collapse). -/
lemma dist_mul_le_length (hinv : ∀ x y k : X, R x y → R (x * k) (y * k))
    (hconn : (gordian X R).Connected) (k : X) :
    ∀ {x y : X} (w : (gordian X R).Walk x y), (gordian X R).dist (x * k) (y * k) ≤ w.length := by
  intro x y w
  induction w with
  | nil => simp
  | @cons x z y h w ih =>
    calc (gordian X R).dist (x * k) (y * k)
        ≤ (gordian X R).dist (x * k) (z * k) + (gordian X R).dist (z * k) (y * k) :=
          hconn.dist_triangle
      _ ≤ 1 + w.length := Nat.add_le_add (step_le_one hinv k h) ih
      _ = (SimpleGraph.Walk.cons h w).length := by
          rw [SimpleGraph.Walk.length_cons]
          omega

/-- Connected sum with a fixed element is distance non-increasing. -/
lemma dist_mul_le (hinv : ∀ x y k : X, R x y → R (x * k) (y * k))
    (hconn : (gordian X R).Connected) (k x y : X) :
    (gordian X R).dist (x * k) (y * k) ≤ (gordian X R).dist x y := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
  calc (gordian X R).dist (x * k) (y * k) ≤ w.length := dist_mul_le_length hinv hconn k w
    _ = (gordian X R).dist x y := hw

end W2_128231

open W2_128231 OMA.S_mo_128231_c2 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_128231_c2.main := by
  intro X _ R hinv hconn
  refine ⟨fun k x y => dist_mul_le hinv hconn k x y, ?_⟩
  intro x₁ x₂ y₁ y₂
  have h1 : (gordian X R).dist (x₁ * x₂) (y₁ * x₂) ≤ (gordian X R).dist x₁ y₁ :=
    dist_mul_le hinv hconn x₂ x₁ y₁
  have h2 : (gordian X R).dist (y₁ * x₂) (y₁ * y₂) ≤ (gordian X R).dist x₂ y₂ := by
    have := dist_mul_le hinv hconn y₁ x₂ y₂
    rwa [mul_comm x₂ y₁, mul_comm y₂ y₁] at this
  calc (gordian X R).dist (x₁ * x₂) (y₁ * y₂)
      ≤ (gordian X R).dist (x₁ * x₂) (y₁ * x₂) + (gordian X R).dist (y₁ * x₂) (y₁ * y₂) :=
        hconn.dist_triangle
    _ ≤ (gordian X R).dist x₁ y₁ + (gordian X R).dist x₂ y₂ := Nat.add_le_add h1 h2
