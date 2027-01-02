-- corrects: mo-393423
import Mathlib

/-!
# Quasifibrations and transfinite filtrations
https://mathoverflow.net/questions/393423

We realize the filtration by subspaces of its colimit, with X L = Y.
For a chain of closed embeddings the ordinary final topology is already
compactly generated and weak Hausdorff. Closed subspaces inherit CGWH.
The proof will only need the closed embedding part of closed cofibrations.
-/
namespace OMA.S_mo_393423_c2
open Set
abbrev I := unitInterval
abbrev D (n : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
def rim {n : ℕ} (x : D n) := ‖x.val‖ = 1
/-- Quasifibration over the subspace U: HELP for each fiber inclusion, using families of paths written in adjoint form. A disk in the homotopy fiber which is in the strict fiber on its boundary deforms rel boundary into the strict fiber. -/
def QuasiOn {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] (p : C(E,Y)) (U : Set Y) : Prop :=
  ∀ y ∈ U, ∀ (n : ℕ) (a : C(D n,E)) (b : C(D n × I,Y)),
    (∀ x t, b (x,t) ∈ U) → (∀ x, b (x,0) = p (a x)) → (∀ x, b (x,1) = y) →
    (∀ x, rim x → ∀ t, b (x,t) = y) →
    ∃ (A : C(D n × I,E)) (B : C((D n × I) × I,Y)),
      (∀ x s t, B ((x,s),t) ∈ U) ∧ (∀ x, A (x,0) = a x) ∧
      (∀ x t, B ((x,0),t) = b (x,t)) ∧ (∀ x s, B ((x,s),0) = p (A (x,s))) ∧
      (∀ x s, B ((x,s),1) = y) ∧ (∀ x t, B ((x,1),t) = y) ∧
      (∀ x, rim x → ∀ s, A (x,s) = a x ∧ ∀ t, B ((x,s),t) = y)

/-- Images of compact Hausdorff test spaces are closed. -/
def CGWH (Z : Type) [TopologicalSpace Z] : Prop :=
  CompactlyGeneratedSpace Z ∧
    ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (f : C(K,Z)), IsClosed (range f)

/-- Closed inclusion with the homotopy extension property. -/
def ClosedCofibration {Y : Type} [TopologicalSpace Y] (U V : Set Y) (h : U ⊆ V) : Prop :=
  IsClosed (Subtype.val ⁻¹' U : Set V) ∧
    ∀ (Z : Type) [TopologicalSpace Z] (_ : CGWH Z)
      (f : C(V,Z)) (H : C(U × I,Z)),
      (∀ x, H (x,0) = f (Set.inclusion h x)) →
      ∃ G : C(V × I,Z), (∀ x, G (x,0) = f x) ∧
        ∀ x t, G (Set.inclusion h x,t) = H (x,t)

/-- At each limit, including the endpoint, take the union with the final
topology. Values of X beyond L are immaterial. -/
def LimitStages {Y : Type} [TopologicalSpace Y] (L : Ordinal.{0})
    (X : Ordinal.{0} → Set Y) : Prop :=
  ∀ i ≤ L, Order.IsSuccLimit i →
    X i = ⋃ j < i, X j ∧
    ∀ S : Set Y, IsClosed (Subtype.val ⁻¹' S : Set (X i)) ↔
      ∀ j < i, IsClosed (Subtype.val ⁻¹' S : Set (X j))

theorem main : ∀ (E Y : Type) [TopologicalSpace E] [TopologicalSpace Y],
    CGWH E → CGWH Y → ∀ (p : C(E,Y)) (L : Ordinal.{0}), Order.IsSuccLimit L →
    ∀ (X : Ordinal.{0} → Set Y) (h : Monotone X), X L = univ →
    (∀ i < L, ClosedCofibration (X i) (X (Order.succ i))
      (h (Order.lt_succ i).le)) →
    LimitStages L X → (∀ i < L, QuasiOn p (X i)) → QuasiOn p univ := by sorry

end OMA.S_mo_393423_c2
