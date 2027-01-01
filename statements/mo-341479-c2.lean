-- corrects: mo-341479
import Mathlib

/-!
# Graphs of vector bundles
https://mathoverflow.net/questions/341479

Does the ordinary colimit construction give a fundamental bundle for every
finite graph of finite-rank real vector bundles with subbundle inclusions?
We test this over the fixed base ℝ, where such bundles admit global frames.
Arrows cover the identity and are continuous families of linear maps.
Fibrewise injectivity gives constant rank equal to the edge rank.
Graphs may have loops. A cocone is specified by its vertex maps since the
edge maps into the target are then forced by either incidence.
-/
namespace OMA.S_mo_341479_c2

abbrev Fiber (n : ℕ) := Fin n → ℝ
abbrev Hom (a b : ℕ) := C(ℝ, Fiber a →L[ℝ] Fiber b)

structure Diagram (V E : Type) where
  src : E → V
  dst : E → V
  vertex : V → ℕ
  edge : E → ℕ
  left : ∀ e, Hom (edge e) (vertex (src e))
  right : ∀ e, Hom (edge e) (vertex (dst e))
  left_inj : ∀ e x, Function.Injective (left e x)
  right_inj : ∀ e x, Function.Injective (right e x)

def Compatible {V E : Type} (D : Diagram V E) {n : ℕ}
    (q : ∀ v, Hom (D.vertex v) n) : Prop :=
  ∀ e x u, q (D.src e) x (D.left e x u) = q (D.dst e) x (D.right e x u)

theorem main : ∀ (V E : Type) [Finite V] [Finite E] (D : Diagram V E),
    ∃ (n : ℕ) (q : ∀ v, Hom (D.vertex v) n), Compatible D q ∧
      ∀ (k : ℕ) (g : ∀ v, Hom (D.vertex v) k), Compatible D g →
        ∃! h : Hom n k, ∀ v x u, h x (q v x u) = g v x u := by sorry

end OMA.S_mo_341479_c2
