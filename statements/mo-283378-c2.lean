-- corrects: mo-283378
import Mathlib

/-!
MathOverflow 283378. We classify the theories with uniform parameter-free
definitions on finite models by the action of component automorphisms in
ultraproducts. Equality of complete types over the empty set must imply
membership in the same orbit under these internal automorphisms.
-/
namespace OMA.S_mo_283378_c2
open FirstOrder FirstOrder.Language Filter

theorem main : ∀ (L : FirstOrder.Language.{0,0}) (T : L.Theory),
  (∀ n : ℕ, ∃ s : ℕ, ∃ f : Fin s → L.Formula (Fin n),
    ∀ (M : Type) [Finite M] [Nonempty M] [L.Structure M] [T.Model M]
      (p : L.Formula (Fin n)), ∃ i, ∀ x : Fin n → M, (f i).Realize x ↔ p.Realize x) ↔
  (∀ (n : ℕ) (I : Type) (U : Ultrafilter I) (M : I → Type)
    [∀ i, Finite (M i)] [∀ i, Nonempty (M i)] [∀ i, L.Structure (M i)]
    [∀ i, T.Model (M i)] (x y : ∀ i, Fin n → M i),
    (∀ p : L.Formula (Fin n),
      p.Realize (fun j => ((fun i => x i j) : (U : Filter I).Product M)) ↔
      p.Realize (fun j => ((fun i => y i j) : (U : Filter I).Product M))) →
    ∀ᶠ i in U, ∃ e : M i ≃[L] M i, e ∘ x i = y i) := by sorry

end OMA.S_mo_283378_c2
