-- corrects: mo-473827
import Mathlib

/-!
MathOverflow 473827 的辅助代数问题。取 A = Bₙ(1)，在所有 Bₙ(d) 上
构造右余作用。参数为 1 时得到 A 自身的双代数结构。
对 V 和 W 分别为 Bₙ(d) 和 A 的模，沿 Δ d 限制标量即得张量积上的作用。
-/
namespace OMA.S_mo_473827_c2
open scoped TensorProduct
variable (R : Type) [CommRing R] (n : ℕ)
abbrev F := FreeAlgebra R (Bool × Fin (n-1))
def s (i : Fin (n-1)) : F R n := FreeAlgebra.ι R (true,i)
def e (i : Fin (n-1)) : F R n := FreeAlgebra.ι R (false,i)
variable (d : R)
inductive Rel : F R n → F R n → Prop where
| inv i : Rel (s R n i * s R n i) 1
| sq i : Rel (e R n i * e R n i) (d • e R n i)
| se i : Rel (s R n i * e R n i) (e R n i)
| es i : Rel (e R n i * s R n i) (e R n i)
| far (a b : Bool) (i j : Fin (n-1)) (h : i.val+1 < j.val) : Rel (FreeAlgebra.ι R (a,i) * FreeAlgebra.ι R (b,j)) (FreeAlgebra.ι R (b,j) * FreeAlgebra.ι R (a,i))
| braid i j (h : Nat.dist i.val j.val = 1) : Rel (s R n i * s R n j * s R n i) (s R n j * s R n i * s R n j)
| sandwich i j (h : Nat.dist i.val j.val = 1) : Rel (e R n i * e R n j * e R n i) (e R n i)
| mix i j (h : Nat.dist i.val j.val = 1) : Rel (s R n i * e R n j * e R n i) (s R n j * e R n i)
| xim i j (h : Nat.dist i.val j.val = 1) : Rel (e R n i * e R n j * s R n i) (e R n i * s R n j)
abbrev B := RingQuot (Rel R n d)
abbrev q := RingQuot.mkAlgHom R (Rel R n d)

theorem main :
    ∃ (Δ : ∀ t : R, B R n t →ₐ[R] (B R n t ⊗[R] B R n 1))
      (ε : B R n 1 →ₐ[R] R),
    (∀ t x, Δ t (q R n t (FreeAlgebra.ι R x)) =
      q R n t (FreeAlgebra.ι R x) ⊗ₜ[R] q R n 1 (FreeAlgebra.ι R x)) ∧
    (∀ x, ε (q R n 1 (FreeAlgebra.ι R x)) = 1) ∧
    (∀ t, ((Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom.comp
      (Algebra.TensorProduct.map (Δ t) (AlgHom.id R _))).comp (Δ t) =
      (Algebra.TensorProduct.map (AlgHom.id R _) (Δ 1)).comp (Δ t)) ∧
    (∀ t, ((Algebra.TensorProduct.rid R R _).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R _) ε)).comp (Δ t) = AlgHom.id R _) ∧
    ((Algebra.TensorProduct.lid R _).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id R _))).comp (Δ 1) = AlgHom.id R _ := by sorry
end OMA.S_mo_473827_c2
