-- corrects: mo-255022
import Mathlib

/-!
MathOverflow 255022. In the coordinate Bethe ansatz, exchanging adjacent
spectral labels a,b multiplies the coefficient by S_{b,a}. The braid
relation compares two sequences of these weighted exchanges. Global
consistency means any two exchange histories give the same coefficient.
-/
namespace OMA.S_mo_255022_c2

noncomputable def D (p q x y : ℂ) := p + q*x*y - y
noncomputable def S (p q x y : ℂ) := -D p q y x / D p q x y

inductive History {n : ℕ} (p q : ℂ) (ξ : Fin n → ℂ) :
    List (Fin n) → List (Fin n) → ℂ → Prop
  | start (l) : History p q ξ l l 1
  | step {l u v a b w} :
      History p q ξ l (u ++ a :: b :: v) w →
      History p q ξ l (u ++ b :: a :: v) (w * S p q (ξ b) (ξ a))

theorem main : ∀ (n : ℕ) (p q : ℂ) (ξ : Fin n → ℂ),
    (∀ i j, i ≠ j → D p q (ξ i) (ξ j) ≠ 0) →
    (∀ (l r : List (Fin n)) (w w' : ℂ), l.Nodup →
      History p q ξ l r w → History p q ξ l r w' → w = w') ∧
    (∀ (u v : List (Fin n)) (a b c : Fin n),
      (u ++ a :: b :: c :: v).Nodup →
      let L := u ++ a :: b :: c :: v
      let R := u ++ c :: b :: a :: v
      let f := fun i j => S p q (ξ j) (ξ i)
      let left := f a b * f a c * f b c
      let right := f b c * f a c * f a b
      History p q ξ L R left ∧ History p q ξ L R right ∧ left = right) := by sorry

end OMA.S_mo_255022_c2
