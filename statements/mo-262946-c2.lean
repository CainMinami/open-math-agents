-- corrects: mo-262946
import Mathlib

/-!
EGA 0_IV 20.5.4 中的基变换取 B' = A' ⊗[A] B，两个张量积都将标量放在左侧。
对 A 线性的 d 扩张标量后，纯张量 a' ⊗ b 映到 a' ⊗ d b，
再把值域识别为 B' ⊗[B] Ω[B⁄A]。这里无需假定 d 是 B 线性的。
-/
namespace OMA.S_mo_262946_c2

open scoped TensorProduct


theorem main : ∀ (A B A' : Type) [CommRing A] [CommRing B] [CommRing A']
    [Algebra A B] [Algebra A A'],
    letI := Algebra.TensorProduct.rightAlgebra (R := A) (A := A') (B := B)
    ∃! d : Derivation A' (A' ⊗[A] B) ((A' ⊗[A] B) ⊗[B] Ω[B⁄A]),
      ∀ (a : A') (b : B), d (a ⊗ₜ[A] b) =
        algebraMap A' (A' ⊗[A] B) a ⊗ₜ[B] KaehlerDifferential.D A B b := by sorry

end OMA.S_mo_262946_c2
