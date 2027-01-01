-- corrects: mo-261948
import Mathlib

/-!
原题 https://mathoverflow.net/questions/261948 要求从幂级数版本直接推出多项式版本。
这里要求给出具体的理想序嵌入作为下降证明的见证。对 A[[U]][[V]] 中总次数为 n
的部分令 U = 1、V = X。一个级数属于提升理想，当且仅当它的任意倍数的每个
这样的分量都属于原理想。二重幂级数环的 Noether 性可再用一次幂级数定理得到。
-/

namespace OMA.S_mo_261948_c2

open PowerSeries

noncomputable def slice {A : Type} [CommRing A] (n : ℕ) (f : PowerSeries (PowerSeries A)) :
    Polynomial A :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (coeff (n - i) (coeff i f)) * Polynomial.X ^ i

theorem main : ∀ (A : Type) [CommRing A], IsNoetherianRing (PowerSeries A) →
    (∃ e : Ideal (Polynomial A) ↪o Ideal (PowerSeries (PowerSeries A)),
      ∀ I f, f ∈ e I ↔ ∀ (g : PowerSeries (PowerSeries A)) (n : ℕ), slice n (g * f) ∈ I) ∧
    IsNoetherianRing (Polynomial A) := by sorry

end OMA.S_mo_261948_c2
