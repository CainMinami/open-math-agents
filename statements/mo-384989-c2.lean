-- corrects: mo-384989
import Mathlib

/-!
# 三次中心除代数的 Hermitian 合同轨道

原题 https://mathoverflow.net/questions/384989

固定一个对合稳定的三次子域 E/k 和一个与对合相容的 E-双线性投影的非零倍数 P。
零轨道单列。非零轨道用 E 中三个非零自伴元参数化，即用固定域 E^σ 中的
三个系数。这里 L = E^σ 是 k₀ 的三次扩域，每个系数可独立乘以 E/L 的非零范数。

取能由下列正交化得到的三元组。参数允许重复，任意两组三元组代表同一轨道的
充要条件只涉及 E 上的三元对角 Hermitian 型。σ 在 Lean 中记作 star。
-/

namespace OMA.S_mo_384989_c2

def Diagonal {k A : Type} [Field k] [DivisionRing A] [Algebra k A] [StarRing A]
    (E : Subalgebra k A) (P : A →ₗ[k] A) (h : A) (d : Fin 3 → A) : Prop :=
  (∀ i, d i ∈ E ∧ star (d i) = d i ∧ d i ≠ 0) ∧
    ∃ x : Fin 3 → A, ∀ i j, P (x i * h * star (x j)) = if i = j then d i else 0

def Matches {k A : Type} [Field k] [DivisionRing A] [Algebra k A] [StarRing A]
    (E : Subalgebra k A) (d e : Fin 3 → A) : Prop :=
  ∃ m : Fin 3 → Fin 3 → A, (∀ i j, m i j ∈ E) ∧
    ∀ i j, ∑ r, m i r * e r * star (m j r) = if i = j then d i else 0

theorem main : ∀ (k₀ k : Type) [Field k₀] [CharZero k₀] [Field k] [Algebra k₀ k],
    Module.finrank k₀ k = 2 →
    ∀ τ : k ≃ₐ[k₀] k, τ ≠ AlgEquiv.refl →
    ∀ (A : Type) [DivisionRing A] [Algebra k A] [Algebra.IsCentral k A] [StarRing A]
    [Algebra k₀ A] [IsScalarTower k₀ k A], Module.finrank k A = 9 →
    (∀ t : k, star (algebraMap k A t) = algebraMap k A (τ t)) →
    ∃ (E : Subalgebra k A) (L : Subalgebra k₀ A) (P : A →ₗ[k] A),
      Module.finrank k E = 3 ∧
      (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧
      (∀ x ∈ E, star x ∈ E) ∧ (∀ x ∈ E, x⁻¹ ∈ E) ∧
      Module.finrank k₀ L = 3 ∧ (∀ x, x ∈ L ↔ x ∈ E ∧ star x = x) ∧
      P 1 ≠ 0 ∧ (∀ z, P z ∈ E) ∧ (∀ z, P (star z) = star (P z)) ∧
      (∀ a ∈ E, ∀ b ∈ E, ∀ z, P (a * z * b) = a * P z * b) ∧
      (∀ h : A, (∃ g : Aˣ, (g : A) * h * star (g : A) = 0) ↔ h = 0) ∧
      (∀ h : A, star h = h → h ≠ 0 → ∃ d, Diagonal E P h d) ∧
      (∀ h d, Diagonal E P h d → ∀ r : Fin 3 → A, (∀ i, r i ∈ E ∧ r i ≠ 0) →
        Diagonal E P h (fun i => r i * d i * star (r i))) ∧
      ∀ h h' : A, star h = h → star h' = h' → h ≠ 0 → h' ≠ 0 →
        ∀ d e, Diagonal E P h d → Diagonal E P h' e →
          ((∃ g : Aˣ, (g : A) * h' * star (g : A) = h) ↔ Matches E d e) := by
  sorry

end OMA.S_mo_384989_c2
