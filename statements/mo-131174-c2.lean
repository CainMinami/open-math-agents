-- corrects: mo-131174
import Mathlib

/-!
https://mathoverflow.net/questions/131174

用加法记号书写域的乘法群，B →₀ ℤ 表示以 B 为基的自由阿贝尔群。
有限扩张保留与基域自由因子同构的直因子。其余部分还可分出自由因子，
最后留下所有整数值同态的公共核。这个核恰为范数一子群相应公共核在
乘以 |G| 下的原像。原分解能否保持，以及模挠商是否自由，
都可仅用范数为一的子群判定。

自由因子的范数论证参见 W. May, Multiplicative Groups Under Field Extension
(1979), p. 436。这里的判据不假定有限扩张保持挠子群的有限性。
-/

namespace OMA.S_mo_131174_c2

/-- 所有到整数加法群的同态的公共核。 -/
def intRad (A : Type) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ∀ f : A →+ ℤ, f x = 0}
  zero_mem' := fun f => map_zero f
  add_mem' := fun {x y} hx hy f => by rw [map_add, hx f, hy f, zero_add]
  neg_mem' := fun {x} hx f => by rw [map_neg, hx f, neg_zero]

/-- 有限群与至多可数秩自由阿贝尔群的直积。 -/
def HasShape (A : Type) [AddCommGroup A] : Prop :=
  ∃ (G B : Type) (_ : AddCommGroup G), Finite G ∧ Countable B ∧
    Nonempty (A ≃+ G × (B →₀ ℤ))

/-- 域范数限制在乘法群上。 -/
noncomputable def unitNorm (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : Additive Lˣ →+ Additive Kˣ :=
  (Units.map (Algebra.norm K (S := L))).toAdditive

theorem main :
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      (G B : Type) [AddCommGroup G] [Finite G] [Countable B],
      (Additive Kˣ ≃+ G × (B →₀ ℤ)) →
      let D := (unitNorm K L).ker
      (∃ C : Type, Countable C ∧
        Nonempty (Additive Lˣ ≃+ ((B →₀ ℤ) × (C →₀ ℤ)) × intRad (Additive Lˣ))) ∧
      (∀ x : Additive Lˣ, x ∈ intRad (Additive Lˣ) ↔
        ∃ y : D, y ∈ intRad D ∧ y.val = Nat.card G • x) ∧
      (HasShape (Additive Lˣ) ↔ Finite (intRad D)) ∧
      (Module.Free ℤ (Additive Lˣ ⧸ AddCommGroup.torsion (Additive Lˣ)) ↔
        intRad D ≤ AddCommGroup.torsion D) := by
  sorry

end OMA.S_mo_131174_c2
