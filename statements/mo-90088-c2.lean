-- corrects: mo-90088
import Mathlib

/-!
MathOverflow 90088，采用 Will Sawin 的首项判据。
https://mathoverflow.net/questions/90088

直接在良好约化模型的整数环上工作，允许任意满足下述条件的离散赋值环。
剩余特征为奇数时，可逆变换 X = 4x，Y = 4(2y + a₁x + a₃)
给出 Y² = cubic E X。三次式的根对应非平凡的有理二阶点。
按原题给出的分类，三个二阶点全有理时自同态环为 ℤ[(1+√(-p))/2]，
否则为 ℤ[√(-p)]。
-/
namespace OMA.S_mo_90088_c2

def cubic {k : Type} [Field k] (E : WeierstrassCurve k) (x : k) : k :=
  x^3 + E.b₂*x^2 + 8*E.b₄*x + 16*E.b₆

def fullTwo {k : Type} [Field k] (E : WeierstrassCurve k) : Prop :=
  ∃ x y z : k, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    cubic E x = 0 ∧ cubic E y = 0 ∧ cubic E z = 0

def traceZero {k : Type} [Field k] [Fintype k] [DecidableEq k]
    (E : WeierstrassCurve k) : Prop :=
  ((Finset.univ : Finset (k × k)).filter (fun t => t.2^2 = cubic E t.1)).card =
    Fintype.card k

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def twist {R : Type} [CommRing R] (a : R) : WeierstrassCurve R :=
  ⟨0,0,0,a,0⟩

/-- 当 j 恰为 1728 时，即使知道所有阶的同余也无法区分这两种环。 -/
def exactException : Prop :=
  ∃ a b : ℤ, (twist (a : ZMod 7)).Δ ≠ 0 ∧ (twist (b : ZMod 7)).Δ ≠ 0 ∧
    traceZero (twist (a : ZMod 7)) ∧ traceZero (twist (b : ZMod 7)) ∧
    fullTwo (twist (a : ZMod 7)) ∧ ¬ fullTwo (twist (b : ZMod 7)) ∧
    ∃ (_ha : (twist (a : ℚ_[7])).IsElliptic) (_hb : (twist (b : ℚ_[7])).IsElliptic),
      (twist (a : ℚ_[7])).j = 1728 ∧ (twist (b : ℚ_[7])).j = 1728

/-- 当 j 不等于 1728 时，j - 1728 的首个非零位出现在偶数次幂 2n。
模 π^(2n+1) 读出的首位无论选取哪个代表元，都给出相同的平方判据。 -/
theorem main : (∀ (R k : Type) [CommRing R] [IsDomain R] [CharZero R]
    [IsDiscreteValuationRing R] [Field k] [Fintype k] [DecidableEq k]
    (p m : ℕ) [Fact p.Prime] [CharP k p], p % 4 = 3 →
    Fintype.card k = p^(2*m+1) →
    ∀ (π : R), Irreducible π → ∀ (ρ : R →+* k), Function.Surjective ρ →
    (∀ x, ρ x = 0 ↔ π ∣ x) →
    ∀ (E : WeierstrassCurve R) [E.IsElliptic], traceZero (E.map ρ) →
    ρ E.j = 1728 → E.j ≠ 1728 →
    ∃ (n : ℕ) (u : Rˣ), 0 < n ∧ E.j - 1728 = π^(2*n) * (u : R) ∧
      ∀ v : R, π^(2*n+1) ∣ (E.j - 1728) - π^(2*n)*v →
        ρ v ≠ 0 ∧ (fullTwo (E.map ρ) ↔ IsSquare (ρ v))) ∧
    exactException := by sorry

end OMA.S_mo_90088_c2
