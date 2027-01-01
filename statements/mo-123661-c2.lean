-- corrects: mo-123661
import Mathlib

namespace OMA.S_mo_123661_c2

/-!
MathOverflow 123661, https://mathoverflow.net/questions/123661

给出 Out(B) 的递归群描述。每层只在有限阿贝尔群 A 上求解方程，
从平凡群的恒等置换开始。给定前一层的解 b，未知量为单射同态 a
和位移 t。分别检查共轭作用及截面的因子集，随后直接写出新置换。
最终以置换复合作乘法，除去由 B 的元素给出的共轭置换。

对 SL(n,F) 的上三角子群，2^k ≥ n 时只需 k+1 层。第二部分适用于
所有具有正规 p 子群和阿贝尔商的有限群，因而也适用于有限 Chevalley
群的 Borel 子群，其中 U 是幺幂根基。允许商群平凡。
-/

def borel (n : ℕ) (F : Type) [Field F] [Finite F] :
    Subgroup (Matrix.SpecialLinearGroup (Fin n) F) where
  carrier := {x | x.val.IsUpperTriangular}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := by
    intro x y hx hy
    exact Matrix.BlockTriangular.mul (show x.val.IsUpperTriangular from hx)
      (show y.val.IsUpperTriangular from hy)
  inv_mem' := by
    intro x hx
    change x.val.IsUpperTriangular at hx
    change (x⁻¹).val.IsUpperTriangular
    have e : x⁻¹ = x ^ (orderOf x - 1) := by
      rw [pow_sub x (orderOf_pos x), pow_one, pow_orderOf_eq_one, one_mul]
    rw [e, Matrix.SpecialLinearGroup.coe_pow]
    exact hx.pow _

noncomputable section

variable {G : Type} [Group G] (A : Subgroup G) [A.Normal]

def sectionRep (q : G ⧸ A) : G := Quotient.out q

def component (x : G) : A :=
  ⟨x * (sectionRep A (QuotientGroup.mk' A x))⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    simp [sectionRep, QuotientGroup.mk'_apply]⟩

def action (q : G ⧸ A) (u : A) : A :=
  ⟨sectionRep A q * u.val * (sectionRep A q)⁻¹,
    Subgroup.Normal.conj_mem inferInstance _ u.property _⟩

def factor (q r : G ⧸ A) : A :=
  ⟨sectionRep A q * sectionRep A r * (sectionRep A (q * r))⁻¹, by
    apply (QuotientGroup.eq_one_iff _).mp
    simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv, sectionRep]⟩

def equations (b : G ⧸ A → G ⧸ A) (a : A →* A) (t : G ⧸ A → A) : Prop :=
  (∀ q u, a (action A q u) = action A (b q) (a u)) ∧
  (∀ q r, a (factor A q r) * t (q * r) =
    t q * action A (b q) (t r) * factor A (b q) (b r))

def assemble (b : G ⧸ A → G ⧸ A) (a : A →* A) (t : G ⧸ A → A) (x : G) : G :=
  let q := QuotientGroup.mk' A x
  (a (component A x) * t q : A).val * sectionRep A (b q)

def extendLayer (previous : Set (G ⧸ A → G ⧸ A)) : Set (G → G) :=
  {f | IsMulCommutative A ∧
    ∃ b ∈ previous, ∃ (a : A →* A) (t : G ⧸ A → A),
      Function.Injective a ∧ equations A b a t ∧ f = assemble A b a t}

def lifts : ℕ → (H : Type) → [Group H] → Set (H → H)
  | 0, _, _ => {id}
  | d + 1, H, _ => extendLayer (derivedSeries H d) (lifts d (H ⧸ derivedSeries H d))

/-- P 的元素恰为逐层写出的函数。I 由显式共轭置换组成，P/I 给出外自同构群。 -/
def describesOut (H : Type) [Group H] (d : ℕ) : Prop :=
  ∃ P : Subgroup (Equiv.Perm H),
    (∀ f : H → H, f ∈ lifts d H ↔ ∃ σ : P, ⇑σ.val = f) ∧
    ∃ I : Subgroup P, (∀ σ : P, σ ∈ I ↔ ∃ h : H, ∀ x : H, σ.val x = h * x * h⁻¹) ∧
      ∃ _ : I.Normal, ∃ _ : (MulAut.conj : H →* MulAut H).range.Normal,
        Nonempty ((P ⧸ I) ≃* (MulAut H ⧸ (MulAut.conj : H →* MulAut H).range))

theorem main :
    (∀ (n : ℕ) (F : Type) [Field F] [Finite F] (k : ℕ), n ≤ 2 ^ k →
      describesOut (borel n F) (k + 1)) ∧
    (∀ (B : Type) [Group B] [Finite B] (p : ℕ) [Fact p.Prime]
      (U : Subgroup B) [U.Normal], IsPGroup p U → IsMulCommutative (B ⧸ U) →
      ∃ d : ℕ, derivedSeries B d = ⊥ ∧ describesOut B d) := by
  sorry

end
end OMA.S_mo_123661_c2
