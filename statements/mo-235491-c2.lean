-- corrects: mo-235491
import Mathlib

/-!
MathOverflow 235491, The Galois side of the Norm map.
https://mathoverflow.net/questions/235491/the-galois-side-of-the-norm-map

取有限模，反驳两个射线类域总能沿某一方向嵌入的猜想。
这里用完全分裂素理想刻画射线类域（参见 Kopp–Lagarias,
Class Field Theory for Orders, Theorem 1.1，
https://gskopp.com/wp-content/uploads/2022/12/cftfororders_kopplagarias.pdf ）。下述固定域构造仅用于
ℚ 和 ℚ(i) 上共轭不变的有限模。没有假定射线类域的次数或具体生成元。

具体地，在包含基域的充分大的有限 Galois 扩张 L/ℚ 中，取所有在基域中不分歧的一次
射线主素理想之上的算术 Frobenius 的公共固定域。一次素理想的绝对
范数为素数 p。这里两个基域都在 ℚ 上 Galois，模又在共轭下不变，
所以可在 p 上方取任意素理想，且相对 Frobenius 就是绝对 Frobenius。

这一分裂刻画的经典依据是 Artin 互反律和 Chebotarev 定理。前者说明
这些素理想在射线类域中完全分裂，后者说明当 L 包含射线类域时，
其上每个相对 Galois 元素都在这类素理想上出现（次数大于一的
素理想密度为零）。这是选用此定义的数学依据，以下不形式化这两条
一般定理。对 L 取最终固定条件，使定义不依赖预先指定的上域。
-/

namespace OMA.S_mo_235491_c2

open NumberField IntermediateField

noncomputable section

def rayField (splitPrime : ℕ → Prop) : Subfield ℂ where
  carrier := {x | ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ x ∈ E ∧
    ∀ (L : IntermediateField ℚ ℂ), E ≤ L → ∀ [NumberField L] [IsGalois ℚ L],
    ∀ p : ℕ, p.Prime → splitPrime p →
    ∀ P : Ideal (𝓞 L), P.IsPrime → P.under ℤ = Ideal.span {(p : ℤ)} →
    ∀ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ P → ∃ y : L, (y : ℂ) = x ∧ σ y = y}
  zero_mem' := ⟨⊥, inferInstance, zero_mem _, fun _ _ _ _ _ _ _ _ _ _ σ _ =>
    ⟨0, rfl, map_zero σ⟩⟩
  one_mem' := ⟨⊥, inferInstance, one_mem _, fun _ _ _ _ _ _ _ _ _ _ σ _ =>
    ⟨1, rfl, map_one σ⟩⟩
  add_mem' := by
    rintro x y ⟨E, hE, hx, fx⟩ ⟨F, hF, hy, fy⟩
    refine ⟨E ⊔ F, inferInstance, add_mem ((show E ≤ E ⊔ F from le_sup_left) hx)
      ((show F ≤ E ⊔ F from le_sup_right) hy), ?_⟩
    intro L hL _ _ p hp hs P hP hq σ hσ
    obtain ⟨u, rfl, hu⟩ := fx L (le_sup_left.trans hL) p hp hs P hP hq σ hσ
    obtain ⟨v, rfl, hv⟩ := fy L (le_sup_right.trans hL) p hp hs P hP hq σ hσ
    exact ⟨u + v, rfl, by rw [map_add, hu, hv]⟩
  mul_mem' := by
    rintro x y ⟨E, hE, hx, fx⟩ ⟨F, hF, hy, fy⟩
    refine ⟨E ⊔ F, inferInstance, mul_mem ((show E ≤ E ⊔ F from le_sup_left) hx)
      ((show F ≤ E ⊔ F from le_sup_right) hy), ?_⟩
    intro L hL _ _ p hp hs P hP hq σ hσ
    obtain ⟨u, rfl, hu⟩ := fx L (le_sup_left.trans hL) p hp hs P hP hq σ hσ
    obtain ⟨v, rfl, hv⟩ := fy L (le_sup_right.trans hL) p hp hs P hP hq σ hσ
    exact ⟨u * v, rfl, by rw [map_mul, hu, hv]⟩
  neg_mem' := by
    rintro x ⟨E, hE, hx, fx⟩
    refine ⟨E, hE, neg_mem hx, ?_⟩
    intro L hL _ _ p hp hs P hP hq σ hσ
    obtain ⟨u, rfl, hu⟩ := fx L hL p hp hs P hP hq σ hσ
    exact ⟨-u, rfl, by rw [map_neg, hu]⟩
  inv_mem' := by
    rintro x ⟨E, hE, hx, fx⟩
    refine ⟨E, hE, inv_mem hx, ?_⟩
    intro L hL _ _ p hp hs P hP hq σ hσ
    obtain ⟨u, rfl, hu⟩ := fx L hL p hp hs P hP hq σ hσ
    exact ⟨u⁻¹, rfl, by rw [map_inv₀, hu]⟩

/-- ℚ 的有限模 (n) 没有无穷部分，素理想 (p) 可取生成元 p 或 -p。 -/
def rationalRay (n : ℕ) : Subfield ℂ :=
  rayField fun p => p % n = 1 % n ∨ p % n = (n - 1) % n

/-- ℚ(i) 上由 d 生成的非零、共轭不变的有限模。奇素数在 ℤ[i]
分裂当且仅当 p ≡ 1 mod 4，略去唯一分歧素数 2 不影响分裂刻画。再要求有射线主生成元。 -/
def gaussianRay (d : GaussianInt) : Subfield ℂ :=
  rayField fun p => p % 4 = 1 ∧
    ∃ a : GaussianInt, a.norm.natAbs = p ∧ a - 1 ∈ Ideal.span {d}

/-- 主理想 (d) 的绝对范数为其生成元的域范数的绝对值。 -/
def normModulus (d : GaussianInt) : ℕ := d.norm.natAbs

theorem main :
    IsAbelianGalois ℚ ℚ⟮Complex.I⟯ ∧
    ∃ d : GaussianInt, d ≠ 0 ∧ Ideal.span {star d} = Ideal.span {d} ∧
      ℚ⟮Complex.I⟯.toSubfield ≤ gaussianRay d ∧
      IsEmpty (gaussianRay d →ₐ[ℚ] rationalRay (normModulus d)) ∧
      IsEmpty (rationalRay (normModulus d) →ₐ[ℚ] gaussianRay d) := by sorry

end
end OMA.S_mo_235491_c2
