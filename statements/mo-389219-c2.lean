-- corrects: mo-389219
import Mathlib

/-!
MathOverflow 389219. 对任意有理系数方阵多项式系统，给出逐次判据和统一充分条件。
闭点用极大理想表示，因而也包括非有理的代数点。零维要求商环非零，
且商环的每个素理想都极大。允许单个纤维为空，但要求至少一个非空。
-/
namespace OMA.S_mo_389219_c2

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℚ
variable {d : ℕ}

noncomputable def substF (F : Fin d → Poly d) : Poly d →+* Poly d :=
  (MvPolynomial.aeval F).toRingHom

/-- 代入 n 次后，原理想的生成元变为与 F 的 n 次迭代复合的多项式。 -/
noncomputable def pull (F : Fin d → Poly d) : ℕ → Poly d →+* Poly d
  | 0 => RingHom.id _
  | n + 1 => (substF F).comp (pull F n)

def zeroDim (I : Ideal (Poly d)) : Prop :=
  I ≠ ⊤ ∧ ∀ P : Ideal (Poly d), I ≤ P → P.IsPrime → P.IsMaximal

theorem main : ∀ (d : ℕ) (F : Fin d → Poly d),
    let I := Ideal.span (Set.range F)
    zeroDim I → ∀ n : ℕ,
      (zeroDim (I.map (pull F n)) ↔
        (∃ M : Ideal (Poly d), I ≤ M ∧ M.IsMaximal ∧ M.map (pull F n) ≠ ⊤) ∧
        (∀ M : Ideal (Poly d), I ≤ M → M.IsMaximal →
          M.map (pull F n) = ⊤ ∨ zeroDim (M.map (pull F n)))) ∧
      (Function.Injective (substF F) → (substF F).IsIntegral →
        zeroDim (I.map (pull F n))) := by sorry

end OMA.S_mo_389219_c2
