-- corrects: mo-488086
import Mathlib

/-!
MathOverflow 488086 原作者在评论中询问两个表达式是否成比例。
允许常数依赖于两个输入模形式，但须与 z 无关。
U 按通常定义对模 m 的完整剩余系求和。反例取 m = 4，与原帖写法完全一致。
-/
namespace OMA.S_mo_488086_c2
open UpperHalfPlane CongruenceSubgroup MatrixGroups ModularForm
noncomputable section

/-- Γ₁(N) 上的模形式在 Γ₀(N) 上按指定特征变换。 -/
def HasCharacter {N : ℕ} (χ : DirichletCharacter ℂ N) (k : ℕ)
    (f : ModularForm (Gamma1 N) k) : Prop :=
  ∀ γ : Gamma0 N, (⇑f ∣[(k : ℤ)] (γ.val : SL(2, ℤ))) = χ (Gamma0Map N γ) • ⇑f

def point (m : ℕ+) (v : ℕ) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + v) / (m.val : ℂ), by
    have hm := m.pos
    simp [Complex.div_natCast_im]
    positivity⟩

def U (m : ℕ+) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (m.val : ℂ)⁻¹ * ∑ v ∈ Finset.range m.val, f (point m v z)

/-- r 阶 Rankin–Cohen 括号，采用 D = (2πi)⁻¹ d/dz。 -/
def bracket (k l r : ℕ) (f g : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ j ∈ Finset.range (r+1), (-1 : ℂ)^j *
    ((k+r-1).choose (r-j) : ℂ) * ((l+r-1).choose j : ℂ) *
    (Derivative.normalizedDerivOfComplex^[j] f z) *
    (Derivative.normalizedDerivOfComplex^[r-j] g z)

theorem main : ∀ (N : ℕ) (_ : 0 < N) (χ : DirichletCharacter ℂ N)
    (k l : ℕ), 0 < k → 0 < l → ∀ (r : ℕ) (m : ℕ+)
    (f : ModularForm (Gamma1 N) k) (g : ModularForm (Gamma1 N) l),
    HasCharacter χ k f → HasCharacter χ l g →
    ∃ c : ℂ, ∀ z : ℍ, U m (bracket k l r f g) z = c * bracket k l r (U m f) (U m g) z := by sorry

end
end OMA.S_mo_488086_c2
