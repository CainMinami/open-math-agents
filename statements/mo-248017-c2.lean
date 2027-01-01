-- corrects: mo-248017
import Mathlib

/-!
MathOverflow 248017. 取直和分解 W = U ⊕ V，使投影中心为 ℙ(U)。
用三线性型的对角表示任意三次型，不要求三线性型对称。
在 ℙ(V) 的三个标准仿射开集上用标架及其过渡矩阵描述代数向量丛。
第一 Chern 类用 Pic(ℙ²) 中超平面类 H 的倍数表示。
-/

namespace OMA.S_mo_248017_c2

noncomputable section
open scoped Matrix

abbrev I := Fin 3
abbrev U := Fin 2 → ℂ
abbrev V := I → ℂ
abbrev W := U × V
abbrev P2 := Projectivization ℂ V
abbrev Cubic := W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] ℂ
abbrev Form := LinearMap.BilinForm ℂ V
abbrev Mat := Matrix I I ℂ
abbrev LineData := P2 → I → I → ℂ

def onChart (p : P2) (i : I) : Prop := p.rep i ≠ 0

def liftAt (p : P2) (i : I) : V := (p.rep i)⁻¹ • p.rep

/-- 从标架 i 到标架 j 的 𝒪(1) 坐标变换。 -/
def H : LineData := fun p i j => p.rep i / p.rep j

/-- 线丛过渡函数与 𝒪(d) 相差 Čech 余边界。
标准仿射开集上的可逆正则函数是非零常数。向量丛取行列式后使用此定义。 -/
def HasC1 (g : LineData) (d : ℤ) : Prop :=
  ∃ a : I → ℂˣ, ∀ p i j, onChart p i → onChart p j →
    g p i j * (a i : ℂ) = H p i j ^ d * (a j : ℂ)

/-- 包含中心的射影平面所对应的三维子空间。 -/
def plane (p : P2) : Submodule ℂ W :=
  p.submodule.comap (LinearMap.snd ℂ U V)

def frame (x : V) : V →ₗ[ℂ] W where
  toFun u := (![u 0, u 1], u 2 • x)
  map_add' u v := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · exact add_smul (u 2) (v 2) x
  map_smul' a u := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · exact mul_smul a (u 2) x

/-- 限制的重言丛 E 的局部标架间的坐标变换。 -/
def E (p : P2) (i j : I) : Mat :=
  Matrix.diagonal ![1, 1, (H p i j)⁻¹]

def detE : LineData := fun p i j => (E p i j).det

/-- Hom(det E, det(Eᵛ ⊗ 𝒪(1))) 的过渡函数。 -/
def detLine : LineData := fun p i j => H p i j ^ 3 / detE p i j ^ 2

/-- 对称双线性型的六个独立分量，供比较两个不同的行列式线丛。 -/
def pairs : Fin 6 → I × I := ![(0,0), (0,1), (1,1), (0,2), (1,2), (2,2)]

def components (B : Form) : Fin 6 → ℂ :=
  fun k => B.toMatrix' (pairs k).1 (pairs k).2

/-- Sym²(Eᵛ) ⊗ 𝒪(1) 在对称标架上的过渡矩阵。 -/
def formsChange (p : P2) (i j : I) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal fun k =>
    H p i j / (E p i j (pairs k).1 (pairs k).1 * E p i j (pairs k).2 (pairs k).2)

def ContainsCenter (T : Cubic) : Prop :=
  ∀ u : U, T (u, 0) (u, 0) (u, 0) = 0

/-- 在齐次坐标空间上正则，限制到每个归一化标架即给出仿射图上的正则函数。 -/
def Regular (f : V → ℂ) : Prop :=
  ∃ P : MvPolynomial I ℂ, ∀ x, f x = MvPolynomial.eval x P

def disc (q : V → Form) (x : V) : ℂ := (q x).toMatrix'.det

/-- 判别轨迹由纤维二次型有非零根基定义，下面证明它与标架选择无关。 -/
def singular (q : V → Form) (p : P2) : Prop :=
  ∃ u : V, u ≠ 0 ∧ ∀ v, q p.rep v u = 0

/-- ℙ² 上有效超曲面除子的次数。用非零正则截面在齐次标架下的变换律
描述它属于 |𝒪(d)|，不预设判别式的线丛或次数。 -/
def DivisorDegree (f : V → ℂ) (d : ℤ) : Prop :=
  Regular f ∧ (∃ x, x ≠ 0 ∧ f x ≠ 0) ∧
  ∀ x : V, x ≠ 0 → ∀ t : ℂ, t ≠ 0 → f (t • x) = t ^ d * f x

def IsResidual (T : Cubic) (q : V → Form) : Prop :=
  (∀ x u v, q x u v = q x v u) ∧
  (∀ x u, T (frame x u) (frame x u) (frame x u) = u 2 * q x u u)

/-- 对所有含中心直线的三次型计算判别截面的线丛。
不必假设三次超曲面光滑或直线一般，线丛的计算始终成立。
最后一步只用原题已知的普通二次曲线丛有光滑纤维，保证判别截面定义除子。
秩六系数丛的第一 Chern 类与判别除子的类在此分别计算。 -/
theorem main :
    (∀ p, ∃ i, onChart p i) ∧
    (∀ p i j k, onChart p i → onChart p j → onChart p k →
      E p j k * E p i j = E p i k ∧ H p j k * H p i j = H p i k) ∧
    (∀ p i, onChart p i →
      Function.Injective (frame (liftAt p i)) ∧
      LinearMap.range (frame (liftAt p i)) = plane p) ∧
    (∀ p i j, onChart p i → onChart p j →
      ∀ u, frame (liftAt p j) (E p i j *ᵥ u) = frame (liftAt p i) u) ∧
    (∀ d, HasC1 detE d ↔ d = -1) ∧
    (∀ d, HasC1 H d ↔ d = 1) ∧
    (∀ e h d, HasC1 detE e → HasC1 H h →
      (HasC1 detLine d ↔ d = -2 * e + 3 * h)) ∧
    (∀ p i j, onChart p i → onChart p j → ∀ B C : Form,
      (∀ u v, C (E p i j *ᵥ u) (E p i j *ᵥ v) = H p i j * B u v) →
      components C = formsChange p i j *ᵥ components B) ∧
    (∀ d, HasC1 (fun p i j => (formsChange p i j).det) d ↔ d = 10) ∧
    ∀ T : Cubic, ContainsCenter T → ∃ q : V → Form,
      IsResidual T q ∧ (∀ r, IsResidual T r → r = q) ∧
      (∀ u v, Regular (fun x => q x u v)) ∧
      (∀ p i j, onChart p i → onChart p j →
        ∀ u v, q (liftAt p j) (E p i j *ᵥ u) (E p i j *ᵥ v) =
          H p i j * q (liftAt p i) u v) ∧
      Regular (disc q) ∧
      (∀ p i j, onChart p i → onChart p j →
        disc q (liftAt p j) = detLine p i j * disc q (liftAt p i)) ∧
      (∀ p i, onChart p i → (singular q p ↔ disc q (liftAt p i) = 0)) ∧
      ((∃ p, ¬ singular q p) → ∀ d, DivisorDegree (disc q) d ↔ d = 5) := by
  sorry

end
end OMA.S_mo_248017_c2
