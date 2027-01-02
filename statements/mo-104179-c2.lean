-- corrects: mo-104179
import Mathlib

/-!
# 射影空间代数余切丛的仿射化

原题 https://mathoverflow.net/questions/104179 。这里用复代数簇的坐标描述，
令 V = ℂ^(n+1)，以下包括 n = 0, 1 和原题特别询问的 n = 2, 3。
直线 L 处的余切空间 Hom(V/L,L) 由像落在 L 且在 L 上为零的矩阵组成。
选取生成元 x 后矩阵写成 x yᵀ，其中 yᵀx = 0。点中只保留 L 和矩阵，
因此 (t x, t⁻¹ y) 表示同一点。零截面也包括在内。

在 xᵢ ≠ 0 的开集上，正则函数拉回到齐次坐标后属于在 xᵢ 处的局部化。
反过来，令 xᵢ = 1 就得到标准仿射图上的多项式。因而下面的等价式恰好
计算全局正则函数环 Γ。具体地，拉回给出仿射锥的坐标环到 Γ 的 ℂ 代数
同构，取 Spec 即为仿射化。方程按复仿射代数集理解，坐标环除以消失理想。

单点吹起取 A ↦ [A-c] 的图的 Zariski 闭包，用第二组坐标的全体非零
倍数写出齐次坐标下的闭包。当 n ≥ 2 时，即使只要求在每条余切纤维
直线上方向映射的点逆像闭，也不存在保持仿射化映射的单射。n = 0 时
吹起为空。n = 1 时只有原点可作中心，下面给出显式同构。正向的射影坐标是齐次
二次式，逆向在每个非零列开集上取该列的射影坐标，两者均正则。
-/

namespace OMA.S_mo_104179_c2

noncomputable section
open MvPolynomial

abbrev Vec (I : Type) := I → ℂ
abbrev Mat (I : Type) := I × I → ℂ
variable {I : Type} [Fintype I]

def pairing (x y : Vec I) : ℂ := ∑ i, x i * y i
def outer (x y : Vec I) : Mat I := fun ij => x ij.1 * y ij.2

def Cot (I : Type) [Fintype I] :=
  {p : Submodule ℂ (Vec I) × Mat I //
    ∃ x y : Vec I, x ≠ 0 ∧ pairing x y = 0 ∧
      p = (Submodule.span ℂ {x}, outer x y)}

def pt (x y : Vec I) (hx : x ≠ 0) (h : pairing x y = 0) : Cot I :=
  ⟨(Submodule.span ℂ {x}, outer x y), x, y, hx, h, rfl⟩

def μ (p : Cot I) : Mat I := p.val.2

def Regular (f : Cot I → ℂ) : Prop :=
  ∀ i : I, ∃ (k : ℕ) (P : MvPolynomial (I ⊕ I) ℂ),
    ∀ (x y : Vec I) (hx : x ≠ 0) (h : pairing x y = 0), x i ≠ 0 →
      x i ^ k * f (pt x y hx h) = eval (Sum.elim x y) P

def Cone (A : Mat I) : Prop :=
  (∑ i, A (i,i)) = 0 ∧ ∀ i j k l : I, A (i,j) * A (k,l) = A (i,l) * A (k,j)

def InBlowup (c A : Mat I) (L : Submodule ℂ (Mat I)) : Prop :=
  ∃ D : Mat I, D ≠ 0 ∧ L = Submodule.span ℂ {D} ∧
    ∀ P : MvPolynomial ((I × I) ⊕ (I × I)) ℂ,
      (∀ B : Mat I, Cone B → B ≠ c → ∀ t : ℂ, t ≠ 0 →
        eval (Sum.elim B (t • (B - c))) P = 0) →
      eval (Sum.elim A D) P = 0

def fiberLine (x y : Vec I) (hx : x ≠ 0) (h : pairing x y = 0)
    (t : ℂ) : Cot I :=
  pt x (t • y) hx (by
    simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_left_comm (x _) t, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ h)

def BlowupEmbedding (c : Mat I) : Prop :=
  ∃ d : Cot I → Submodule ℂ (Mat I),
    (∀ p, InBlowup c (μ p) (d p)) ∧
    Function.Injective (fun p => (μ p, d p)) ∧
    ∀ (x y : Vec I) (hx : x ≠ 0) (h : pairing x y = 0) (L : Submodule ℂ (Mat I)),
      IsClosed {t : ℂ | d (fiberLine x y hx h t) = L}

def coneIdeal (I : Type) [Fintype I] : Ideal (MvPolynomial (I × I) ℂ) :=
  vanishingIdeal ℂ {A : Mat I | Cone A}

def CoordinateRingIso (I : Type) [Fintype I] : Prop :=
  ∃ Γ : Subalgebra ℂ (Cot I → ℂ), (∀ f, f ∈ Γ ↔ Regular f) ∧
    ∃ e : (MvPolynomial (I × I) ℂ ⧸ coneIdeal I) ≃ₐ[ℂ] Γ,
      ∀ Q p, (e (Ideal.Quotient.mk (coneIdeal I) Q)).val p = eval (μ p) Q

def Affinization (I : Type) [Fintype I] : Prop :=
  (∀ A : Mat I, (∃ p : Cot I, μ p = A) ↔ Cone A) ∧
  (∀ A : Mat I, Cone A → ∀ i j, (∑ k, A (i,k) * A (k,j)) = 0) ∧
  (∀ f : Cot I → ℂ, Regular f ↔
    ∃ Q : MvPolynomial (I × I) ℂ, ∀ p, f p = eval (μ p) Q)

def VertexBlowup :=
  {p : Mat (Fin 2) × Submodule ℂ (Mat (Fin 2)) // InBlowup 0 p.1 p.2}

def veronese (x : Vec (Fin 2)) : Mat (Fin 2) := outer x ![-x 1, x 0]

def LineIsomorphism : Prop :=
  ∃ e : Cot (Fin 2) ≃ VertexBlowup,
    (∀ p, (e p).val.1 = μ p) ∧
    (∀ (x y : Vec (Fin 2)) (hx : x ≠ 0) (h : pairing x y = 0),
      (e (pt x y hx h)).val.2 = Submodule.span ℂ {veronese x}) ∧
    ∀ (q : VertexBlowup) (D : Mat (Fin 2)), q.val.2 = Submodule.span ℂ {D} →
      ∀ j, (fun i => D (i,j)) ≠ 0 →
        (e.symm q).val.1 = Submodule.span ℂ {fun i => D (i,j)}

theorem main :
    (∀ n : ℕ, Affinization (Fin (n + 1)) ∧ CoordinateRingIso (Fin (n + 1))) ∧
    (∀ (n : ℕ) (A : Mat (Fin (n + 1))) (L : Submodule ℂ (Mat (Fin (n + 1)))),
      InBlowup 0 A L ↔ ∃ D : Mat (Fin (n + 1)),
        D ≠ 0 ∧ Cone D ∧ L = Submodule.span ℂ {D} ∧ A ∈ L) ∧
    LineIsomorphism ∧
    ∀ (n : ℕ) (c : Mat (Fin (n + 1))), Cone c →
      (BlowupEmbedding c ↔ n = 1 ∧ c = 0) := by
  sorry

end
end OMA.S_mo_104179_c2
