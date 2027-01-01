-- corrects: mo-328600
import Mathlib

/-!
MathOverflow 328600. 用消元理想计算双线性方程组的余维数。

采用仿射代数维数的独立坐标定义，即具有 Zariski 稠密像的坐标投影的最大
目标维数。这对可约代数集也适用，取各分支维数的最大值。
参见 https://www.risc.jku.at/education/courses/ss2020/caag/10-dimension.pdf 。

右边仅用原始方程生成的理想。对每个候选坐标集，消去其余变量，
用消元序的 Gröbner 基可判定所得理想是否为零。由于整个 y 空间都在
x = 0 的纤维内，大小不超过 n 的坐标集无需测试。
-/

namespace OMA.S_mo_328600_c2

open MvPolynomial
noncomputable section

variable {s m n : ℕ}

abbrev Coord (s n : ℕ) := Fin s ⊕ Fin n

/-- A i j k 是第 i 行第 j 列中 x_k 的系数。 -/
def forms (A : Fin m → Fin n → Fin s → ℂ) :
    Matrix (Fin m) (Fin n) (MvPolynomial (Fin s) ℂ) :=
  Matrix.of fun i j => ∑ k, C (A i j k) * X k

def variety (A : Fin m → Fin n → Fin s → ℂ) : Set (Coord s n → ℂ) :=
  {z | ∀ i, ∑ j, (∑ k, A i j k * z (.inl k)) * z (.inr j) = 0}

def equations (A : Fin m → Fin n → Fin s → ℂ) :
    Ideal (MvPolynomial (Coord s n) ℂ) :=
  Ideal.span (Set.range fun i => ∑ j,
    rename Sum.inl (forms A i j) * X (Sum.inr j))

variable {ι : Type} [Fintype ι]

def denseProjection (V : Set (ι → ℂ)) (S : Finset ι) : Prop :=
  ∀ p : MvPolynomial (↥S) ℂ, (∀ z ∈ V, eval (z ∘ Subtype.val) p = 0) → p = 0

open Classical in
def codim (V : Set (ι → ℂ)) : ℕ :=
  Fintype.card ι - (Finset.univ.filter (denseProjection V)).sup Finset.card

def elimination (I : Ideal (MvPolynomial ι ℂ)) (S : Finset ι) :
    Ideal (MvPolynomial (↥S) ℂ) :=
  Ideal.comap (rename (Subtype.val : ↥S → ι)).toRingHom I

open Classical in
theorem main : ∀ (s m n : ℕ) (A : Fin m → Fin n → Fin s → ℂ), m ≤ n →
    ((forms A).map (algebraMap _ (FractionRing (MvPolynomial (Fin s) ℂ)))).rank = m →
    codim (variety A) = s + n - max n
      ((Finset.univ.filter fun S : Finset (Coord s n) =>
        n < S.card ∧ elimination (equations A) S = ⊥).sup Finset.card) := by sorry

end
end OMA.S_mo_328600_c2
