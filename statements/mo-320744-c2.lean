-- corrects: mo-320744
import Mathlib

/-!
# 两个极大环面未必 Zariski 局部共轭

https://mathoverflow.net/questions/320744

沿用 Laurent Moret-Bailly 在原帖评论中给出的实数反例思路，取 GL₂，
将范数为一的环面换成二次扩张的整个乘法群。反例满足提问者的附加条件。

采用仿射概形的点函子表述。GL₂ 是四维仿射空间中行列式定义的主开集。
下述局部化的泛性质将它在任意代数上的点与可逆矩阵对应，群运算为矩阵运算。
约化性用光滑性、代数闭包上连通以及几何纤维的幺幂根平凡刻画。这里证明
更强的性质，GL₂(ℂ) 的任何全由幺幂矩阵组成的正规子群都平凡，因而也排除
了非平凡光滑幺幂正规子群概形的可能性。
-/

namespace OMA.S_mo_320744_c2

open Matrix
noncomputable section

abbrev G (B : Type) [CommRing B] := GL (Fin 2) B
abbrev EntryPoly (K : Type) [CommRing K] := MvPolynomial (Fin 2 × Fin 2) K

def delta (K : Type) [CommRing K] : EntryPoly K :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
  MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)

abbrev Coord (K : Type) [CommRing K] := Localization.Away (delta K)

def RepresentsGL (K : Type) [CommRing K] : Prop :=
  ∀ (B : Type) [CommRing B],
    Function.Injective (fun φ : Coord K →+* B => φ.comp (algebraMap (EntryPoly K) (Coord K))) ∧
    ∀ (f : K →+* B) (m : Matrix (Fin 2) (Fin 2) B),
    IsUnit m ↔ ∃ φ : Coord K →+* B,
      φ.comp (algebraMap (EntryPoly K) (Coord K)) =
        MvPolynomial.eval₂Hom f (fun ij => m ij.1 ij.2)

def ReductiveGL : Prop :=
  IsAlgClosed ℂ ∧ Module.Finite ℝ ℂ ∧ RepresentsGL ℝ ∧ RepresentsGL ℂ ∧
  Algebra.Smooth ℝ (Coord ℝ) ∧ ConnectedSpace (PrimeSpectrum (Coord ℂ)) ∧
  ∀ N : Subgroup (G ℂ), N.Normal →
    (∀ x ∈ N, IsNilpotent (x.val - 1)) → N = ⊥

/-- 由 xA - Ax 的各个矩阵元定义的闭子群概形。 -/
def torusCandidate {B : Type} [CommRing B] (A : G ℝ) (f : ℝ →+* B) : Subgroup (G B) :=
  Subgroup.centralizer {GeneralLinearGroup.map f A}

/-- 同一个 K 上的基变换在每个 K-代数上将子群化为对角环面 Gₘ × Gₘ，
也包括有非零幂零元的代数。 -/
def SplitOver {K : Type} [CommRing K] (A : G ℝ) (e : ℝ →+* K) : Prop :=
  ∃ p : G K, ∀ (B : Type) [CommRing B] (f : K →+* B) (x : G B),
    let q := GeneralLinearGroup.map f p
    q * x * q⁻¹ ∈ torusCandidate A (f.comp e) ↔
      x.val 0 1 = 0 ∧ x.val 1 0 = 0

/-- 代数闭包上分裂保证这是环面。我们在几何纤维的每个测试代数上证明
它都是极大交换子群，这蕴含环面的几何极大性。 -/
def MaximalTorus (A : G ℝ) : Prop :=
  SplitOver A (algebraMap ℝ ℂ) ∧
  ∀ (B : Type) [CommRing B] (f : ℂ →+* B),
    let T := torusCandidate A (f.comp (algebraMap ℝ ℂ))
    (∀ x ∈ T, ∀ y ∈ T, x * y = y * x) ∧
    ∀ H : Subgroup (G B), T ≤ H → (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → H = T

/-- 主开集构成拓扑基。每一点都要有一个主开邻域，在其上由同一个截面
对所有测试代数实现两个子群函子的共轭。 -/
def LocallyConjugate (A A' : G ℝ) : Prop :=
  ∀ x : PrimeSpectrum ℝ, ∃ s : ℝ, s ∉ x.asIdeal ∧
    ∃ g : G (Localization.Away s),
      ∀ (B : Type) [CommRing B] (f : Localization.Away s →+* B) (u : G B),
        let e := f.comp (algebraMap ℝ (Localization.Away s))
        let h := GeneralLinearGroup.map f g
        u ∈ torusCandidate A e ↔ h * u * h⁻¹ ∈ torusCandidate A' e

theorem main :
    Subsingleton (CommRing.Pic ℝ) ∧ ReductiveGL ∧
    ∃ A A' : G ℝ, SplitOver A (RingHom.id ℝ) ∧
      MaximalTorus A ∧ MaximalTorus A' ∧ ¬ LocallyConjugate A A' := by
  sorry

end
end OMA.S_mo_320744_c2
