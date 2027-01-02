-- corrects: mo-357689
import Mathlib

/-!
原题 https://mathoverflow.net/questions/357689
固定点集后求精确最小次数。将每个多重指标按坐标顺序展开为普通偏导序列。
搜索上界来自同时记录所有子序列的导数值，适用于任意特征。
-/
namespace OMA.S_mo_357689_c2

open MvPolynomial
noncomputable section
variable {K : Type} [Field K] {n m : ℕ}

def word (a : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun j => List.replicate (a j) j

def partialJet : List (Fin n) → (MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K)
  | [] => LinearMap.id
  | j :: js => (partialJet js).comp (pderiv j).toLinearMap

def jet (a : Fin m → Fin n → ℕ) (x : Fin m → Fin n → K) :
    MvPolynomial (Fin n) K →ₗ[K] (Fin m → K) :=
  LinearMap.pi fun i => (aeval (x i)).toLinearMap.comp (partialJet (word (a i)))

def bound (a : Fin m → Fin n → ℕ) : ℕ :=
  Fintype.card (Σ i : Fin m, ↥(word (a i)).sublists.toFinset)

/-- 只检查有限多个次数的单项式矩阵。空集的最小值为 ⊤，表示无解。 -/
def minimumDegree (a : Fin m → Fin n → ℕ) (x : Fin m → Fin n → K) : WithTop ℕ := by
  classical
  exact ((Finset.range (bound a + 1)).filter fun d =>
    Module.finrank K (Submodule.span K
      ((fun b : Fin n →₀ ℕ => jet a x (monomial b 1)) ''
        {b | b.sum (fun _ e => e) ≤ d})) = m).min

/-- 每组可实现的数据均可在搜索上界内实现，且有限搜索给出任意数据插值的精确阈值。 -/
theorem main :
    ∀ (K : Type) [Field K] (n m : ℕ) (a : Fin m → Fin n → ℕ) (x : Fin m → Fin n → K),
      Function.Injective (fun i => (a i, x i)) →
      (∀ P : MvPolynomial (Fin n) K, ∃ Q : MvPolynomial (Fin n) K,
        Q.totalDegree ≤ bound a ∧ jet a x Q = jet a x P) ∧
      (∀ d : ℕ, minimumDegree a x ≤ (d : WithTop ℕ) ↔
        ∀ v : Fin m → K, ∃ P : MvPolynomial (Fin n) K,
          P.totalDegree ≤ d ∧ jet a x P = v) := by sorry

end
end OMA.S_mo_357689_c2
