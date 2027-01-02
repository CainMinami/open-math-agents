-- corrects: mo-417176
import Mathlib

/-!
对任意 N（特别是 N = 2^n），用有限个实多项式方程的解无重复地参数化
su(N) 的全部实 Lie 子代数，保留具体嵌入。固定矩阵空间的实坐标后，
未知量为实线性算子 P 的矩阵。前三组方程给出正交投影及其像的限制，
最后一组是三次方程。取投影列的实张成空间即可恢复对应子代数。
-/
namespace OMA.S_mo_417176_c2

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev Idx (N : ℕ) := Fin (Module.finrank ℝ (Mat N))
abbrev E (N : ℕ) := EuclideanSpace ℝ (Idx N)

noncomputable def coords (N : ℕ) : E N ≃ₗ[ℝ] Mat N :=
  (WithLp.linearEquiv 2 ℝ (Idx N → ℝ)).trans (Module.finBasis ℝ (Mat N)).equivFun.symm

noncomputable def vec (N : ℕ) := (EuclideanSpace.basisFun (Idx N) ℝ).toBasis

def su {N : ℕ} (A : Mat N) : Prop := A.conjTranspose = -A ∧ A.trace = 0

def subalg {N : ℕ} (S : Submodule ℝ (Mat N)) : Prop :=
  (∀ A ∈ S, su A) ∧ ∀ A ∈ S, ∀ B ∈ S, A * B - B * A ∈ S

def equations {N : ℕ} (P : Module.End ℝ (E N)) : Prop :=
  (∀ i, P (P (vec N i)) = P (vec N i)) ∧
  (∀ i j, inner ℝ (vec N i - P (vec N i)) (P (vec N j)) = 0) ∧
  (∀ i, su (coords N (P (vec N i)))) ∧
  ∀ i j, let A := coords N (P (vec N i))
         let B := coords N (P (vec N j))
         let z := (coords N).symm (A * B - B * A)
         P z = z

noncomputable def recover {N : ℕ} (P : Module.End ℝ (E N)) :=
  LinearMap.range ((coords N).toLinearMap.comp P)

theorem main : ∀ N : ℕ, Set.BijOn (@recover N) {P | equations P} {S | subalg S} := by sorry

end OMA.S_mo_417176_c2
