-- corrects: mo-291727
import Mathlib

/-!
采用未完备的 Dedekind ζ 函数，Euler 乘积遍历所有有限位。
以实轴上 s > 1 的经典 Euler 乘积公式为前提。正则化时只移动分子，
并用删去一个有限位后的极限刻画原局部因子的作用。
-/
namespace OMA.S_mo_291727_c2
open NumberField IsDedekindDomain Filter Topology
noncomputable section

abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

variable {K : Type} [Field K] [NumberField K]

def localZeta (p : Place K) (s : ℝ) : ℝ :=
  (1 - ((Ideal.absNorm p.asIdeal : ℝ) ^ s)⁻¹)⁻¹

def ratio (p : Place K) (s : ℝ) : ℝ := localZeta p s / localZeta p 2

open Classical in
theorem main : ∀ (F : Type) [Field F] [NumberField F],
    (∀ s : ℝ, 1 < s → HasProd (fun p : Place F => localZeta p s)
      (dedekindZeta F s).re) →
    let R := dedekindZeta_residue F
    let c := fun p : Place F => (localZeta p 1)⁻¹ * ratio p 1
    let A := R * ∏' p, c p
    Tendsto (fun S : Finset (Place F) => ∏ p ∈ S, ratio p 1) atTop atTop ∧
    Tendsto (fun s : ℝ => (s - 1) * ∏' p : Place F, localZeta p s) (𝓝[>] 1) (𝓝 R) ∧
    HasProd c (dedekindZeta F 2).re⁻¹ ∧
    A = R / (dedekindZeta F 2).re ∧ 0 < A ∧
    Tendsto (fun s : ℝ => (s - 1) * ∏' p : Place F, ratio p s) (𝓝[>] 1) (𝓝 A) ∧
    ∀ q : Place F, c q ≠ ratio q 1 ∧
      Tendsto (fun s : ℝ => (s - 1) * ∏' p : Place F, if p = q then 1 else ratio p s)
        (𝓝[>] 1) (𝓝 (A / ratio q 1)) := by sorry

end
end OMA.S_mo_291727_c2
