-- corrects: mo-179242
import Mathlib

/-!
MathOverflow 179242, https://mathoverflow.net/questions/179242

原帖问这个度量是否已有名称，并提出了通过素数集给其他对象赋予距离的应用。
这里用数学上的精确等式回答命名问题。它是有限原子测度的 Fréchet–Nikodym
对称差度量（参见 Deza 与 Deza 的 Encyclopedia of Distances 中的
“Symmetric difference metric”条目，https://fitelson.org/coherence/deza_ch_1.pdf#page=44），
也就是加权指示函数在 ℓ¹ 中的距离。
所有单点质量都严格为正，无需把仅相差零测集的集合取商。

收敛等价于每个素数的归属最终稳定到极限集中的归属。另列原帖的两个例子。
对于对象族，给出拉回距离成为度量的充要条件。最后把这个准则应用于固定代数闭包
中的有限 Galois 扩张。原帖给定的完全分裂素数集唯一性在此是应用该准则的条件。
-/

namespace OMA.S_mo_179242_c2

open Filter MeasureTheory
open scoped Topology

abbrev RationalPrime := {p : ℕ // p.Prime}

noncomputable def weight (s : ℝ) (p : RationalPrime) : ℝ :=
  -Real.log (1 - (p.val : ℝ) ^ (-s))

noncomputable def d (s : ℝ) (P Q : Set RationalPrime) : ℝ :=
  ∑' p : ↥(symmDiff P Q), weight s p.val

def GivesMetric {X : Type} (e : X → X → ℝ) : Prop :=
  ∃ m : MetricSpace X, ∀ x y, m.dist x y = e x y

abbrev GaloisFields :=
  {K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K ∧ IsGalois ℚ K}

/-- 完全分裂即上方不同素理想的数目等于扩张次数。 -/
noncomputable def spl (K : GaloisFields) : Set RationalPrime :=
  {p | ((Ideal.span {(p.val : ℤ)}).primesOver (NumberField.RingOfIntegers K.val)).ncard =
    Module.finrank ℚ K.val}

theorem main :
    ∀ s : ℝ, 1 < s →
      Summable (weight s) ∧ (∀ p, 0 < weight s p) ∧
      (∃ μ : Measure RationalPrime, IsFiniteMeasure μ ∧
        (∀ p, μ {p} = ENNReal.ofReal (weight s p)) ∧
        ∀ P Q, d s P Q = μ.real (symmDiff P Q)) ∧
      (∃ F : Set RationalPrime → lp (fun _ : RationalPrime => ℝ) 1,
        Function.Injective F ∧ (∀ P p, F P p = P.indicator (weight s) p) ∧
        ∀ P Q, d s P Q = dist (F P) (F Q)) ∧
      GivesMetric (d s) ∧
      (∀ S T, Disjoint S T → S ∪ T = Set.univ →
        d s S T = Real.log (riemannZeta (s : ℂ)).re) ∧
      (∀ (ι : Type) (l : Filter ι) (A : ι → Set RationalPrime) (P : Set RationalPrime),
        Tendsto (fun i => d s (A i) P) l (𝓝 0) ↔
          ∀ p, ∀ᶠ i in l, p ∈ A i ↔ p ∈ P) ∧
      (let two : RationalPrime := ⟨2, Nat.prime_two⟩
       Tendsto (fun p => d s {two, p} {two})
         (comap (fun p : RationalPrime => p.val) atTop) (𝓝 0)) ∧
      (∀ (X : Type) (f : X → Set RationalPrime),
        GivesMetric (fun x y => d s (f x) (f y)) ↔ Function.Injective f) ∧
      (GivesMetric (fun K L => d s (spl K) (spl L)) ↔ Function.Injective spl) := by
  sorry

end OMA.S_mo_179242_c2
