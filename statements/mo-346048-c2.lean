-- corrects: mo-346048
import Mathlib

/-!
原题 https://mathoverflow.net/questions/346048

对每个 n，记录模极大理想 n 次幂的向量组能实现哪些线性依赖表。
表中 (i, J) 的值表示第 i 个向量能否由 J 中的向量线性表示。
以下给出任意秩的充要条件，每项检验只涉及有限模上的线性方程。
不同 n 的见证向量组无需相容。
-/

namespace OMA.S_mo_346048_c2

open IsLocalRing ValuativeRel

abbrev Lattices (R : Type) [CommRing R] (d : ℕ) :=
  { N : Submodule R (Fin d → R) // IsFiniteLength R ((Fin d → R) ⧸ N) }

open scoped Classical in
/-- 在有限环 A 上，用 k 个 d 维向量能实现的所有线性依赖表。 -/
def tables (A : Type) [CommRing A] (d k : ℕ) : Set (Fin k → Set (Fin k) → Prop) :=
  Set.range fun v : Fin k → Fin d → A =>
    fun i J => ∃ c : J → A, ∑ j : J, c j • v j = v i

/-- 每层只需检查长度为该层向量总数的向量组。 -/
def profile (R : Type) [CommRing R] [IsLocalRing R] (d n q : ℕ) :=
  tables (R ⧸ maximalIdeal R ^ n) d ((q ^ n) ^ d)

theorem main : ∀ (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L]
    [ValuativeRel K] [ValuativeRel L] [TopologicalSpace K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField K] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [ContinuousSMul ℚ_[p] K] [ContinuousSMul ℚ_[p] L]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L],
    Module.finrank ℚ_[p] K = Module.finrank ℚ_[p] L →
    ∀ d : ℕ, Nonempty (Lattices 𝒪[K] d ≃o Lattices 𝒪[L] d) ↔
      d ≤ 1 ∨ (Nat.card 𝓀[K] = Nat.card 𝓀[L] ∧
        ∀ n : ℕ, 2 ≤ n → profile 𝒪[K] d n (Nat.card 𝓀[K]) =
          profile 𝒪[L] d n (Nat.card 𝓀[K])) := by sorry

end OMA.S_mo_346048_c2
