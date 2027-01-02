-- corrects: mo-175912
import Mathlib

/-!
# 纯素次数域中的第二个独立单位

原题 https://mathoverflow.net/questions/175912 询问如何在固定素数次数下求出
与 Halter-Koch–Stender 单位独立的另一个单位，尤其关注五次情形。

这里给出枚举法。第 n 项由三个系数表确定，分别给出候选值 P(ω) 和两个
首一整系数多项式，用来验证候选值及其逆元的整性。再检查候选值是否在
ε 的一个收缩处和一个扩张处都收缩。此判据不需要预先知道基本单位，
也不需要判定乘法独立性。定理证明首个通过判据的下标存在，并给出其保证。
取 d = 1 和正号即可得到对每个固定 p ≥ 5 都适用的无穷族。
-/

namespace OMA.S_mo_175912_c2

open Polynomial NumberField IntermediateField

noncomputable section

def fromCoeffs {R : Type} [CommRing R] (l : List R) : R[X] :=
  ∑ i ∈ Finset.range l.length, monomial i ((l[i]?).getD 0)

def entry (n : ℕ) : ℚ[X] × ℤ[X] × ℤ[X] :=
  let c := Denumerable.ofNat (List ℚ × List ℤ × List ℤ) n
  (fromCoeffs c.1, fromCoeffs c.2.1, fromCoeffs c.2.2)

def candidate {K : Type} [Field K] [CharZero K] (x : K) (n : ℕ) : K :=
  aeval x (entry n).1

def passes {K : Type} [Field K] [CharZero K] (x ε : K) (n : ℕ) : Prop :=
  let y := candidate x n
  let f := (entry n).2.1
  let g := (entry n).2.2
  y ≠ 0 ∧ f.Monic ∧ aeval y f = 0 ∧ g.Monic ∧ aeval y⁻¹ g = 0 ∧
    ∃ v w : InfinitePlace K, v ε < 1 ∧ 1 < w ε ∧ v y < 1 ∧ w y < 1

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p →
    (∀ D : ℕ, 0 < D → Irreducible (X ^ p - C ((D : ℚ) ^ p + 1))) ∧
    ∀ D d t : ℕ, 0 < D → 0 < d → 0 < t → d ∣ D ^ p →
      (t = D ^ p + d ∨ t + d = D ^ p) →
      Irreducible (X ^ p - C (t : ℚ)) →
      let ω := (t : ℝ) ^ (p : ℝ)⁻¹
      let K := ℚ⟮ω⟯
      let x : K := AdjoinSimple.gen ℚ ω
      let ε := (x - D) ^ p / (x ^ p - (D : K) ^ p)
      ∃ n : ℕ, IsLeast {j | passes x ε j} n ∧
        ∃ u v : (𝓞 K)ˣ, (u : K) = ε ∧ (v : K) = candidate x n ∧
          ∀ a b : ℤ, u ^ a * v ^ b = 1 → a = 0 ∧ b = 0 := by
  sorry

end

end OMA.S_mo_175912_c2
