-- corrects: mo-265687
import Mathlib

/-!
# 圆分扩张的倾斜域

https://mathoverflow.net/questions/265687 及提问者的评论 655687。

设 K 为 ℚₚ(p^{1/p^∞}) 的完备化，L = K(ζₚ)。r 是从 p 开始的相容根列。
稠密性写成有限层的线性组合逼近，每层的幂由 0 取到 p^n−1。
A 和 B 为各自的整数环，i 是原嵌入在整数环上的限制。
F 和 E 分别是 A 和 B 模 p 后沿 Frobenius 取逆极限所得整环的分式域，
即 K♭ 和 L♭。嵌入由 i 逐坐标诱导。使用原帖引用的倾斜定理中
有限扩张保持次数的性质，具体次数和生成元则在证明中算出。

令 t 为 r 逐坐标约化所得的元素。结论在 B 的逆极限中给出一个元素 b，
其在 E 中的像生成 E，且在 F 上的最小多项式为 X^(p−1) + t。
当 p 为奇素数时，先在 B 内用 Hensel 引理构造 π^(p−1) = −p，
再取 b₀ = π，bₙ₊₁ = bₙ / (−i(rₙ₊₁))，最后将每项模 p 约化。
当 p = 2 时，多项式为一次式，可直接取 −t 的像。
-/

namespace OMA.S_mo_265687_c2

open Polynomial

/-- 将相容根列逐项模 p 约化。 -/
def reduceTower {R : Type} [CommRing R] (p : ℕ) (r : ℕ → R)
    (h : ∀ n, r (n + 1) ^ p = r n) : PreTilt R p :=
  ⟨fun n => Ideal.Quotient.mk (Ideal.span {(p : R)}) (r n),
    fun n => by rw [← map_pow, h]⟩

/-- 由整数环的嵌入逐坐标诱导的映射。 -/
def tiltMap {A B : Type} [CommRing A] [CommRing B] (p : ℕ) [Fact p.Prime]
    [Fact (¬ IsUnit (p : A))] [Fact (¬ IsUnit (p : B))] (i : A →+* B) :
    PreTilt A p →+* PreTilt B p :=
  Perfection.map p (Ideal.quotientMap (Ideal.span {(p : B)}) i
    (I := Ideal.span {(p : A)}) (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      exact Ideal.subset_span (Set.mem_singleton _)))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K : Type) [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
      [IsUltrametricDist K] [CompleteSpace K]
      (L : Type) [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
      (A B : Type) [CommRing A] [IsDomain A] [ValuationRing A] [CharZero A]
      [CommRing B] [IsDomain B] [ValuationRing B] [CharZero B]
      (_hensel : HenselianLocalRing B) [CharP (IsLocalRing.ResidueField B) p]
      [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
      (_integersK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
      (_integersL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
      [Fact (¬ IsUnit (p : A))] [Fact (¬ IsUnit (p : B))]
      [IsAdicComplete (Ideal.span {(p : A)}) A]
      (i : A →+* B) (_incl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
      (ζ : B) (_primitive : IsPrimitiveRoot ζ p)
      (_cyclotomic : IntermediateField.adjoin K ({algebraMap B L ζ} : Set L) = ⊤)
      (r : ℕ → A) (_start : r 0 = p) (hr : ∀ n, r (n + 1) ^ p = r n)
      (_dense : ∀ (x : K) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (c : ℕ → ℚ_[p]),
        ‖x - ∑ j ∈ Finset.range (p ^ n),
          algebraMap ℚ_[p] K (c j) * algebraMap A K (r n) ^ j‖ < ε)
      (F E : Type) [Field F] [Field E] [Algebra F E]
      [Algebra (PreTilt A p) F] [IsFractionRing (PreTilt A p) F]
      [Algebra (PreTilt B p) E] [IsFractionRing (PreTilt B p) E]
      (_tiltIncl : ∀ x, algebraMap F E (algebraMap (PreTilt A p) F x) =
        algebraMap (PreTilt B p) E (tiltMap p i x))
      (_tiltDegree : Module.finrank F E = Module.finrank K L),
      let t := algebraMap (PreTilt A p) F (reduceTower p r hr)
      ∃ b : PreTilt B p, b ^ (p - 1) = -tiltMap p i (reduceTower p r hr) ∧
        let a := algebraMap (PreTilt B p) E b
        Module.finrank F E = p - 1 ∧
          IntermediateField.adjoin F ({a} : Set E) = ⊤ ∧
          minpoly F a = X ^ (p - 1) + C t := by
  sorry

end OMA.S_mo_265687_c2
