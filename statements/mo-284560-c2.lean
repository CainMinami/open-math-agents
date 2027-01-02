-- corrects: mo-284560
import Mathlib

/-!
# 虚二次域中四次幂理想类的小极小值

原题 https://mathoverflow.net/questions/284560

取整基 (1, ω)，记 ω 的迹和范数为 t, q。可取 t 为 0 或 1，
ω = (t + √(-d))/2。多项式判别式等于域判别式，故该坐标适用于每个题设域。
中间系数与 t 同奇偶，写作 t + 2r，判别式条件正是 ac = r² + tr + q。
Gauss 对应给出的理想为 (a, ω + r)，取其逆类也不影响四次幂条件。

右边给出局部特征标公式。对每个恰好整除 n 的素数幂 m，只需解模 m
的二次同余并求局部特征标和。对 C/C⁴ 的全部特征标求和后，
结果是 |C/C⁴| 乘以满足四次幂条件的根数。每个非零系数只贡献一次。
-/

open scoped NumberField nonZeroDivisors
open NumberField Finset

namespace OMA.S_mo_284560_c2

variable {K : Type} [Field K] [NumberField K] {d : ℕ}

/-- 判别式为 -d 的整基坐标。 -/
structure BasisData (K : Type) [Field K] [NumberField K] (d : ℕ) where
  t : ℤ
  q : ℤ
  ω : 𝓞 K
  pos : 0 < d
  disc : t ^ 2 - 4 * q = -(d : ℤ)
  root : ω ^ 2 - (t : 𝓞 K) * ω + q = 0

variable (B : BasisData K d)

def poly (r : ℤ) : ℤ := r ^ 2 + B.t * r + B.q

def form (a b c x y : ℤ) : ℤ :=
  a * x ^ 2 + b * x * y + c * y ^ 2

def minimumAt (a b c : ℤ) (n : ℕ) : Prop :=
  0 < n ∧ (∃ x y, form a b c x y = n) ∧
    ∀ x y, 0 < form a b c x y → (n : ℤ) ≤ form a b c x y

noncomputable def lattice (a r : ℤ) : (Ideal (𝓞 K))⁰ := by
  refine ⟨Ideal.span {(a : 𝓞 K), B.ω + r}, mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩
  intro h
  have hm : B.ω + r ∈ Ideal.span ({(a : 𝓞 K), B.ω + r} : Set (𝓞 K)) :=
    Ideal.subset_span (by simp)
  rw [h] at hm
  have hw : B.ω = -(r : 𝓞 K) := eq_neg_of_add_eq_zero_left (Ideal.mem_bot.mp hm)
  have he := B.root
  rw [hw] at he
  have hz : (-r) ^ 2 - B.t * (-r) + B.q = 0 := by exact_mod_cast he
  have hd : 0 < (d : ℤ) := by exact_mod_cast B.pos
  nlinarith [B.disc, sq_nonneg (B.t + 2*r)]

noncomputable def gauss (a r : ℤ) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 (lattice B a r)

/-- 题中所求的集合，允许任意正定代表元。 -/
def minima : Set ℕ :=
  {n | n ^ 4 ≤ d ∧ ∃ a b c : ℤ, 0 < a ∧ b ^ 2 - 4 * a * c = -(d : ℤ) ∧
    (∃ C : ClassGroup (𝓞 K), C ^ 4 = gauss B a ((b - B.t) / 2)) ∧ minimumAt a b c n}

abbrev Genus4 (K : Type) [Field K] [NumberField K] :=
  ClassGroup (𝓞 K) ⧸ (powMonoidHom 4 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range

abbrev Character (K : Type) [Field K] [NumberField K] :=
  AddChar (Additive (Genus4 K)) ℂ

noncomputable def weight (χ : Character K) (C : ClassGroup (𝓞 K)) : ℂ :=
  χ (Additive.ofMul (QuotientGroup.mk C : Genus4 K))

noncomputable def roots (m : ℕ) : Finset ℤ :=
  (Ico (0 : ℤ) m).filter fun r => (m : ℤ) ∣ poly B r

noncomputable def factorSum (χ : Character K) (m : ℕ) : ℂ :=
  ∑ r ∈ roots B m, weight χ (gauss B m r)

noncomputable def coefficient (n : ℕ) : ℂ := by
  classical
  exact ∑ χ : Character K, ∏ p ∈ n.primeFactors, factorSum B χ (p ^ n.factorization p)

noncomputable def countFormula : ℕ := by
  classical
  exact ∑ n ∈ Icc 1 d.sqrt.sqrt, if coefficient B n = 0 then 0 else 1

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 0 < d →
      Module.finrank ℚ K = 2 → discr K = -(d : ℤ) →
      Nonempty (BasisData K d) ∧ ∀ B : BasisData K d, (minima B).ncard = countFormula B := by sorry

end OMA.S_mo_284560_c2
