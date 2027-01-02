-- corrects: mo-383355
import Mathlib

/-!
# Macdonald 的内积和依次数改变的正交基

https://mathoverflow.net/questions/383355

取独立变量 x,y，令 q=x-y，t=2x，故系数域正是 ℚ(q,t)。
用幂和坐标逐次表示对称函数，整个空间是这些齐次分量的直和，
不同次数正交。D_a 是字母表代换 X ↦ X-aX。

第二问先建立两类基之间的双射，最后将其应用于原题引用的 Macdonald 存在定理。
交换 x,y 在参数上是 (q,t) ↦ (-q,t-2q)。只在偶数次作此代换，
所得基甚至不能对任何非退化的逐部乘积型权重正交。
-/

namespace OMA.S_mo_383355_c2
noncomputable section

abbrev R := MvPolynomial Bool ℚ
abbrev K := FractionRing R
def q : K := algebraMap R K (MvPolynomial.X false - MvPolynomial.X true)
def t : K := algebraMap R K (2 * MvPolynomial.X false)

abbrev Part (n : ℕ) := Nat.Partition n
abbrev Symm (n : ℕ) := Part n → K
abbrev Family := (n : ℕ) → Part n → Symm n
abbrev Weights := (n : ℕ) → Part n → K

def z (n : ℕ) (ρ : Part n) : K :=
  ∏ j ∈ Finset.range n, ((j+1 : ℕ) : K) ^ ρ.parts.count (j+1) *
    (Nat.factorial (ρ.parts.count (j+1)) : K)

def multiplicative (g : ℕ → K) : Weights :=
  fun n ρ => z n ρ * (ρ.parts.map g).prod

def mac (a b : K) : Weights :=
  multiplicative (fun i => (1-a^i)/(1-b^i))

def alternate (a b : K) : Weights :=
  fun n => if Even n then mac (-a) (b-2*a) n else mac a b n

def dilate (a : K) {n : ℕ} (f : Symm n) : Symm n :=
  fun ρ => (ρ.parts.map (fun i => 1-a^i)).prod * f ρ

def form {n : ℕ} (w : Symm n) : LinearMap.BilinForm K (Symm n) :=
  LinearMap.mk₂ K (fun f g => ∑ ρ, w ρ * f ρ * g ρ)
    (by intros; simp [mul_add, add_mul, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_left_comm, mul_comm])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_left_comm, mul_comm])

def descending {n : ℕ} (μ : Part n) : List ℕ := μ.parts.sort (· ≥ ·)

def dominates {n : ℕ} (ν μ : Part n) : Prop :=
  ∀ k, ((descending μ).take k).sum ≤ ((descending ν).take k).sum

/-- p_ρ 在 m_μ 上的系数。单行分拆直接在一个变量上求值，
其余情形取 n 个变量中指数为 μ（末尾补零）的单项式系数。 -/
def mono {n : ℕ} (ρ μ : Part n) : K :=
  if μ = Nat.Partition.indiscrete n then 1 else
    ((MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm
      (fun i : Fin n => (descending μ)[i.val]?.getD 0))
      (MvPolynomial.psumPart (Fin n) ℕ ρ) : ℕ) : K)

def orthogonal (w : Weights) (B : Family) : Prop :=
  ∀ n i j, i ≠ j → form (w n) (B n i) (B n j) = 0

/-- 方阵的每行是一个基向量的幂和坐标。矩阵可逆即各行成基。 -/
def triangularBasis (B : Family) : Prop :=
  ∀ n, Function.Bijective (fun v : Symm n => fun i => ∑ ρ, B n i ρ * v ρ) ∧
    (∀ i, (∑ ρ, B n i ρ * mono ρ i) = 1) ∧
    (∀ i μ, ¬ dominates i μ → (∑ ρ, B n i ρ * mono ρ μ) = 0)

/-- 每个齐次分量各自对幂和坐标作系数域自同构。 -/
def reparam (σ : ℕ → K ≃+* K) (P : Family) : Family :=
  fun n i ρ => σ n (P n i ρ)

def regular (a : K) : Prop := ∀ i : ℕ, 0 < i → 1-a^i ≠ 0

theorem main :
    (∀ n (F : LinearMap.BilinForm K (Symm n)),
      (∀ f g, F (dilate t f) g = form (z n) (dilate q f) g) ↔
        F = form (mac q t n)) ∧
    (∀ a, regular a → regular (-a) → alternate a a = z) ∧
    (∀ b, alternate 0 b = mac 0 b) ∧
    (∀ n ρ, alternate q t n ρ ≠ 0) ∧
    (∃ σ : ℕ → K ≃+* K, (∀ n ρ, σ n (mac q t n ρ) = alternate q t n ρ) ∧
      Function.Bijective (reparam σ) ∧
      (∀ P, triangularBasis (reparam σ P) ↔ triangularBasis P) ∧
      (∀ P, orthogonal (alternate q t) (reparam σ P) ↔ orthogonal (mac q t) P)) ∧
    ((∃ P, triangularBasis P ∧ orthogonal (mac q t) P) →
      ∃ B, triangularBasis B ∧ orthogonal (alternate q t) B ∧
        ∀ g : ℕ → K, (∀ i, 0 < i → g i ≠ 0) → ¬ orthogonal (multiplicative g) B) := by
  sorry

end
end OMA.S_mo_383355_c2
