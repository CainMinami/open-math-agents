-- corrects: mo-160534
import Mathlib

/-!
How can I find the spectrum of this operator?
https://mathoverflow.net/questions/160534

原题未指定边界条件。这里选用两端夹持，研究二次变分与经典实特征值的下界。
N 是半区间上的数值近似，E 是逐点误差上界。利用偶性，只需控制正半轴上的系数。
第一项允许按系数选取 p、q。分部积分后，从二次变分减去 m 倍的平方积分，
得到 (f″ + p f′ + c f)² 与关于 (f′, f) 的二次型的积分。
用 N + E 替换系数后，A、B 和行列式条件保证该二次型半正定。
后两项分别给出一般下界和可直接检验的严格正性充分条件。
-/
namespace OMA.S_mo_160534_c2

noncomputable def op (L f : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 4 f x + deriv (fun t => L t * deriv f t) x

def clamped (h : ℝ) (f : ℝ → ℝ) : Prop :=
  f (-h) = 0 ∧ f h = 0 ∧ deriv f (-h) = 0 ∧ deriv f h = 0

def eigen (h : ℝ) (L : ℝ → ℝ) (μ : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContDiff ℝ 4 f ∧ clamped h f ∧ (∃ x ∈ Set.Icc (-h) h, f x ≠ 0) ∧
    ∀ x ∈ Set.Icc (-h) h, op L f x = μ * f x

def lowerBound (h : ℝ) (L : ℝ → ℝ) (m : ℝ) : Prop :=
  (∀ f : ℝ → ℝ, ContDiff ℝ 4 f → clamped h f →
    m * (∫ x in (-h)..h, f x ^ 2) ≤ ∫ x in (-h)..h, f x * op L f x) ∧
  (∀ μ : ℝ, eigen h L μ → m ≤ μ)

theorem main : ∀ (h : ℝ) (hh : 0 < h) (L N E : ℝ → ℝ)
    (hL : ContDiff ℝ 1 L) (heven : ∀ x, L (-x) = L x)
    (herr : ∀ x ∈ Set.Icc (0 : ℝ) h, |L x - N x| ≤ E x),
    (∀ (p q : ℝ → ℝ) (c m : ℝ), ContDiff ℝ 1 p → ContDiff ℝ 1 q →
      (∀ x ∈ Set.Icc (-h) h,
        let A := deriv p x + 2*c - p x ^ 2 - (N |x| + E |x|)
        let B := deriv q x - c^2 - m
        0 ≤ A ∧ 0 ≤ B ∧ (q x - c*p x)^2 ≤ A*B) →
      lowerBound h L m) ∧
    (∀ c : ℝ, (∀ x ∈ Set.Icc (0 : ℝ) h, N x + E x ≤ 2*c) →
      lowerBound h L (-(c^2))) ∧
    (∀ d : ℝ, 0 < d → (∀ x ∈ Set.Icc (0 : ℝ) h, N x + E x ≤ 1/(4*h^2) - d) →
      lowerBound h L (d/(4*h^2))) := by sorry

end OMA.S_mo_160534_c2
