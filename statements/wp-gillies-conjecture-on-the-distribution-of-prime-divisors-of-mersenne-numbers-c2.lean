-- corrects: wp-gillies-conjecture-on-the-distribution-of-prime-divisors-of-mersenne-numbers
import Mathlib

/-!
Gillies 猜想的全区间表述，见 https://en.wikipedia.org/wiki/Gillies%27_conjecture
原文未指定概率空间。这里在 [N,2N] 内的素数指数上均匀抽样，
对每个固定的计数 k 比较经验频率与逐指数 Poisson 概率的平均值。
区间可随指数变化，端点条件只需最终成立。B 至少为 2p 以保证均值非负。
-/
namespace OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers_c2
open Filter Finset Real
open scoped Filter
noncomputable section

def hits (p : ℕ) (a b : ℝ) : Finset ℕ :=
  (mersenne p).primeFactors.filter fun q => a ≤ q ∧ (q : ℝ) ≤ b

def rate (p : ℕ) (a b : ℝ) : ℝ :=
  log (log b / log (max a (2 * p)))

def sample (n : ℕ) := (Icc n (2*n)).filter Nat.Prime

def discrepancy (A B : ℕ → ℝ) (k n : ℕ) : ℝ :=
  (∑ p ∈ sample n, ((if (hits p (A p) (B p)).card = k then (1 : ℝ) else 0) -
    exp (-(rate p (A p) (B p))) * rate p (A p) (B p) ^ k / k.factorial)) /
    (sample n).card

theorem main : ∀ A B : ℕ → ℝ,
    (∀ᶠ p in atTop, Nat.Prime p → 0 < A p ∧ A p < B p ∧
      2 * (p : ℝ) ≤ B p ∧ B p ^ 2 < (mersenne p : ℝ)) →
    Tendsto (fun p => B p / A p) (atTop ⊓ 𝓟 {p | Nat.Prime p}) atTop →
    ∀ k, Tendsto (discrepancy A B k) atTop (nhds 0) := by sorry
end
end OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers_c2
