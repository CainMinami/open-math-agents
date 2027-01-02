import OMAReductions.R_OeisA247824_conjecture_1_R1_H2_R1
import Mathlib

/-!
At large slopes the first crossing has logarithm at most a fixed
multiple of the slope by Chebyshev's upper bound. Thus bounded normalized
mass on a tail forces summability of the raw Mangoldt averages on
successive dyadic blocks. Only the divergence of those averages remains.
-/

namespace OMA.R_OeisA247824_conjecture_1_R1_H2_R1_H1_R1

open ArithmeticFunction Finset Filter

def H1 : Prop :=
  ∀ n p : ℕ, ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → 0 < m →
    let x := 2*k*(m+n) - p
    Nat.primeCounting' x = m-1 → 0 < Real.log x ∧
      Real.log x ≤ 4 * (Real.log 4 + 1) * k

def H2 : Prop :=
  ∀ (x : ℕ → ℕ) (C : ℝ), 0 < C →
    (∃ K : ℕ, ∀ k ≥ K, 0 < Real.log (x k) ∧ Real.log (x k) ≤ C * k) →
    ¬ Summable (fun j : ℕ =>
      (∑ k ∈ Ico (2^j) (2^(j+1)), vonMangoldt (x k)) / (2:ℝ)^j) →
    ∀ T : ℕ, ∀ B : ℝ, ∃ N : ℕ, B < ∑ k ∈ Ico T N, vonMangoldt (x k) / Real.log (x k)

def H3 : Prop :=
  ∀ n : ℕ, 400000 < n →
    let p := Nat.nth Nat.Prime (n-1)
    let x := fun k m : ℕ => 2*k*(m+n) - p
    let r := fun k => sInf {m : ℕ | Nat.primeCounting' (x k m) < m}
    ¬ Summable (fun j : ℕ =>
      (∑ k ∈ Ico (2^j) (2^(j+1)), vonMangoldt (x k (r k))) / (2:ℝ)^j)

theorem main : H1 → H2 → H3 → OMA.R_OeisA247824_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn p x r w
  obtain ⟨K,hK⟩ := h1 n p
  refine h2 (fun k => x k (r k)) (4 * (Real.log 4 + 1)) (by positivity) ?_ (h3 n hn)
  refine ⟨K+1, ?_⟩
  intro k hk
  have hc := OMA.R_OeisA247824_conjecture_1_R1_H2_R1.rankAt n p (2*k) (by omega)
  exact hK k (r k) (by omega) hc.1 hc.2.1

end OMA.R_OeisA247824_conjecture_1_R1_H2_R1_H1_R1
