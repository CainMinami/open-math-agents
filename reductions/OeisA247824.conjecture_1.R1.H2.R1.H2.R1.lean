import OMAReductions.R_OeisA247824_conjecture_1_R1_H2_R1
import Mathlib

/-!
Group the proper prime powers by exponent. At any fixed exponent the
base determines the slope. The remaining estimate concerns primes q
satisfying a divisibility condition and does not use the crossing map.
It suffices to count all such bases, even those that are not first crossings.
-/

namespace OMA.R_OeisA247824_conjecture_1_R1_H2_R1_H2_R1

open ArithmeticFunction Finset
open scoped Classical

def H1 : Prop :=
  ∀ (x : ℕ → ℕ) (p n : ℕ),
    (∀ k, 0 < x k → x k + p = 2 * (Nat.primeCounting' (x k) + 1 + n) * k) →
    ∀ b : ℕ → ℕ, (∀ e : ℕ, ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧
      2 * (Nat.primeCounting' (q^(e+2)) + 1 + n) ∣ q^(e+2) + p) → S.card ≤ b e) →
    ∀ e T N : ℕ,
    ((Ico T N).filter (fun k => ∃ q : ℕ, q.Prime ∧ x k = q^(e+2))).card ≤ b e

def H2 : Prop :=
  ∀ x b : ℕ → ℕ, Summable (fun e => (b e : ℝ) / ((e:ℝ)+2)) →
    (∀ e T N : ℕ, ((Ico T N).filter (fun k => ∃ q : ℕ, q.Prime ∧ x k = q^(e+2))).card ≤ b e) →
    let w := fun k => vonMangoldt (x k) / Real.log (x k)
    ∃ C : ℝ, ∀ T N : ℕ, (∑ k ∈ Ico T N, w k * (1-w k)) ≤ C

def H3 : Prop :=
  ∀ n : ℕ, 400000 < n →
    let p := Nat.nth Nat.Prime (n-1)
    ∃ b : ℕ → ℕ, Summable (fun e => (b e : ℝ) / ((e:ℝ)+2)) ∧
      ∀ e : ℕ, ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧
        2 * (Nat.primeCounting' (q^(e+2)) + 1 + n) ∣ q^(e+2) + p) → S.card ≤ b e

theorem main : H1 → H2 → H3 → OMA.R_OeisA247824_conjecture_1_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn p x r w
  obtain ⟨b,hb,hs⟩ := h3 n hn
  refine h2 (fun k => x k (r k)) b hb (h1 _ p n ?_ b hs)
  intro k hk
  have hu : p < 2*k*(r k+n) := by change 0 < 2*k*(r k+n) - p at hk; omega
  have hpos : 0 < 2*k := by
    by_contra! h
    rw [show 2*k = 0 by omega, zero_mul] at hu
    omega
  have hc := OMA.R_OeisA247824_conjecture_1_R1_H2_R1.rankAt n p (2*k) hpos
  have hm : 0 < r k := hc.1
  have he : Nat.primeCounting' (x k (r k)) = r k-1 := hc.2.1
  change x k (r k) + p = 2 * (Nat.primeCounting' (x k (r k)) + 1 + n) * k
  rw [he, Nat.sub_add_cancel hm]
  unfold x
  rw [Nat.sub_add_cancel hu.le]
  ring

end OMA.R_OeisA247824_conjecture_1_R1_H2_R1_H2_R1
