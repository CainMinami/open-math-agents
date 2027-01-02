import OMAReductions.R_oeis_a006884_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Alternating runs at odd values in the Collatz iteration

Writing an odd starting value as 2^a u - 1 with u odd, a pairs of
steps lead to 3^a u - 1. Dividing out every remaining factor of two
gives the next odd starting value. Each block is described by one
exponential Diophantine equation between consecutive odd values.
-/

open OMA.S_oeis_a006884

namespace OMA.R_oeis_a006884_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-- Group the consecutive odd-even pairs and the remaining halvings. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ Odd u ∧ Odd v ∧ v % 3 ≠ 0 ∧
    n + 1 = 2^a * u ∧ 3^a * u = 2^b * v + 1 ∧ collatz^[b + 2*a] n = v

/-- Local restrictions on the least failure among positive numbers prime to three. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 3 ≠ 0 → (¬ ∃ t : ℕ, collatz^[t] n = 1) →
    (∀ j : ℕ, 0 < j → j < n → j % 3 ≠ 0 → ∃ t : ℕ, collatz^[t] j = 1) →
    (n % 16 = 7 ∨ n % 16 = 11 ∨ n % 16 = 15) ∧
    (n % 9 = 1 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 27 = 4)

/-- The exponential equations for an infinite chain force a dip below the start. -/
def H3 : Prop :=
  ∀ x a b u : ℕ → ℕ,
    (x 0 % 16 = 7 ∨ x 0 % 16 = 11 ∨ x 0 % 16 = 15) →
    (x 0 % 9 = 1 ∨ x 0 % 9 = 5 ∨ x 0 % 9 = 7 ∨ x 0 % 27 = 4) →
    (∀ i, 0 < a i ∧ 0 < b i ∧ Odd (u i) ∧ x i + 1 = 2^(a i) * u i ∧
      3^(a i) * u i = 2^(b i) * x (i+1) + 1) →
    ∃ i, x i < x 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006884_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro block restrict dip j hj
  by_contra bad
  let P (n : ℕ) := 0 < n ∧ n % 3 ≠ 0 ∧ ¬ ∃ t : ℕ, collatz^[t] n = 1
  have hex : ∃ n, P n := ⟨729*j+161, by omega, by omega, bad⟩
  let n := Nat.find hex
  have hmin : P n := Nat.find_spec hex
  have smaller (m : ℕ) (hm : 0 < m) (hl : m < n) (h3 : m % 3 ≠ 0) :
      ∃ t : ℕ, collatz^[t] m = 1 := by
    by_contra hf
    exact (Nat.find_min hex hl) ⟨hm, h3, hf⟩
  obtain ⟨h16, h9⟩ := restrict n hmin.1 hmin.2.1 hmin.2.2 smaller
  let S := {m : ℕ // P m ∧ Odd m}
  have step (x : S) : ∃ y : S, ∃ a b u : ℕ,
      0 < a ∧ 0 < b ∧ Odd u ∧ x.val + 1 = 2^a * u ∧ 3^a * u = 2^b * y.val + 1 := by
    obtain ⟨a, b, u, v, ha, hb, hu, hv, h3, hx, hy, hrun⟩ := block x.val x.property.2
    have hp : 0 < v := by rw [Nat.odd_iff] at hv; omega
    have hfail : ¬ ∃ t : ℕ, collatz^[t] v = 1 := by
      rintro ⟨t, ht⟩
      exact x.property.1.2.2 ⟨t + (b + 2*a), by rw [Function.iterate_add_apply, hrun, ht]⟩
    exact ⟨⟨v, ⟨hp, h3, hfail⟩, hv⟩, a, b, u, ha, hb, hu, hx, hy⟩
  choose f hf using step
  let x₀ : S := ⟨n, hmin, Nat.odd_iff.mpr (by omega)⟩
  let x (i : ℕ) := f^[i] x₀
  have hseq (i : ℕ) : ∃ a b u : ℕ, 0 < a ∧ 0 < b ∧ Odd u ∧
      (x i).val + 1 = 2^a * u ∧ 3^a * u = 2^b * (x (i+1)).val + 1 := by
    rw [show x (i+1) = f (x i) from Function.iterate_succ_apply' ..]
    exact hf (x i)
  choose a b u hs using hseq
  obtain ⟨i, hi⟩ := dip (fun i => (x i).val) a b u h16 h9 hs
  exact (Nat.find_min hex (show (x i).val < n from hi)) (x i).property.1

end OMA.R_oeis_a006884_R1_H2_R1_H2_R1_H1_R1_H2_R1
