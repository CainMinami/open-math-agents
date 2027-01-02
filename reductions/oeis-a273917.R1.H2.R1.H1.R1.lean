import OMAReductions.R_oeis_a273917_R1_H2_R1

/-!
Use the divisor sum of the real character modulo three. A nonzero
value different from one forces both even inert valuations and a
split factor. Weight a shift by D(D-1), so the moment estimate
uses only ordinary divisor sums and automatically discards the
ambiguous values. The moment comparison suffices for two shifts.
-/

namespace OMA.R_oeis_a273917_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  let D (m : ℕ) := ∑ i ∈ m.divisors,
    if i%3 = 1 then (1:ℤ) else if i%3 = 2 then -1 else 0
  ∀ m : ℕ, 0 < m → D m ≠ 0 → D m ≠ 1 →
    (∀ p ∈ m.primeFactors, p%3 = 2 → Even (m.factorization p)) ∧
      ∃ p ∈ m.primeFactors, p%3 = 1

def H2 : Prop :=
  ∀ t : Finset (ℕ × ℕ), ∀ f : ℕ × ℕ → ℤ,
    (∑ u ∈ t, f u ^ 2) < (∑ u ∈ t, f u)^2 →
    ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ f a ≠ 0 ∧ f b ≠ 0

def H3 : Prop :=
  let D (m : ℕ) := ∑ i ∈ m.divisors,
    if i%3 = 1 then (1:ℤ) else if i%3 = 2 then -1 else 0
  ∀ n : ℕ, 10000 < n → Odd n →
    let t := ((range n) ×ˢ (range n)).filter (fun a => a.1^4+a.2^5 < n)
    let f (a : ℕ × ℕ) := let r := D (n-(a.1^4+a.2^5)); r*(r-1)
    (∑ a ∈ t, f a ^ 2) < (∑ a ∈ t, f a)^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a273917_R1_H2_R1.H1 := by
  intro localD support moment n hn ho _ _ _
  let D (m : ℕ) := ∑ i ∈ m.divisors,
    if i%3 = 1 then (1:ℤ) else if i%3 = 2 then -1 else 0
  let t := ((range n) ×ˢ (range n)).filter (fun a => a.1^4+a.2^5 < n)
  let f (a : ℕ × ℕ) := let r := D (n-(a.1^4+a.2^5)); r*(r-1)
  obtain ⟨a,ha,b,hb,ne,fa,fb⟩ := support t f (moment n hn ho)
  have good (u : ℕ × ℕ) (hu : u ∈ t) (h : f u ≠ 0) :=
    localD (n-(u.1^4+u.2^5)) (Nat.sub_pos_of_lt (mem_filter.mp hu).2)
      (left_ne_zero_of_mul h) (sub_ne_zero.mp (right_ne_zero_of_mul h))
  exact Or.inr ⟨a.1,a.2,b.1,b.2,ne,(mem_filter.mp ha).2,(mem_filter.mp hb).2,
    ⟨⟨Nat.sub_pos_of_lt (mem_filter.mp ha).2,(good a ha fa).1⟩,
      Or.inr (Or.inr (good a ha fa).2)⟩,
    ⟨⟨Nat.sub_pos_of_lt (mem_filter.mp hb).2,(good b hb fb).1⟩,
      Or.inr (Or.inr (good b hb fb).2)⟩⟩

end OMA.R_oeis_a273917_R1_H2_R1_H1_R1
