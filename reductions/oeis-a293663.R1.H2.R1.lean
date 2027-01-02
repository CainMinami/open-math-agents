import OMAReductions.R_oeis_a293663_R1

/-!
A prime p with decimal order p-1 supplies all nonzero residues as
place values. If the repunit is nonzero modulo p, one position
therefore makes the exceptional-digit number divisible by p.
The primes 47, 59 and 61 force an additional factor 3335 in the
length. For the residual lengths the only input left is a growth
estimate for the least common multiple of decimal orders.
-/

namespace OMA.R_oeis_a293663_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p m a b : ℕ, p.Prime → 10 < p → p ≤ m →
    IsPrimitiveRoot (10 : ZMod p) (p - 1) → ¬ p - 1 ∣ m →
    0 < a → a < p → 0 < b → b < p → a ≠ b →
    ∃ j < m, ¬ (a * (∑ i ∈ (range m).erase j, 10^i) + b * 10^j).Prime

def H2 : Prop :=
  ∀ m : ℕ, 61 ≤ m → 11088 ∣ m →
    (∀ p : ℕ, p.Prime → 10 < p → p ≤ m →
      IsPrimitiveRoot (10 : ZMod p) (p - 1) → p - 1 ∣ m) →
    36978480 ∣ m

def H3 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M < m → 36978480 ∣ m →
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 10 < p ∧ p ≤ m ∧
      IsPrimitiveRoot (10 : ZMod p) (p - 1)) ∧
      m < s.lcm (fun p => p - 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a293663_R1.H2 := by
  intro obstruct force grow
  obtain ⟨M,hM⟩ := grow
  refine ⟨max M 61, ?_⟩
  intro m a b hm hd ha hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  by_contra h
  have hall (p : ℕ) (hp : p.Prime) (hp10 : 10 < p) (hpm : p ≤ m)
      (hr : IsPrimitiveRoot (10 : ZMod p) (p-1)) : p - 1 ∣ m := by
    by_contra hn
    exact h (obstruct p m a b hp hp10 hpm hr hn (by omega) (by omega)
      (by omega) (by omega) hab)
  obtain ⟨s,hs,hl⟩ := hM m (by omega) (force m (by omega) hd hall)
  have hdiv : s.lcm (fun p => p - 1) ∣ m := by
    apply Finset.lcm_dvd
    intro p hp
    obtain ⟨hpr,hp10,hpm,hr⟩ := hs p hp
    exact hall p hpr hp10 hpm hr
  exact hl.not_ge (Nat.le_of_dvd (by omega) hdiv)

end OMA.R_oeis_a293663_R1_H2_R1
