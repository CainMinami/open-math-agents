import OMAReductions.R_oeis_a398130_c2_R1
import Mathlib

/-!
# Arbitrarily deep paths from a local Goldbach condition

For a prime center congruent to one modulo six ask only for an
ordinary symmetric prime pair. The lower member must be selectable
above any fixed cutoff once the center is large enough. No rate
of growth, uniqueness, minimality or nesting of the pairs is required.

The nearest pair can only improve this lower bound. Congruences force
the parent to stay in the same class or be the root. A descent argument
for general predecessor maps then bounds every fixed level.
-/

namespace OMA.R_oeis_a398130_c2_R1_H1_R1
open OMA.S_oeis_a398130_c2

/-- Restricted binary Goldbach with a lower summand escaping
every fixed finite set as the center grows. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ n : ℕ, n.Prime → n%6 = 1 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ p+q = 2*n ∧ (n ≤ M ∨ B < p)

/-- Any pair suffices to bound the actual parent from below. -/
def H2 : Prop :=
  ∀ n a b : ℕ, n%6 = 1 → a.Prime → b.Prime → a < n → a+b = 2*n →
    a ≤ parent n ∧ parent n < n ∧
      (parent n = 3 ∨ (parent n).Prime ∧ parent n%6 = 1)

/-- All sufficiently large vertices have depth at least k in a
descending tree with bounded preimages of bounded sets. -/
def H3 : Prop :=
  ∀ (A : ℕ → Prop) (f : ℕ → ℕ) (r : ℕ),
    (∀ x, A x → f x < x ∧ (f x = r ∨ A (f x))) →
    (∀ B : ℕ, ∃ M : ℕ, ∀ x, A x → f x ≤ B → x ≤ M) →
    ∀ k : ℕ, ∃ K : ℕ, ∀ x, A x → K < x →
      ∃ (j : ℕ) (b : ℕ → ℕ), k ≤ j ∧ b 0 = r ∧ b j = x ∧
        ∀ i < j, A (b (i+1)) ∧ b i < b (i+1) ∧ f (b (i+1)) = b i

theorem main : H1 → H2 → H3 → OMA.R_oeis_a398130_c2_R1.H1 := by
  intro pairs nearest depth k
  let A := fun n : ℕ => n.Prime ∧ n%6 = 1
  have desc : ∀ n, A n → parent n < n ∧ (parent n = 3 ∨ A (parent n)) := by
    intro n hn
    obtain ⟨_,h⟩ := pairs 0
    obtain ⟨a,b,ha,hb,lt,eq,_⟩ := h n hn.1 hn.2
    exact (nearest n a b hn.2 ha hb lt eq).2
  have proper : ∀ B : ℕ, ∃ M : ℕ, ∀ x, A x → parent x ≤ B → x ≤ M := by
    intro B
    obtain ⟨M,h⟩ := pairs B
    refine ⟨M,?_⟩
    intro n hn le
    obtain ⟨a,b,ha,hb,lt,eq,bound⟩ := h n hn.1 hn.2
    have := (nearest n a b hn.2 ha hb lt eq).1
    omega
  obtain ⟨K,hK⟩ := depth A parent 3 desc proper (k+1)
  obtain ⟨p,hp,hlt,hmod⟩ := Nat.exists_prime_gt_modEq_one K (by decide : 6 ≠ 0)
  obtain ⟨j,b,hj,h0,_,edges⟩ := hK p ⟨hp,hmod⟩ hlt
  refine ⟨b,h0,(edges 0 (by omega)).1.2,?_⟩
  intro i hi
  have h := edges i (by omega)
  exact ⟨h.1.1,h.2⟩

end OMA.R_oeis_a398130_c2_R1_H1_R1
