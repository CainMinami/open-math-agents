-- corrects: mo-330890
import Mathlib

/-!
MathOverflow 330890 asks for consequences of near-extremal growth of the
diagonal two-colour hypergraph Ramsey numbers beyond stepping up.

We give a query complexity consequence for the online Ramsey game.
Builder may use any natural-number vertices and chooses a fresh k-set
after seeing all previous answers. Painter chooses its colour. Only
queried edges count towards a monochromatic clique. The initial values
of the colour map on unqueried sets are immaterial.

The general transfer works at every uniformity k ≥ 3. In particular, for
triples, near-lower growth gives a singly exponential (in n²) strategy,
whereas near-upper growth forces doubly exponentially many queries even
for adaptive strategies. Neither growth hypothesis is asserted here.
-/
namespace OMA.S_mo_330890_c2

def RamseyAt (k n r : ℕ) : Prop :=
  ∀ c : Finset ℕ → Bool, ∃ s ⊆ Finset.range r, s.card = n ∧
    ∃ b, ∀ e ∈ s.powersetCard k, c e = b

inductive Force (k n : ℕ) : ℕ → Finset (Finset ℕ) → (Finset ℕ → Bool) → Prop
  | done {q E c} (s : Finset ℕ) (hs : s.card = n) (b : Bool)
      (win : ∀ e ∈ s.powersetCard k, e ∈ E ∧ c e = b) : Force k n q E c
  | query {q E c} (e : Finset ℕ) (size : e.card = k) (fresh : e ∉ E)
      (next : ∀ b : Bool, Force k n q (insert e E) (Function.update c e b)) :
      Force k n (q + 1) E c

def OnlineAt (k n q : ℕ) : Prop := Force k n q ∅ (fun _ => false)

theorem main :
    (∀ k n r : ℕ, 3 ≤ k → k ≤ n →
      (RamseyAt k n r → OnlineAt k n (r.choose k)) ∧
      (¬ RamseyAt k n r → ¬ OnlineAt k n (r / k))) ∧
    (∀ C : ℕ, 0 < C →
      ((∀ᶠ n in Filter.atTop, RamseyAt 3 n (2 ^ (C * n^2))) →
        ∀ᶠ n in Filter.atTop, OnlineAt 3 n (2 ^ (3 * C * n^2))) ∧
      ((∀ᶠ n in Filter.atTop, ¬ RamseyAt 3 n (2 ^ (2 ^ (n / C)))) →
        ∀ᶠ n in Filter.atTop, ¬ OnlineAt 3 n (2 ^ (2 ^ (n / C)) / 3))) := by
  sorry

end OMA.S_mo_330890_c2
