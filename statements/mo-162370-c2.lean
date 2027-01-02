-- corrects: mo-162370
import Mathlib

/-!
# Continuous solutions of the Babbage equation on real n-space

Source: https://mathoverflow.net/questions/162370

We give the general solution by independent point data in the spirit of
the cycle construction in the question. Fix any dense sequence d, for
example an enumeration of the rational points. Draw one closed polygonal
chain of k steps from each d i, allowing repeated vertices. The sole
compatibility test compares distances between vertices and their successors,
including vertices from different chains, uniformly on each bounded ball.

Every such array determines exactly one continuous solution. To recover its
value at x, take limits of the successors of vertices approaching x. Conversely,
sampling the orbits of d recovers exactly the array one started with. This is
a parametrization of the actual maps, without identifying conjugate maps.
The second assertion classifies their possible exact orders in every n ≥ 2.
-/

namespace OMA.S_mo_162370_c2

abbrev Space (n : ℕ) := Fin n → ℝ

abbrev Chains (n k : ℕ) := ℕ → Fin (k + 1) → Space n

def compatible {n k : ℕ} (d : ℕ → Space n) (a : Chains n k) : Prop :=
  (∀ i, a i 0 = d i ∧ a i (Fin.last k) = d i) ∧
  ∀ R : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (i l : ℕ) (j r : Fin k),
      dist (a i j.castSucc) 0 ≤ R → dist (a l r.castSucc) 0 ≤ R →
      dist (a i j.castSucc) (a l r.castSucc) < δ →
      dist (a i j.succ) (a l r.succ) < ε

def sample {n : ℕ} (k : ℕ) (d : ℕ → Space n) (f : Space n → Space n) :
    Chains n k := fun i j => f^[j.val] (d i)

theorem main :
    ∀ n k : ℕ, 2 ≤ n → 0 < k →
      (∀ d : ℕ → Space n, DenseRange d →
        Set.BijOn (sample k d)
          {f : Space n → Space n | Continuous f ∧ f^[k] = id}
          {a : Chains n k | compatible d a}) ∧
      (∀ m : ℕ, 0 < m →
        ((∃ f : Space n → Space n, Continuous f ∧ f^[k] = id ∧
            ∀ j : ℕ, f^[j] = id ↔ m ∣ j) ↔ m ∣ k)) := by
  sorry

end OMA.S_mo_162370_c2
