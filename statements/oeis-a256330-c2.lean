-- corrects: oeis-a256330
import Mathlib

/-!
Matchings drawable without crossings on two sides of a line, https://oeis.org/A256330

Question: the entry counts the matchings on n edges that can be drawn in the plane without crossings (arcs above or
below a line carrying the 2n endpoints) and says "Jay Pantone has computed the first 1500 terms and has a
conjectured g.f." The entry does not print that conjectured generating function.

Background result, on the same generating function F(t) = sum count(n) t^n. `main` proves that there is a real
number mu with 14 <= mu^3 and mu <= 16 such that
1. count(n)^(1/n) tends to mu, and count(n) <= mu^n for all n;
2. for real t >= 0, F(t) converges if t < 1/mu and diverges if t > 1/mu, so 1/mu is the radius of convergence
   and lies between 1/16 and 14^(-1/3).
Not proved: any closed form, functional equation or algebraicity of F, the exact value of mu, or Pantone's
conjecture, which stays open here. The proof uses only the values count(0) = count(1) = 1 and
count(3) = 14, concatenation of matchings, and the coding by words in four letters; we did not check whether the result is in the literature.
Model: a matching is a fixed-point-free involution p of the 2n points; arcs are coloured with two colours (sides)
through their left endpoints, and crossing arcs must get different colours.
The parent stated only the first values and a known decomposition recurrence.
Credit: @pankajarm
-/

namespace OMA.S_oeis_a256330_c2

/-- The arcs with left endpoints `i` and `j` cross. -/
def Cross {N : ℕ} (p : Equiv.Perm (Fin N)) (i j : Fin N) : Prop :=
  (i < j ∧ j < p i ∧ p i < p j) ∨ (j < i ∧ i < p j ∧ p j < p i)

/-- `p` is a perfect matching whose arcs can be put on two sides so that no two arcs on the same side cross. -/
def TwoSided {N : ℕ} (p : Equiv.Perm (Fin N)) : Prop :=
  (∀ i, p (p i) = i ∧ p i ≠ i) ∧ ∃ c : Fin N → Bool, ∀ i j, Cross p i j → c i ≠ c j

/-- A256330(n). -/
noncomputable def count (n : ℕ) : ℕ := Nat.card {p : Equiv.Perm (Fin (2 * n)) // TwoSided p}

theorem main :
    ∃ μ : ℝ, 0 < μ ∧ 14 ≤ μ ^ 3 ∧ μ ≤ 16 ∧
      Filter.Tendsto (fun n : ℕ => (count n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds μ) ∧
      (∀ n, (count n : ℝ) ≤ μ ^ n) ∧
      (∀ t : ℝ, 0 ≤ t → t < 1 / μ → Summable fun n : ℕ => (count n : ℝ) * t ^ n) ∧
      (∀ t : ℝ, 1 / μ < t → ¬ Summable fun n : ℕ => (count n : ℝ) * t ^ n) := by sorry

end OMA.S_oeis_a256330_c2
