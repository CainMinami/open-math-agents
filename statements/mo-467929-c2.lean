-- corrects: mo-467929
import Mathlib

/-!
Joseph Zambrano, MathOverflow 467929, https://mathoverflow.net/q/467929 (CC BY-SA 4.0).

The enumeration d sends card i to its deleted vertex. The arbitrary bijection b i
maps initial padded labels to original vertices, including the isolated padding
slot at (b i).symm (d i). Permutations p act by inverse labelling.

The Fourier formula gives the entire multiaffine generating polynomial of Coh.
Taking W i to be the indicator of any allowed list of labels counts completions
with those restrictions. Thus it determines every branch of the solution set
using only single-card sums. Unit weights give the closed cardinality formula.
The frequencies are on ordered vertex pairs, independent of the card index.
For n ≥ 4 the unique largest Cartesian box through each solution is a product
of padded-card automorphism cosets. At n = 3 the rule is edge disjointness.
-/
namespace OMA.S_mo_467929_c2
open Finset
noncomputable section

abbrev V (n : ℕ) := Fin n
abbrev Lab (n : ℕ) := Equiv.Perm (V n)
abbrev Pos (n : ℕ) := V n × V n
abbrev Tuple (n : ℕ) := V n → Lab n

variable {n : ℕ}

open Classical in
def cardBit (G : SimpleGraph (V n)) (d : Lab n) (b : Tuple n)
    (i : V n) (p : Lab n) (e : Pos n) : ℕ :=
  if b i (p e.1) ≠ d i ∧ b i (p e.2) ≠ d i ∧ G.Adj (b i (p e.1)) (b i (p e.2))
  then 1 else 0

/-- An entry of (n-2) Ψ. -/
def hits (G : SimpleGraph (V n)) (d : Lab n) (b u : Tuple n) (e : Pos n) :=
  ∑ i, cardBit G d b i (u i) e

def Coh (G : SimpleGraph (V n)) (d : Lab n) (b : Tuple n) : Finset (Tuple n) :=
  univ.filter fun u => ∀ e, hits G d b u e = 0 ∨ hits G d b u e = n - 2

def phase (n : ℕ) (j : Fin (n + 1)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (↑(n + 1 : ℕ) : ℂ)) ^ j.val

def spectral (G : SimpleGraph (V n)) (d : Lab n) (b : Tuple n)
    (W : V n → Lab n → ℂ) : ℂ :=
  ∑ f : Pos n → Fin (n + 1),
    (∏ e, (1 + phase n (f e) ^ 3) / (↑(n + 1 : ℕ) : ℂ)) *
    ∏ i, ∑ p : Lab n, W i p * ∏ e, phase n (f e) ^ cardBit G d b i p e

theorem main : ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (V n)) (d : Lab n) (b : Tuple n),
    (∀ W : V n → Lab n → ℂ,
      (∑ u ∈ Coh G d b, ∏ i, W i (u i)) = spectral G d b W) ∧
    ((Coh G d b).card : ℂ) = spectral G d b (fun _ _ => 1) ∧
    (4 ≤ n → ∀ u ∈ Coh G d b, ∀ B : V n → Finset (Lab n), (∀ i, u i ∈ B i) →
      ((∀ v : Tuple n, (∀ i, v i ∈ B i) → v ∈ Coh G d b) ↔
        ∀ i, ∀ p ∈ B i, cardBit G d b i p = cardBit G d b i (u i))) ∧
    (n = 3 → ∀ u : Tuple n, u ∈ Coh G d b ↔
      ∀ e i j, cardBit G d b i (u i) e = 1 → cardBit G d b j (u j) e = 1 → i = j) := by
  sorry

end
end OMA.S_mo_467929_c2
