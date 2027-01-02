-- corrects: mo-335693
import Mathlib

/-!
An upper estimate for the full incidence count in MathOverflow 335693.
The range up to the multiplicative order includes every fixed linear scale
for sufficiently large primes. The field has degree two over the prime field.
https://mathoverflow.net/questions/335693
-/
namespace OMA.S_mo_335693_c2

open Finset
noncomputable section

def hit {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    (α y : K) (a : ℕ) : Prop :=
  ∃ t : ZMod p, α ^ a = y * (α + algebraMap (ZMod p) K t)

open Classical in
def incidences {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (α : K) (N : ℕ) : Finset (ℕ × ℕ × ℕ × K) :=
  (((Icc 1 N) ×ˢ ((Icc 1 N) ×ˢ ((Icc 1 N) ×ˢ univ)))).filter
    fun (a,b,c,y) => a < b ∧ b < c ∧ hit (p := p) α y a ∧
      hit (p := p) α y b ∧ hit (p := p) α y c

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K]
    [Algebra (ZMod p) K], Module.finrank (ZMod p) K = 2 →
    ∀ α : K, IsPrimitiveRoot α (p^2 - 1) →
    α ∉ Set.range (algebraMap (ZMod p) K) →
    ∀ N : ℕ, N ≤ p^2 - 1 →
    (incidences (p := p) α N).card ≤ N^2 * (Nat.sqrt (2*N) + 1) := by sorry

end
end OMA.S_mo_335693_c2
