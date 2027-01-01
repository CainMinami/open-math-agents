-- corrects: mo-266237
import Mathlib

/-!
Random Balanced Assignment, https://mathoverflow.net/questions/266237

An exact rational exponential sum. Interpolate each one-dimensional constraint
at the nodes 2^0,...,2^N. Each frequency vector then contributes a product of
K scalar powers. The sum has (N+1)^(K+K!) terms, polynomial in N for fixed K.
No assignments, overlap tables or optimization problems enter its evaluation.
-/
namespace OMA.S_mo_266237_c2
open Finset
noncomputable section

abbrev Test (K : ℕ) := Fin K ⊕ Equiv.Perm (Fin K)

def balanced (N K m : ℕ) : Finset (Fin N → Fin K) :=
  univ.filter fun f => ∀ j, (univ.filter fun i => f i = j).card = m

def distance {N K : ℕ} (f τ : Fin N → Fin K) : ℕ :=
  univ.inf' univ_nonempty fun p : Equiv.Perm (Fin K) =>
    (univ.filter fun i => f i ≠ p (τ i)).card

/-- Local contribution for reference label a and sampled label b. -/
def hit {K : ℕ} (a b : Fin K) : Test K → ℕ
  | .inl j => if b = j then 1 else 0
  | .inr p => if b ≠ p a then 1 else 0

def mask {K : ℕ} (m d : ℕ) : Test K → ℕ → ℚ
  | .inl _, n => if n = m then 1 else 0
  | .inr _, n => if d ≤ n then 1 else 0

def kernel (N : ℕ) (u : ℕ → ℚ) :=
  Lagrange.interpolate (range (N+1)) (fun n => (2 : ℚ)^n) u

def wave {N K : ℕ} (r : Test K → Fin (N+1)) (a b : Fin K) : ℚ :=
  ∏ t, ((2 : ℚ) ^ hit a b t) ^ (r t).val

/-- Spectral formula for the unnormalized upper tail, including equality. -/
def tailSum (N K m d : ℕ) : ℚ :=
  ∑ r : Test K → Fin (N+1),
    (∏ t, (kernel N (mask m d t)).coeff (r t).val) *
    ∏ a : Fin K, (∑ b, wave r a b)^m

theorem main : ∀ (N K m : ℕ), 0 < K → N = K * m →
    ∀ τ ∈ balanced N K m, ∀ d : ℕ,
      (((balanced N K m).filter fun f => distance f τ = d).card : ℚ) /
        ((balanced N K m).card : ℚ) =
      (tailSum N K m d - tailSum N K m (d+1)) / tailSum N K m 0 := by
  sorry

end
end OMA.S_mo_266237_c2
