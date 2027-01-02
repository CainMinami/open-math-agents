-- corrects: mo-127743
import Mathlib

/-!
# Morphisms of rank-n linear differential systems (intertwining matrices M' = B M - M A)

Source: https://mathoverflow.net/questions/127743
(Hypergeometric identities as differential-system morphisms).
Credit: @yhay81

Correction over `mo-127743`: the parent statement hardcoded rank `2` (`Matrix (Fin 2) (Fin 2) ℂ`).
This corrected edition states the general categorical and linear-space properties of
intertwining matrices `M : ℂ → Matrix (Fin m) (Fin n) ℂ` between linear differential
systems `y' = A y` (of arbitrary rank `n`) and `w' = B w` (of arbitrary rank `m`) on any
subset `U : Set ℂ` (covering higher-order generalized hypergeometric systems `_p F_q` of
arbitrary rank):
1. (Identity) the constant identity matrix `fun _ => 1` intertwines `A` with `A`;
2. (Composition) if `M` intertwines `A` with `B` and `N` intertwines `B` with `C`, then
   `fun z => N z * M z` intertwines `A` with `C`;
3. (Functorial action on horizontal sections) if `M` intertwines `A` with `B` and `y` is
   horizontal for `A`, then `fun z => (M z).mulVec (y z)` is horizontal for `B`;
4. (`ℂ`-linearity) intertwiners from `A` to `B` are closed under `ℂ`-linear combinations.

Not covered: explicit construction of all classical hypergeometric contiguous relations or
Katz middle convolution.
-/

namespace OMA.S_mo_127743_c2

/-- A horizontal section `y' = A y` of a rank-`n` complex linear differential system on `U`. -/
def Horizontal {n : ℕ} (U : Set ℂ) (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (y : ℂ → Fin n → ℂ) : Prop :=
  ∀ z ∈ U, ∀ i : Fin n, HasDerivAt (fun t => y t i) ((A z).mulVec (y z) i) z

/-- A matrix-valued morphism `M' = B M - M A` intertwining `A` (rank `n`) and `B` (rank `m`). -/
def Intertwines {n m : ℕ} (U : Set ℂ)
    (A : ℂ → Matrix (Fin n) (Fin n) ℂ) (B : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (M : ℂ → Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∀ z ∈ U, ∀ (i : Fin m) (j : Fin n),
    HasDerivAt (fun t => M t i j) ((B z * M z - M z * A z) i j) z

theorem main :
    (∀ (n : ℕ) (U : Set ℂ) (A : ℂ → Matrix (Fin n) (Fin n) ℂ),
      Intertwines U A A (fun _ => 1)) ∧
    (∀ (n m k : ℕ) (U : Set ℂ)
      (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
      (B : ℂ → Matrix (Fin m) (Fin m) ℂ)
      (C : ℂ → Matrix (Fin k) (Fin k) ℂ)
      (M : ℂ → Matrix (Fin m) (Fin n) ℂ)
      (N : ℂ → Matrix (Fin k) (Fin m) ℂ),
      Intertwines U A B M → Intertwines U B C N →
      Intertwines U A C (fun z => N z * M z)) ∧
    (∀ (n m : ℕ) (U : Set ℂ)
      (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
      (B : ℂ → Matrix (Fin m) (Fin m) ℂ)
      (M : ℂ → Matrix (Fin m) (Fin n) ℂ)
      (y : ℂ → Fin n → ℂ),
      Intertwines U A B M → Horizontal U A y →
      Horizontal U B (fun z => (M z).mulVec (y z))) ∧
    (∀ (n m : ℕ) (U : Set ℂ)
      (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
      (B : ℂ → Matrix (Fin m) (Fin m) ℂ)
      (M₁ M₂ : ℂ → Matrix (Fin m) (Fin n) ℂ) (c : ℂ),
      Intertwines U A B M₁ → Intertwines U A B M₂ →
      Intertwines U A B (fun z => c • M₁ z + M₂ z)) := by
  sorry

end OMA.S_mo_127743_c2
