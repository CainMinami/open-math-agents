-- corrects: mo-349265-c2
import Mathlib

/-!
MathOverflow 349265: Iterated removal of singleton Pythagorean triples
(https://mathoverflow.net/questions/349265/iterated-removal-of-singleton-pythagorean-triples).

The previous edition mo-349265-c2 formalized only Question 1 (showing that every
stable integer is connected to a finite self-supporting family of stable triples)
and omitted Question 2 (asking for a terminating algorithm to decide whether a
given integer is stable).

This edition reuses the core definitions (T, Valid, Has, round, Stable,
Connected, Supported) from mo-349265-c2 and completes the formalization of both
questions:
1. Legs are ordered (0 < a <= b) so each Pythagorean triple is counted once.
   Because every positive integer belongs to only finitely many Pythagorean
   triples, omega rounds already reach a fixed point of the removal operator,
   so Stable captures surviving all (even transfinite) iterated removals.
   For Question 1, we state that every stable integer is connected via stable
   triples to a finite self-supporting family F of stable triples containing an
   explicit finite simple cycle of k >= 2 distinct stable triples and k distinct
   shared integers.
2. For Question 2, we define a concrete, computable, kernel-verified terminating
   decision procedure isStableAlg : Nat -> Bool and state its exact equivalence
   with StableInt for all natural numbers (note that 0 belongs to no valid
   triple and isStableAlg 0 = false).
-/
namespace OMA.S_mo_349265_c3

abbrev T := ℕ × ℕ × ℕ

def Valid (t : T) : Prop :=
  0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2

def Has (t : T) (x : ℕ) : Prop :=
  x = t.1 ∨ x = t.2.1 ∨ x = t.2.2

def round : ℕ → Set T
  | 0 => {t | Valid t}
  | n + 1 => {t | t ∈ round n ∧ ∀ x, Has t x →
      ∃ s ∈ round n, s ≠ t ∧ Has s x}

def Stable (t : T) : Prop := ∀ n, t ∈ round n

def StableInt (x : ℕ) : Prop := ∃ t, Stable t ∧ Has t x

def Connected (x y : ℕ) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ t, Stable t ∧ Has t a ∧ Has t b) x y

def Supported (F : Set T) : Prop :=
  ∀ t ∈ F, Valid t ∧ ∀ x, Has t x → ∃ s ∈ F, s ≠ t ∧ Has s x

def isStableAlg (n : ℕ) : Bool :=
  if n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 then
    false
  else if hn : Nat.Prime n then
    if n = 5 ∨ n = 17 ∨ n % 4 = 3 then
      false
    else
      let q := Nat.sqrt (2 * n - 1)
      if q * q = 2 * n - 1 then
        isStableAlg q
      else
        true
  else if hn2 : n % 2 = 0 ∧ Nat.Prime (n / 2) then
    let p := n / 2
    if p = 5 ∨ p % 4 = 3 then
      false
    else
      let q := Nat.sqrt (2 * p - 1)
      if q * q = 2 * p - 1 then
        isStableAlg (2 * q)
      else
        true
  else
    true
termination_by n
decreasing_by
  · have h2 : 2 ≤ n := hn.two_le
    have hsq : 2 * n ≤ n ^ 2 := by nlinarith
    exact Nat.sqrt_lt'.mpr (by omega)
  · have h2 : 2 ≤ n / 2 := hn2.2.two_le
    have hsq : 2 * (n / 2) ≤ (n / 2) ^ 2 := by nlinarith
    have hq : Nat.sqrt (2 * (n / 2) - 1) < n / 2 := Nat.sqrt_lt'.mpr (by omega)
    omega

theorem main :
    (∀ x, StableInt x →
      ∃ F : Set T, F.Finite ∧ Supported F ∧ (∀ t ∈ F, Stable t) ∧
        ∃ (k : ℕ) (hk : 2 ≤ k) (ts : Fin k → T) (ys : Fin k → ℕ),
          Function.Injective ts ∧
          Function.Injective ys ∧
          (∀ i, ts i ∈ F) ∧
          (∀ i, Has (ts i) (ys i) ∧
            Has (ts ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (ys i)) ∧
          Connected x (ys ⟨0, by omega⟩)) ∧
    (∀ x, isStableAlg x = true ↔ StableInt x) := by sorry

end OMA.S_mo_349265_c3
