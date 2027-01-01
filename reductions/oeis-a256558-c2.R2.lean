import OMAStatements.S_oeis_a256558_c2
import Mathlib

open Finset

/-!
# A periodic sieve for the quarter-product sequence

Write k=x+1 and F(x)=k(k+1). For each prime q the condition that
q divides n-floor(F(x)/4) is periodic in x with period 4q. Stop
sieving with q when the remaining addend falls below q². This keeps
small primes as valid addends. In a simultaneous intersection, just
the largest sieving prime determines this cutoff.

The remaining positivity statement involves modular roots, square
roots and integer quotients. The reverse implication is included.
-/

namespace OMA.R_oeis_a256558_c2_R2

/-- Positivity of a signed sum over subsets of the sieving primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n →
  let M := 4*n+3
  let F := fun x : ℕ => (x+1)*(x+2)
  let P := (range (n.sqrt+1)).filter Nat.Prime
  let D := fun s : Finset ℕ => 4 * ∏ q ∈ s, q
  let cost := fun s : Finset ℕ => max 8 (4*(s.sup id)^2)
  let L := fun s => (Nat.sqrt (4*(M-cost s)+1)-1)/2
  let R := fun (s : Finset ℕ) (z : ℕ) => ∀ q ∈ s, (F z/4)%q = n%q
  let val := fun s : Finset ℕ =>
    ∑ z ∈ (range (D s)).filter (R s), ((L s + (D s-1-z))/(D s) : ℕ)
  0 < ∑ s ∈ P.powerset, (-1:ℤ)^s.card * (val s:ℤ)

/-- Inclusion-exclusion, with no assumptions on the local obstructions. -/
def H2 : Prop :=
  ∀ (A P : Finset ℕ) (B : ℕ → ℕ → Prop) [DecidableRel B],
    (0 < ∑ s ∈ P.powerset, (-1:ℤ)^s.card *
      (((A.filter fun x => ∀ q ∈ s, B x q).card):ℤ)) ↔
    ∃ x ∈ A, ∀ q ∈ P, ¬ B x q

/-- The finite intersection count over one common period. -/
def H3 : Prop :=
  ∀ n : ℕ,
  let M := 4*n+3
  let F := fun x : ℕ => (x+1)*(x+2)
  let P := (range (n.sqrt+1)).filter Nat.Prime
  let D := fun s : Finset ℕ => 4 * ∏ q ∈ s, q
  let cost := fun s : Finset ℕ => max 8 (4*(s.sup id)^2)
  let L := fun s => (Nat.sqrt (4*(M-cost s)+1)-1)/2
  let R := fun (s : Finset ℕ) (z : ℕ) => ∀ q ∈ s, (F z/4)%q = n%q
  let val := fun s : Finset ℕ =>
    ∑ z ∈ (range (D s)).filter (R s), ((L s + (D s-1-z))/(D s) : ℕ)
  let A := (range M).filter fun x => F x+8 ≤ M
  let B := fun (x q : ℕ) => F x+4*q^2 ≤ M ∧ (F x/4)%q = n%q
  ∀ s ∈ P.powerset, val s = (A.filter fun x => ∀ q ∈ s, B x q).card

/-- Equivalence of survival with a prime representation. -/
def H4 : Prop :=
  ∀ n : ℕ,
  let M := 4*n+3
  let F := fun x : ℕ => (x+1)*(x+2)
  let P := (range (n.sqrt+1)).filter Nat.Prime
  let A := (range M).filter fun x => F x+8 ≤ M
  let B := fun (x q : ℕ) => F x+4*q^2 ≤ M ∧ (F x/4)%q = n%q
  (∃ x ∈ A, ∀ q ∈ P, ¬ B x q) ↔
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p + k * (k + 1) / 4

theorem criterion (sieve : H2) (size : H3) (recover : H4) :
    H1 ↔ type_of% @OMA.S_oeis_a256558_c2.main := by
  unfold H1
  apply forall_congr'
  intro n
  apply imp_congr_right
  intro _
  let M := 4*n+3
  let F := fun x : ℕ => (x+1)*(x+2)
  let P := (range (n.sqrt+1)).filter Nat.Prime
  let D := fun s : Finset ℕ => 4 * ∏ q ∈ s, q
  let cost := fun s : Finset ℕ => max 8 (4*(s.sup id)^2)
  let L := fun s => (Nat.sqrt (4*(M-cost s)+1)-1)/2
  let R := fun (s : Finset ℕ) (z : ℕ) => ∀ q ∈ s, (F z/4)%q = n%q
  let val := fun s : Finset ℕ =>
    ∑ z ∈ (range (D s)).filter (R s), ((L s + (D s-1-z))/(D s) : ℕ)
  let A := (range M).filter fun x => F x+8 ≤ M
  let B := fun (x q : ℕ) => F x+4*q^2 ≤ M ∧ (F x/4)%q = n%q
  change (0 < ∑ s ∈ P.powerset, (-1:ℤ)^s.card * (val s:ℤ)) ↔ _
  refine Iff.trans ?_ (Iff.trans (sieve A P B) (recover n))
  have eq : ∀ s ∈ P.powerset, val s = (A.filter fun x => ∀ q ∈ s, B x q).card := size n
  exact iff_of_eq (congrArg (fun v : ℤ => 0 < v)
    (sum_congr rfl fun s hs => by rw [eq s hs]))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a256558_c2.main := by
  intro h sieve size recover
  exact (criterion sieve size recover).mp h

end OMA.R_oeis_a256558_c2_R2
