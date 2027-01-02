import OMAReductions.R_oeis_a344176_R2_H1_R1
import Mathlib

/-!
Count the odd test values rp, r(p-2), ... down to the last cofactor at
least p/3. A value not supplied by a large transition must either be
missing and blocked by the preceding term, or have arrived through a
different prime. Separate these two losses from the exponential estimate.
-/

namespace OMA.R_oeis_a344176_R2_H1_R1_H1_R1

open Finset OMA.S_oeis_a344176

def H1 : Prop :=
  ∀ p r : ℕ, 3 ≤ r → r * 9 < p →
    ∃ k : ℕ, p ≤ r * 3 ^ k ∧ 10 * (k * (k-1)) ≤ 4 * ((p + 2) / 3) + 20

def H2 : Prop :=
  ∀ A : ℕ → ℕ, IsSeq A → ∀ n p r : ℕ, 4 ≤ n → A n % 2 = 1 →
    p.Prime → 5 ≤ p → p ∣ A n →
    (∀ i, 1 ≤ i → i < n → A i % 2 = 1 → ¬p ∣ A i) →
    r.Prime → r ∣ A n → r ∣ A (n-2) → r * 9 < p →
    let C := (p + 2) / 3
    let Y := (range C).image (fun j => r * (p - 2*j))
    let U := (Icc 4 n).filter (fun i => A i % 2 = 1 ∧ p ≤ A i ∧ r ∣ A (i-2))
    let B := (Y \ ((Icc 4 n).image A)).filter fun y => ¬ Nat.Coprime y (A (n-1))
    let E := Y ∩ (((Icc 4 n).filter fun i => ¬ r ∣ A (i-2)).image A)
    C ≤ U.card + B.card + E.card

def H3 : Prop :=
  ∀ A : ℕ → ℕ, IsSeq A → ∀ n p r : ℕ, 4 ≤ n → A n % 2 = 1 →
    p.Prime → 5 ≤ p → p ∣ A n →
    (∀ i, 1 ≤ i → i < n → A i % 2 = 1 → ¬p ∣ A i) →
    r.Prime → r ∣ A n → r ∣ A (n-2) → r * 9 < p →
    let C := (p + 2) / 3
    let Y := (range C).image (fun j => r * (p - 2*j))
    let B := (Y \ ((Icc 4 n).image A)).filter fun y => ¬ Nat.Coprime y (A (n-1))
    10 * B.card ≤ C

def H4 : Prop :=
  ∀ A : ℕ → ℕ, IsSeq A → ∀ n p r : ℕ, 4 ≤ n → A n % 2 = 1 →
    p.Prime → 5 ≤ p → p ∣ A n →
    (∀ i, 1 ≤ i → i < n → A i % 2 = 1 → ¬p ∣ A i) →
    r.Prime → r ∣ A n → r ∣ A (n-2) → r * 9 < p →
    let C := (p + 2) / 3
    let Y := (range C).image (fun j => r * (p - 2*j))
    let E := Y ∩ (((Icc 4 n).filter fun i => ¬ r ∣ A (i-2)).image A)
    2 * E.card + 3 ≤ C

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a344176_R2_H1_R1.H1 := by
  intro expBound loss absent arrival A ha n p r hn ho hp hl hd hf hr hrn hra hb
  have hro := Nat.odd_iff.mp (OMA.R_oeis_a344176_R2_H1_R1.odd_divisor hr hrn ho)
  have hr2 := hr.two_le
  obtain ⟨k, hk, hsize⟩ := expBound p r (by omega) hb
  have h := loss A ha n p r hn ho hp hl hd hf hr hrn hra hb
  have hB := absent A ha n p r hn ho hp hl hd hf hr hrn hra hb
  have hE := arrival A ha n p r hn ho hp hl hd hf hr hrn hra hb
  refine ⟨k, hk, ?_⟩
  omega

end OMA.R_oeis_a344176_R2_H1_R1_H1_R1
