import OMAStatements.S_oeis_a031172_c2

/-!
# Reading the two prime constellations from the starting residue

Source: https://oeis.org/A031172
Credit: @thatoneguy006
Credit: M. F. Hasler for the two patterns in the OEIS comment.

For x > 7, sieve the 37 positions x through x+36 by 2, 3, 5 and 7.
Only two eleven-element sets can survive, distinguished by x modulo 3.
This separates two analytic issues. H3 asks that the number of intervals
with at least eleven primes grows without bound, ignoring orientation.
H4 asks for arbitrarily large cutoffs where both nonzero residues account
for a fixed positive fraction of these intervals. No asymptotic formula
for the number of prime tuples is required.
-/

namespace OMA.R_oeis_a031172_c2_R1

open Filter OMA.S_oeis_a031172_c2

/-- The finite sieve has just 210 starting residues to check. -/
def H1 : Prop :=
  ∀ r : Fin 210,
    let S := (Finset.range 37).filter fun h => Nat.gcd (r.val + h) 210 = 1
    11 ≤ S.card → (r.val % 3 = 1 ∧ S = H₁) ∨ (r.val % 3 = 2 ∧ S = H₂)

/-- Primes beyond the sieving primes survive the residue test. -/
def H2 : Prop :=
  ∀ x : ℕ, 7 < x →
    ((Finset.range 37).filter fun h => (x+h).Prime) ⊆
      ((Finset.range 37).filter fun h => Nat.gcd (x % 210 + h) 210 = 1)

/-- Count the crowded intervals, without specifying either pattern. -/
def H3 : Prop :=
  let A := fun n : ℕ => (Finset.Ioc 7 n).filter fun x =>
    11 ≤ ((Finset.range 37).filter fun h => (x+h).Prime).card
  Tendsto (fun n => (A n).card) atTop atTop

/-- A subsequence of cutoffs with a lower share for each orientation. -/
def H4 : Prop :=
  let A := fun n : ℕ => (Finset.Ioc 7 n).filter fun x =>
    11 ≤ ((Finset.range 37).filter fun h => (x+h).Prime).card
  ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∀ r : ℕ, r = 1 ∨ r = 2 →
    (A n).card ≤ C * ((A n).filter fun x => x % 3 = r).card

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a031172_c2.main := by
  intro sieve survive growth balance
  let P := fun x : ℕ => (Finset.range 37).filter fun h => (x+h).Prime
  let A := fun n : ℕ => (Finset.Ioc 7 n).filter fun x => 11 ≤ (P x).card
  have hg : Tendsto (fun n => (A n).card) atTop atTop := growth
  obtain ⟨C, hC⟩ := balance
  have many (r : ℕ) (hr : r = 1 ∨ r = 2) (B : ℕ) :
      ∃ x : ℕ, B < x ∧ 7 < x ∧ 11 ≤ (P x).card ∧ x % 3 = r := by
    have large : ∀ᶠ n in atTop, C*(B+1) < (A n).card :=
      hg.eventually (eventually_gt_atTop _)
    obtain ⟨N, hN⟩ := eventually_atTop.1 large
    obtain ⟨n, hn, h⟩ := hC N
    by_contra none
    have sub : ((A n).filter fun x => x % 3 = r) ⊆ Finset.range (B+1) := by
      intro x hx
      obtain ⟨hmem, hres⟩ := Finset.mem_filter.mp hx
      obtain ⟨hI, hP⟩ := Finset.mem_filter.mp hmem
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (le_of_not_gt fun hb =>
        none ⟨x, hb, (Finset.mem_Ioc.mp hI).1, hP, hres⟩)
    have small := Finset.card_le_card sub
    rw [Finset.card_range] at small
    exact (hN n hn).not_ge ((h r hr).trans (Nat.mul_le_mul_left C small))
  have classify (x : ℕ) (hx : 7 < x) (hp : 11 ≤ (P x).card) :
      (x % 3 = 1 ∧ P x = H₁) ∨ (x % 3 = 2 ∧ P x = H₂) := by
    let S := (Finset.range 37).filter fun h => Nat.gcd (x % 210 + h) 210 = 1
    have sub : P x ⊆ S := survive x hx
    have hs : (x % 210 % 3 = 1 ∧ S = H₁) ∨ (x % 210 % 3 = 2 ∧ S = H₂) :=
      sieve ⟨x % 210, Nat.mod_lt _ (by decide)⟩ (hp.trans (Finset.card_le_card sub))
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 210)] at hs
    have cap : S.card = 11 := by
      rcases hs with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]
        decide +kernel
      · rw [h]
        decide +kernel
    have eq := Finset.eq_of_subset_of_card_le sub (cap.le.trans hp)
    rw [eq]
    exact hs
  constructor
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hb⟩
    obtain ⟨x, high, hx, hp, hr⟩ := many 1 (Or.inl rfl) B
    have eq := ((classify x hx hp).resolve_right fun h => by have := h.1; omega).2
    apply high.not_ge
    apply hb
    intro d hd
    rw [← eq] at hd
    exact (Finset.mem_filter.mp hd).2
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hb⟩
    obtain ⟨x, high, hx, hp, hr⟩ := many 2 (Or.inr rfl) B
    have eq := ((classify x hx hp).resolve_left fun h => by have := h.1; omega).2
    apply high.not_ge
    apply hb
    intro d hd
    rw [← eq] at hd
    exact (Finset.mem_filter.mp hd).2

end OMA.R_oeis_a031172_c2_R1
