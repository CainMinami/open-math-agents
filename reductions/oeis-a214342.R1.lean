import OMAStatements.S_oeis_a214342

/-!
A violation even by an infinite tree supplies a prefix-closed family
of just 37 affine forms, including the root. The slopes and intercepts
are bounded independently of the prime being tested. The small possible
roots through 37 are handled by explicit closure certificates.

The remaining question concerns simultaneous prime values of admissible
finite patterns. The local condition is necessary. No sufficiency of
local admissibility is assumed.
-/
namespace OMA.R_oeis_a214342_R1
open OMA.S_oeis_a214342

def H1 : Prop :=
  ∀ p : ℕ, 19 < p → p.Prime →
    ¬ ((descendants p).Finite ∧ (descendants p).ncard ≤ 35) →
    ∃ S : Finset (ℕ × ℕ), S.card = 37 ∧ (1,0) ∈ S ∧
      (∀ u ∈ S, u.2 < u.1 ∧ ∃ e ≤ 36, u.1 = 10^e) ∧
      (∀ u ∈ S, u ≠ (1,0) → ∃ v ∈ S, ∃ d : ℕ, d ≤ 9 ∧ u = (10*v.1,10*v.2+d)) ∧
      (∀ u ∈ S, (u.1*p+u.2).Prime) ∧ 37 < p

def H2 : Prop :=
  ∀ (p : ℕ) (S : Finset (ℕ × ℕ)), 37 < p → S.card = 37 →
    (∀ u ∈ S, u.2 < u.1 ∧ ∃ e ≤ 36, u.1 = 10^e) →
    (∀ u ∈ S, (u.1*p+u.2).Prime) →
    ∀ q : ℕ, q.Prime → ∃ x : ℕ, x < q ∧ ∀ u ∈ S, ¬ q ∣ u.1*x+u.2

def H3 : Prop :=
  ∀ S : Finset (ℕ × ℕ), S.card = 37 → (1,0) ∈ S →
    (∀ u ∈ S, u.2 < u.1 ∧ ∃ e ≤ 36, u.1 = 10^e) →
    (∀ u ∈ S, u ≠ (1,0) → ∃ v ∈ S, ∃ d : ℕ, d ≤ 9 ∧ u = (10*v.1,10*v.2+d)) →
    (∀ q : ℕ, q.Prime → ∃ x : ℕ, x < q ∧ ∀ u ∈ S, ¬ q ∣ u.1*x+u.2) →
    ∀ p : ℕ, 37 < p → ∃ u ∈ S, ¬ (u.1*p+u.2).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a214342.main := by
  intro witness local_test obstruction i hi
  let p := Nat.nth Nat.Prime i
  have cnt : Nat.count Nat.Prime 19 = 7 := by decide
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have eq : Nat.nth Nat.Prime 7 = 19 := by
    rw [← cnt,Nat.nth_count (by decide : Nat.Prime 19)]
  have hp : 19 < p := eq ▸ mono (show 7 < i by omega)
  by_contra bad
  obtain ⟨S,sc,sr,sb,st,sp,high⟩ := witness p hp (Nat.prime_nth_prime i) bad
  obtain ⟨u,hu,h⟩ := obstruction S sc sr sb st (local_test p S high sc sb sp) p high
  exact h (sp u hu)

end OMA.R_oeis_a214342_R1

