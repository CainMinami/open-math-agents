import OMAReductions.R_oeis_a232463_c2_R1
import Mathlib

/-!
# Reduction oeis-a232463-c2.R1.H3.R1

The uniqueness claim `H3` of `oeis-a232463-c2.R1` is reduced to two existence statements.
`H1` and `H2` assert that every `n > 300` has a representation `(p, q)` with `q % 4 = 1`,
respectively `q % 4 = 3`. Two such representations are distinct, contradicting `∃!`. Either of
them implies the sibling existence tail `oeis-a232463-c2.R1.H2`; numerically both hold for all
`160 < n ≤ 200000` (least witnesses `q ≤ 1873`).

The range `n ≤ 300` is proved below (`small_range`): every `n ≤ 300` outside the twelve exceptions
has no representation (`n ≤ 3`) or two with distinct `q < 102`, found by the kernel with trial
division (exact below `324`).
-/

namespace OMA.R_oeis_a232463_c2_R1_H3_R1

open OMA.S_oeis_a232463_c2

/-- Every `n > 300` has a representation with `q % 4 = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ p q : ℕ, q % 4 = 1 ∧ Represents n (p, q)

/-- Every `n > 300` has a representation with `q % 4 = 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ p q : ℕ, q % 4 = 3 ∧ Represents n (p, q)

theorem prime_iff_trial {x : ℕ} (hx : x < 324) :
    Nat.Prime x ↔ (2 ≤ x ∧ ∀ d < 18, d ≤ 1 ∨ x < d * d ∨ x % d ≠ 0) := by
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_contra! h
    obtain ⟨h1, h2, h3⟩ := h
    have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero h3
    rcases hp.eq_one_or_self_of_dvd d hdvd with e | e
    · omega
    · subst e
      nlinarith
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm2 : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hp
    have hlt : x.minFac < 18 := by nlinarith
    rcases h x.minFac hlt with e | e | e
    · omega
    · nlinarith
    · exact e (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
theorem table : ∀ n < 301, n ≤ 3 ∨
    n ∈ ({4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 28, 35} : Finset ℕ) ∨
    ∃ q₁ < 102, (q₁ ≤ n ∧ q₁ ≠ 2 ∧ (2 ≤ q₁ ∧ ∀ d < 18, d ≤ 1 ∨ q₁ < d * d ∨ q₁ % d ≠ 0) ∧
      Nat.primeCounting q₁ ≤ q₁ ∧ n + Nat.primeCounting q₁ - q₁ ≠ 2 ∧
      (2 ≤ n + Nat.primeCounting q₁ - q₁ ∧ ∀ d < 18, d ≤ 1 ∨ n + Nat.primeCounting q₁ - q₁ < d * d ∨
        (n + Nat.primeCounting q₁ - q₁) % d ≠ 0)) ∧
    ∃ q₂ < 102, q₁ < q₂ ∧ (q₂ ≤ n ∧ q₂ ≠ 2 ∧ (2 ≤ q₂ ∧ ∀ d < 18, d ≤ 1 ∨ q₂ < d * d ∨ q₂ % d ≠ 0) ∧
      Nat.primeCounting q₂ ≤ q₂ ∧ n + Nat.primeCounting q₂ - q₂ ≠ 2 ∧
      (2 ≤ n + Nat.primeCounting q₂ - q₂ ∧ ∀ d < 18, d ≤ 1 ∨ n + Nat.primeCounting q₂ - q₂ < d * d ∨
        (n + Nat.primeCounting q₂ - q₂) % d ≠ 0)) := by
  decide +kernel

theorem rep_of_good {n q : ℕ} (hn : n ≤ 300) (h : (q ≤ n ∧ q ≠ 2 ∧ (2 ≤ q ∧ ∀ d < 18, d ≤ 1 ∨ q < d * d ∨ q % d ≠ 0) ∧
      Nat.primeCounting q ≤ q ∧ n + Nat.primeCounting q - q ≠ 2 ∧
      (2 ≤ n + Nat.primeCounting q - q ∧ ∀ d < 18, d ≤ 1 ∨ n + Nat.primeCounting q - q < d * d ∨
        (n + Nat.primeCounting q - q) % d ≠ 0))) :
    Represents n (n + Nat.primeCounting q - q, q) := by
  obtain ⟨hqn, hq2, hq, hpi, hp2, hp⟩ := h
  exact ⟨(prime_iff_trial (by omega)).mpr hp, (prime_iff_trial (by omega)).mpr hq, hp2, hq2,
    by omega, hqn, by omega⟩

theorem small (n : ℕ) (hn : n ≤ 3) (v : ℕ × ℕ) : ¬ Represents n v := by
  obtain ⟨p, q⟩ := v
  rintro ⟨hp, hq, hp2, hq2, hpn, hqn, he⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have : p = 3 := by omega
  have : q = 3 := by omega
  subst_vars
  have h3 : Nat.primeCounting 3 = 2 := by decide
  omega

theorem small_range : ∀ n : ℕ, 0 < n → n ≤ 300 → (∃! v, Represents n v) →
    n ∈ ({4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 28, 35} : Finset ℕ) := by
  intro n hn h300 hu
  rcases table n (by omega) with h | h | ⟨q₁, -, g₁, q₂, -, hlt, g₂⟩
  · obtain ⟨v, hv, -⟩ := hu
    exact absurd hv (small n h v)
  · exact h
  · obtain ⟨u, -, hu'⟩ := hu
    have e := congrArg Prod.snd ((hu' _ (rep_of_good h300 g₁)).trans (hu' _ (rep_of_good h300 g₂)).symm)
    simp only at e
    omega

theorem main : H1 → H2 → OMA.R_oeis_a232463_c2_R1.H3 := by
  intro h1 h2 n hn hu
  by_cases h : n ≤ 300
  · exact small_range n hn h hu
  · obtain ⟨p, q, hq, hv⟩ := h1 n (by omega)
    obtain ⟨p', q', hq', hw⟩ := h2 n (by omega)
    obtain ⟨u, -, hu'⟩ := hu
    have e := congrArg Prod.snd ((hu' _ hv).trans (hu' _ hw).symm)
    simp only at e
    omega

end OMA.R_oeis_a232463_c2_R1_H3_R1
