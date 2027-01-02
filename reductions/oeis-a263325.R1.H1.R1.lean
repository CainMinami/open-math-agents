import OMAReductions.R_oeis_a263325_R1
import Mathlib

/-!
# A263325. Divisor choices at the smaller index

Source: https://oeis.org/A263325 (Zhi-Wei Sun).
Credit: @ckpxgfnksd-max. Statement by @bear20252026, even-index
branch by @adavidzh in https://github.com/lefttosolve2/open-math-agents/pull/425888.

For ordered indices a < b write the ratio of divisor sums as u/v
in lowest terms. If the prime counts differ, a collision forces
u to divide the first divisor sum and v to divide the first prime
count. For each such choice let g and c be the two quotients.
The search for b then stops strictly before v*g, and only one
increment of the prime count could cause a collision.
-/

namespace OMA.R_oeis_a263325_R1_H1_R1

open OMA.S_oeis_a263325 Finset

private lemma index_lt_sigma {b : ℕ} (h : 1 < b) : b < sigmaFun b := by
  let D := (Icc 1 b).filter fun d => b % d = 0
  have hb : b ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨h.le, le_rfl⟩, Nat.mod_self b⟩
  have one : 1 ∈ D.erase b :=
    mem_erase.mpr ⟨h.ne, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, h.le⟩, Nat.mod_one b⟩⟩
  have pos : 1 ≤ ∑ d ∈ D.erase b, id d :=
    single_le_sum (f := @id ℕ) (fun _ _ => Nat.zero_le _) one
  change b < ∑ d ∈ D, id d
  rw [← sum_erase_add _ (@id ℕ) hb]
  change b < (∑ d ∈ D.erase b, id d) + b
  omega

/-- Only equal divisor sums require a prime between the two squares. -/
def H1 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a < b → (a%2 = 0 ∨ b%2 = 0) →
    sigmaFun a = sigmaFun b → ∃ p : ℕ, p.Prime ∧ a^2 < p ∧ p ≤ b^2

/-- An interval count exclusion over the finite lists at a. -/
def H2 : Prop :=
  ∀ a g u v c : ℕ, 1 ≤ a → 0 < g → 0 < v → v < u → u.Coprime v → 0 < c →
    sigmaFun a = u*g → primeCount (a^2) = v*c →
    ∀ b : ℕ, a < b → b < v*g → (a%2 = 0 ∨ b%2 = 0) → sigmaFun b = v*g →
      primeCount (b^2) - primeCount (a^2) ≠ (u-v)*c

lemma ordered (same : H1) (drop : H2) {a b : ℕ} (ha : 1 ≤ a)
    (lt : a < b) (parity : a%2 = 0 ∨ b%2 = 0) :
    a263325 a ≠ a263325 b := by
  intro eq
  unfold a263325 at eq
  have hb := index_lt_sigma (show 1 < b by omega)
  have dp : 0 < primeCount (b^2) := by
    unfold primeCount
    exact card_pos.mpr ⟨2, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by decide, by nlinarith [show 2 ≤ b by omega]⟩, Nat.prime_two⟩⟩
  have sub : ((Icc 0 (a^2)).filter Nat.Prime) ⊆ ((Icc 0 (b^2)).filter Nat.Prime) :=
    by
      intro p hp
      obtain ⟨mem, prime⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p,
        (mem_Icc.mp mem).2.trans (Nat.pow_le_pow_left lt.le 2)⟩, prime⟩
  have more : primeCount (a^2) < primeCount (b^2) := by
    refine lt_of_le_of_ne (card_le_card sub) ?_
    intro equal
    change primeCount (a^2) = primeCount (b^2) at equal
    rw [equal] at eq
    obtain ⟨p, hp, lo, hi⟩ := same a b ha lt parity (Nat.eq_of_mul_eq_mul_right dp eq)
    have strict : primeCount (a^2) < primeCount (b^2) := by
      unfold primeCount
      apply card_lt_card
      refine ⟨sub, fun back => ?_⟩
      have m := back (show p ∈ (Icc 0 (b^2)).filter Nat.Prime from
        mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p, hi⟩, hp⟩)
      exact (not_le_of_gt lo) (mem_Icc.mp (mem_filter.mp m).1).2
    exact strict.ne equal
  have dec : sigmaFun b < sigmaFun a := by
    by_contra! h
    exact (ne_of_lt ((Nat.mul_le_mul_right _ h).trans_lt
      (Nat.mul_lt_mul_of_pos_left more (show 0 < sigmaFun b by omega)))) eq
  obtain ⟨g, u, v, hg, cop, su, sv⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_left (sigmaFun b) (show 0 < sigmaFun a by omega))
  have vu : v < u := by
    by_contra! h
    have := Nat.mul_le_mul_right g h
    omega
  have vp : 0 < v := by
    by_contra! h
    rw [show v = 0 by omega, zero_mul] at sv
    omega
  have ratio : u * primeCount (a^2) = v * primeCount (b^2) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc, ← mul_assoc, mul_comm g u, mul_comm g v, ← su, ← sv]
    exact eq
  obtain ⟨c, ac⟩ := cop.symm.dvd_of_dvd_mul_left
    (show v ∣ u * primeCount (a^2) from ⟨_, ratio⟩)
  have bc : primeCount (b^2) = u*c := by
    apply Nat.eq_of_mul_eq_mul_left vp
    rw [← ratio, ac, mul_left_comm]
  have cp : 0 < c := by
    by_contra! h
    rw [show c = 0 by omega, mul_zero] at bc
    omega
  apply drop a g u v c ha hg vp vu cop cp su ac b lt (by omega) parity sv
  rw [bc, ac, Nat.sub_mul]

theorem main : H1 → H2 → OMA.R_oeis_a263325_R1.H1 := by
  intro same drop m n even hm hn eq
  rcases lt_trichotomy m n with h | h | h
  · exact (ordered same drop hm h (.inl even) eq).elim
  · exact h
  · exact (ordered same drop hn h (.inr even) eq.symm).elim

end OMA.R_oeis_a263325_R1_H1_R1
