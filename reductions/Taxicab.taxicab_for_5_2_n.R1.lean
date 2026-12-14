import FormalConjectures.Wikipedia.Taxicab

/-! Count incidences of off-diagonal fifth-power congruences with prime moduli.
Two hits for the same quadruple suffice because the product exceeds both sums. -/

namespace OMA.R_Taxicab_taxicab_for_5_2_n_R1
open Taxicab

/-- A lower bound for the number of primes in the modulus window. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ t ≥ B, t ^ 7 <
    ((Finset.Ioc (2 * t ^ 5) (t ^ 8)).filter Nat.Prime).card

/-- Along arbitrarily large scales, the mean number of modular coincidences
between separated pairs in the box of side t² is at least t. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ t ≥ B,
    let P := (Finset.Ioc (2 * t ^ 5) (t ^ 8)).filter Nat.Prime
    P.card * t ≤ ∑ p ∈ P,
      (Finset.univ.filter fun z : Fin 4 → Fin (t ^ 2) =>
        z 0 < z 2 ∧ z 0 < z 3 ∧
        ((z 0).val + 1) ^ 5 + ((z 1).val + 1) ^ 5 ≡
        ((z 2).val + 1) ^ 5 + ((z 3).val + 1) ^ 5 [MOD p]).card

theorem main : H1 → H2 → type_of% @Taxicab.taxicab_for_5_2_n := by
  classical
  intro h₁ h₂
  obtain ⟨B, hb⟩ := h₁
  obtain ⟨t, ht, mass⟩ := h₂ (B + 1)
  let P := (Finset.Ioc (2 * t ^ 5) (t ^ 8)).filter Nat.Prime
  let S (p : ℕ) := Finset.univ.filter fun z : Fin 4 → Fin (t ^ 2) =>
    z 0 < z 2 ∧ z 0 < z 3 ∧
    ((z 0).val + 1) ^ 5 + ((z 1).val + 1) ^ 5 ≡
    ((z 2).val + 1) ^ 5 + ((z 3).val + 1) ^ 5 [MOD p]
  change P.card * t ≤ ∑ p ∈ P, (S p).card at mass
  have large : t ^ 8 < ∑ p ∈ P, (S p).card := by
    rw [pow_succ]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hb t (by omega)) (by omega)) mass
  have hit : ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ ∃ z ∈ S p, z ∈ S q := by
    by_contra! h
    have dis : (P : Set ℕ).PairwiseDisjoint S := by
      intro p hp q hq hn
      exact Finset.disjoint_left.mpr fun z hz => h p hp q hq hn z hz
    rw [← Finset.card_biUnion dis] at large
    have bound := Finset.card_le_univ (P.biUnion S)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul] at bound
    exact large.not_ge bound
  obtain ⟨p, hp, q, hq, hn, z, hz, hw⟩ := hit
  obtain ⟨ip, pp⟩ := Finset.mem_filter.mp hp
  obtain ⟨iq, pq⟩ := Finset.mem_filter.mp hq
  obtain ⟨_, h02, h03, cp⟩ := Finset.mem_filter.mp hz
  have cq := (Finset.mem_filter.mp hw).2.2.2
  have crt := (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes pp pq).mpr hn)).mp
    ⟨cp, cq⟩
  let a (i : Fin 4) := (z i).val + 1
  have small (i j : Fin 4) : a i ^ 5 + a j ^ 5 < p * q := by
    have ub (k : Fin 4) : a k ^ 5 ≤ (t ^ 2) ^ 5 := Nat.pow_le_pow_left (z k).isLt 5
    have big := Nat.mul_lt_mul_of_lt_of_lt (Finset.mem_Ioc.mp ip).1 (Finset.mem_Ioc.mp iq).1
    exact lt_of_le_of_lt ((Nat.add_le_add (ub i) (ub j)).trans
      (by nlinarith [Nat.zero_le (t ^ 10)])) big
  have eq : a 0 ^ 5 + a 1 ^ 5 = a 2 ^ 5 + a 3 ^ 5 :=
    crt.eq_of_lt_of_lt (small 0 1) (small 2 3)
  have ne : ({a 0, a 1} : Multiset ℕ) ≠ {a 2, a 3} := by
    intro he
    have mem : a 0 ∈ ({a 2, a 3} : Multiset ℕ) := he ▸ (by simp : a 0 ∈ ({a 0, a 1} : Multiset ℕ))
    simp [a] at mem
    omega
  have existsSum : ∃ x, IsTaxicabFor' 5 2 2 x := by
    refine ⟨a 0 ^ 5 + a 1 ^ 5, {{a 0, a 1}, {a 2, a 3}}, by rw [Finset.card_pair ne], ?_⟩
    intro L hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    have pos (i : Fin 4) : 0 ≠ a i := Nat.succ_ne_zero _ |>.symm
    rcases hl with rfl | rfl <;> simp [pos, eq]
  exact ⟨2, le_rfl, Nat.find existsSum, Nat.find_spec existsSum,
    fun _ h => Nat.find_min' existsSum h⟩

end OMA.R_Taxicab_taxicab_for_5_2_n_R1
