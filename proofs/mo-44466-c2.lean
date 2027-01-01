import OMAStatements.S_mo_44466_c2
import Mathlib.Init

open OMA.S_mo_44466_c2

private theorem leastWitness (P : Nat → Prop) (a : Nat) (ha : P a) :
    ∃ b, P b ∧ ∀ k, P k → b ≤ k := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : ∃ b, b < a ∧ P b
    · obtain ⟨b, hb, hp⟩ := h
      exact ih b hb hp
    · refine ⟨a, ha, fun k hk => ?_⟩
      exact Nat.le_of_not_lt (fun hka => h ⟨k, hka, hk⟩)

theorem OMA.solution : type_of% @OMA.S_mo_44466_c2.main := by
  intro N cubes x hx
  have hx' : x < (x + 1) ^ 3 :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_pow (by decide))
  obtain ⟨n, hu, hn⟩ := leastWitness (fun t => x < (t + 1) ^ 3) x hx'
  have hl : n ^ 3 ≤ x := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ k =>
      exact Nat.le_of_not_lt (fun h => Nat.not_succ_le_self k (hn k h))
  have hN : N ≤ n + 1 := by
    apply Nat.le_of_not_lt
    intro h
    have hpow := Nat.pow_le_pow_left (Nat.le_of_lt h) 3
    exact Nat.not_lt_of_ge (Nat.le_trans hpow hx) hu
  obtain ⟨r, hrp, hrl, hru⟩ := cubes (n + 1) hN
  obtain ⟨p, ⟨hp, hxp⟩, hmin⟩ := leastWitness
    (fun t => PrimeNumber t ∧ x < t) r ⟨hrp, Nat.lt_trans hu hrl⟩
  refine ⟨n, p, hl, hu, hp, hxp, fun q hq hq' => hmin q ⟨hq, hq'⟩, ?_⟩
  have hpr := hmin r ⟨hrp, Nat.lt_trans hu hrl⟩
  have heq : (n + 1 + 1) ^ 3 = n ^ 3 + (6 * n ^ 2 + 12 * n + 8) := by grind
  rw [heq] at hru
  omega
