import OMAStatements.S_oeis_a179289_c2
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.ModEq

open OMA.S_oeis_a179289_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a179289_c2.main := by
  let cover : Nat → Nat := fun r =>
    if r % 2 = 0 then 3 else if r % 4 = 1 then 5 else
    if r % 3 = 2 then 7 else if r % 12 = 7 then 13 else
    if r % 8 = 7 then 17 else 241
  have table : ∀ r : Fin 24, let d := cover r.val
      d ∈ ([3,5,7,13,17,241] : List Nat) ∧ 2 ≤ d ∧ d ≤ 241 ∧
      Nat.ModEq d 1 (2^24) ∧ Nat.ModEq d 1 (509203 * 2^r.val) := by
    decide +kernel
  intro n
  let r : Fin 24 := ⟨n % 24, Nat.mod_lt n (by decide)⟩
  obtain ⟨hm, h2, hub, hp, hr⟩ := table r
  have h : Nat.ModEq (cover r.val) 1 (509203 * 2^n) := by
    have prod := hr.mul (hp.pow (n / 24))
    rw [Nat.one_pow, Nat.one_mul, Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add] at prod
    change Nat.ModEq _ 1 (509203 * 2^(n % 24 + 24 * (n / 24))) at prod
    rw [Nat.mod_add_div n 24] at prod
    exact prod
  have hd : cover r.val ∣ candidate n := h.dvd'
  have hlt : cover r.val < candidate n := by
    have hp2 : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
    unfold candidate
    omega
  exact ⟨fun hpr => (Nat.prime_def_lt'.mp hpr).2 _ h2 hlt hd,
      cover r.val, hm, h2, hlt, hd⟩
