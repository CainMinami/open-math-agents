import OMAStatements.S_mo_207930_c2
import Mathlib.Init

open OMA.S_mo_207930_c2

theorem OMA.solution : type_of% @OMA.S_mo_207930_c2.main := by
  have pos (x : Rat) (h : Generated x) : 0 < x := by
    induction h with
    | unit => decide
    | shift p _ => exact Rat.natCast_pos.mpr (Nat.succ_pos p)
    | mul _ _ ha hb => exact Rat.mul_pos ha hb
    | inv _ ha => exact Rat.inv_pos.mpr ha
  refine ⟨pos, fun h => (by decide : ¬ (0 : Rat) < -1) (pos _ h), ?_⟩
  intro hs
  have integers (n : Nat) (hn : 0 < n) : Generated (n : Rat) := by
    obtain ⟨p, q, hp, hq, h⟩ := hs n hn
    rw [h, Rat.div_def]
    exact Generated.mul (Generated.shift p hp) (Generated.inv (Generated.shift q hq))
  intro x
  refine ⟨pos x, ?_⟩
  intro hx
  have hn : 0 < x.num := by
    rw [Rat.lt_iff] at hx
    simpa using hx
  have hd : 0 < x.den := Nat.pos_of_ne_zero x.den_nz
  have num := integers x.num.toNat (by omega)
  have den := integers x.den hd
  have he := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div, Rat.intCast_natCast, Rat.div_def] at he
  rw [← he]
  have hcast : (x.num.toNat : Rat) = (x.num : Rat) := by
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (Int.le_of_lt hn)]
  rw [hcast] at num
  exact Generated.mul num (Generated.inv den)
