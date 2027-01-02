import OMAStatements.S_oeis_a211873_c2
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

open OMA.S_oeis_a211873_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a211873_c2.main := by
  constructor
  · intro b _
    have h : numeral b = value b := by
      simp [numeral, value]
      <;> ring
    rw [h]
  · intro b hb hp
    have hlarge : 7 < value b := by
      unfold value
      have hs : 0 < b ^ 2 := by positivity
      omega
    have noResidue (m r : Nat) (hm : 1 < m) (hm' : m ≤ 7)
        (hr : r < m) (hz : value r % m = 0) : b % m ≠ r := by
      intro h
      have hbr : b ≡ r [MOD m] := h.trans (Nat.mod_eq_of_lt hr).symm
      have hv : value b ≡ value r [MOD m] :=
        (((Nat.ModEq.refl 2).mul (hbr.pow 2)).add
          ((Nat.ModEq.refl 3).mul hbr)).add (Nat.ModEq.refl 5)
      have hd : m ∣ value b := Nat.dvd_of_mod_eq_zero ((show value b % m = value r % m from hv).trans hz)
      rcases hp.2 m hd with hm1 | hmv <;> omega
    have hodd := noResidue 2 1 (by decide) (by decide) (by decide) (by decide)
    exact ⟨by omega,
      noResidue 5 0 (by decide) (by decide) (by decide) (by decide),
      noResidue 5 1 (by decide) (by decide) (by decide) (by decide),
      noResidue 7 4 (by decide) (by decide) (by decide) (by decide),
      noResidue 7 5 (by decide) (by decide) (by decide) (by decide)⟩
