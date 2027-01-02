import OMAStatements.S_oeis_a377014_c2
import Mathlib.Init

open OMA.S_oeis_a377014_c2

private abbrev test (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin 14, 2 ≤ d.val → p % d.val = 0 → d.val = p

private theorem survivesTest (p : Nat) (hp : prime p) : test p := by
  refine ⟨hp.1, ?_⟩
  intro d hd he
  rcases hp.2 d.val (Nat.dvd_of_mod_eq_zero he) with h | h
  · omega
  · exact h

private theorem obstruction : ∀ i : Fin 157,
    ¬ (test i.val ∧ test (i.val-6) ∧ test (i.val+6) ∧ test (158-i.val)) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a377014_c2.main := by
  have hz : zeroTerm 79 := by
    rintro ⟨p,h₀,h₁,h₂,h₃⟩
    have hb : 2 ≤ 2*79-p := h₃.1
    let i : Fin 157 := ⟨p, by omega⟩
    exact obstruction i ⟨survivesTest _ h₀, survivesTest _ h₁,
      survivesTest _ h₂, survivesTest _ h₃⟩
  refine ⟨hz, ?_⟩
  intro h
  have hn : ¬ listed 79 := by unfold listed; decide
  exact hn (h 79 (by decide) hz)
