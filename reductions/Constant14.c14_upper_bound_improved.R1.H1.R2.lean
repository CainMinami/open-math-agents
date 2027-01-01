import OMAReductions.R_Constant14_c14_upper_bound_improved_R1

/-!
# Single-State (`n = 1`) vs. Multi-State (`2 ≤ n`) Split for `Constant14.c14_upper_bound_improved.R1.H1`

Splits `OMA.R_Constant14_c14_upper_bound_improved_R1.H1` cleanly between:
- `H1`: 1-state binary Turing machines (`n = 1`);
- `H2`: multi-state binary Turing machines (`2 ≤ n`).
-/

namespace OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

/-- `ZFC`-to-`ZF` non-halting conservativity for 1-state binary Turing machines (`n = 1`). -/
def H1 : Prop :=
  ∀ M : Machine (Fin 2) (Fin 1),
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M) →
    FFL.Entailment.Provable 𝗭𝗙 (∼Constant14.halts M)

/-- `ZFC`-to-`ZF` non-halting conservativity for multi-state binary Turing machines (`2 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ M : Machine (Fin 2) (Fin n),
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M) →
    FFL.Entailment.Provable 𝗭𝗙 (∼Constant14.halts M)

theorem main : H1 → H2 → OMA.R_Constant14_c14_upper_bound_improved_R1.H1 := by
  intro h1 h2 n _ M hprov
  have hn1 : 1 ≤ n := NeZero.one_le
  by_cases hneq1 : n = 1
  · subst hneq1
    exact h1 M hprov
  · exact h2 n (by omega) M hprov

end OMA.R_Constant14_c14_upper_bound_improved_R1_H1_R2
